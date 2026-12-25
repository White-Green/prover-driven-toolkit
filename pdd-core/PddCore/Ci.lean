import PddCore.ReleasePreparation

/-! Run from a pinned toolkit checkout. No application Lake script is loaded
before the Git checks. The workflow supplies the policy, not the candidate. -/
namespace PddCore.Ci
open System Lean Archive

inductive Scope where
  | spec
  | release (approved : String)
  deriving BEq

inductive Policy where
  | directory (path : String)
  | history
  deriving BEq

/-- The trusted caller supplies the approved specification for a release.
    Never load GitHub metadata or policy from the candidate checkout. -/
structure GitRequest where
  app : String
  scope : Scope
  base : String
  candidate : String
  policy : Policy

def usage := "lake exe pdd.ci (spec|release) --git --base SHA --candidate SHA [--spec SHA] " ++
  "[--app DIR] [--editable-dir LLMGenerated | --history]"

def gitRequest (args : List String) : IO GitRequest := do
  let kind :: "--git" :: tail := args | throw <| IO.userError usage
  let opts ← Args.parse [("--app", 1), ("--base", 1), ("--spec", 1),
    ("--candidate", 1), ("--editable-dir", 1), ("--history", 0)] tail
  ensure opts.positional.isEmpty "Unexpected positional arguments"
  let scope ← match kind with
    | "spec" => do
      ensure (← opts.optional "--spec").isNone "Supply --spec only for a release"
      pure Scope.spec
    | "release" => pure (Scope.release (← opts.required "--spec"))
    | _ => throw <| IO.userError usage
  let dir ← opts.optional "--editable-dir"
  let history := opts.options.filter (·.1 == "--history")
  ensure (history.length ≤ 1 && (history.isEmpty || dir.isNone)) "Conflicting or repeated policies"
  let policy := if history.isEmpty then Policy.directory (dir.getD "LLMGenerated") else .history
  return { app := (← opts.optional "--app").getD ".", scope, policy,
           base := ← opts.required "--base", candidate := ← opts.required "--candidate" }

private def clean (root : FilePath) (candidate : String) : IO Unit := do
  ensure ((← Commit.resolve root "HEAD") == candidate) "Checkout differs from the requested commit"
  let status ← Commit.git root #["status", "--porcelain", "--untracked-files=all", "--ignore-submodules=none"]
  ensure status.isEmpty s!"Expected a clean checkout, including generated files:\n{status}"

private def ancestor (root : FilePath) (older newer : String) : IO Unit := do
  try discard <| Commit.git root #["merge-base", "--is-ancestor", older, newer]
  catch e => throw <| IO.userError s!"Expected {older} in the history of {newer}.\n{e}"

private def fullCommit (root : FilePath) (id : String) : IO Unit := do
  ensure ([40, 64].contains id.length && id.toList.all Char.isHexDigit &&
    (← Commit.resolve root id) == id) "Expected a full commit ID"

private def checkDirectory (root : FilePath) (target : GitRequest) (dir : String) : IO Unit := do
  discard <| Update.checkedPath dir
  ensure (!dir.startsWith "." && !dir.endsWith ".lean" && !dir.contains "/" && !dir.contains "\\")
    "Expected a top-level implementation directory"
  let reference := match target.scope with
    | .spec => target.base
    | .release id => id
  for id in [target.base, target.candidate, reference].eraseDups do
    let registered ← Commit.git root #["ls-tree", "--name-only", id, "--", "release.config.json"]
    ensure registered.isEmpty "Registered releases require --history"
  let prefixDir := dir ++ "/"
  for file in ["lakefile.lean", "lean-toolchain", "lake-manifest.json"] do
    let entry ← Commit.git root #["--literal-pathspecs", "ls-tree", target.candidate, "--", file]
    ensure (entry.startsWith "100644 blob ") s!"Missing or non-regular file: {file}"
  let entries ← Commit.git root #["--literal-pathspecs", "ls-tree", "-rz", target.candidate, "--", dir]
  for line in entries.splitOn "\x00" do
    if line.isEmpty then continue
    ensure (line.startsWith "100644 blob ") "Only regular implementation files are allowed"
  let diff ← Commit.git root #["diff", "--name-only", "-z", "--no-ext-diff", "--no-textconv",
    "--no-renames", "--ignore-submodules=none", reference, target.candidate, "--"]
  for path in diff.splitOn "\x00" do
    if path.isEmpty then continue
    if target.scope == .spec then
      ensure (!(path == dir || path.startsWith prefixDir)) s!"Implementation changed in spec PR: {path}"
    else
      discard <| Update.checkedPath path
      ensure (path.startsWith prefixDir && path.endsWith ".lean") s!"Unapproved change: {path}"
  let hasState ← [target.base, target.candidate].anyM fun id => do
    let files ← Commit.git root #["ls-tree", "--name-only", "-r", id, "--", "State", "state"]
    return !files.isEmpty
  if hasState then
    ensure ((← StateHistory.run ["check", "--base", target.base]) == 0) "Invalid state history"

/-- Check the committed tree before running the application's Lake scripts.
    Both policies require the checked-out candidate to include its release base. -/
def checkGit (target : GitRequest) (verify : IO Unit := pure ()) : IO Unit := do
  let root ← IO.FS.realPath target.app
  ReleasePreparation.inDirectory root do
    Commit.requireCompleteHistory root
    for id in [target.base, target.candidate] do fullCommit root id
    if let .release approved := target.scope then fullCommit root approved
    clean root target.candidate
    ancestor root target.base target.candidate
    match target.policy with
    | .directory dir => checkDirectory root target dir
    | .history =>
      let code ← match target.scope with
        | .spec => StateHistory.run ["check", "--base", target.base]
        | .release approved =>
          ReleasePreparation.run ["check", "--base", target.base, "--spec", approved]
      ensure (code == 0) "History verification failed"
    verify
    clean root target.candidate

private def lake (args : Array String) : IO Unit := do
  let command := "lake " ++ String.intercalate " " args.toList
  IO.eprintln command
  let child ← IO.Process.spawn {
    cmd := ← lakeExecutable, args, env := ← archiveChildEnv, stdin := .null }
  let code ← child.wait
  ensure (code == 0) s!"{command} failed ({code})"

def run (args : List String) : IO Unit := do
  if args == ["--help"] || args == ["-h"] then IO.println usage; return
  let target ← gitRequest args
  let kind := if target.scope == .spec then "spec" else "release"
  IO.eprintln s!"PDD {kind}: {target.base} → {target.candidate}"
  checkGit target do
    match target.scope with
    | .spec => lake #["run", "pdd.check", "--no-llm"]
    | .release _ =>
      lake #["run", "pdd.check"]
      lake #["build"]
      lake #["test"]

end PddCore.Ci
