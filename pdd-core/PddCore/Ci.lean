import PddCore.ReleasePreparation

/-! Run from a pinned toolkit checkout. No application Lake script is loaded
before the Git checks. The workflow supplies the policy, not the candidate. -/
namespace PddCore.Ci
open System Lean Archive

inductive Scope where
  | spec
  | release
  deriving BEq

instance : ToString Scope where
  toString
    | .spec => "spec"
    | .release => "release"

structure Target where
  scope : Scope
  base : String
  candidate : String
  deriving BEq

/-- Only the event adapter knows GitHub's choice of checkout for a PR. -/
def githubTarget (event repo sha : String) (payload : Json) : IO Target := do
  match event with
  | "pull_request" =>
    let pr ← field payload "pull_request"
    let head ← field pr "head"
    let base ← field pr "base"
    ensure ((← field (← field head "repo") "full_name") == .str repo)
      "Expected a pull request from this repository"
    let baseId ← asString (← field base "sha")
    match ← asString (← field base "ref") with
    | "main" => return ⟨.spec, baseId, sha⟩
    | "release" => return ⟨.release, baseId, ← asString (← field head "sha")⟩
    | _ => throw <| IO.userError "Expected a pull request to main or release"
  | "push" =>
    ensure ((← field payload "ref") == .str "refs/heads/release" && (← field payload "after") == .str sha)
      "Expected a push to release at GITHUB_SHA"
    return ⟨.release, ← asString (← field payload "before"), sha⟩
  | _ => throw <| IO.userError "Expected a pull_request or push event"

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

private def checkCheckout (root : FilePath) (target : Target) : IO Unit := do
  Commit.requireCompleteHistory root
  for id in [target.base, target.candidate] do fullCommit root id
  clean root target.candidate
  ancestor root target.base target.candidate

private def approved (root : FilePath) (base : String) : IO String := do
  let ref := "refs/tags/pdd/request/" ++ base
  let raw ← try Commit.git root #["show-ref", "--verify", "--hash", ref]
    catch e => throw <| IO.userError s!"Missing release request. Create and fetch {ref}.\n{e}"
  let id := raw.trimAscii.toString
  ensure ((← Commit.resolve root ref) == id) s!"Expected a lightweight request tag: {ref}"
  ancestor root id "refs/remotes/origin/main"
  IO.eprintln s!"Approved specification: {id}"
  return id

/-- Only the explicit files may differ from the approved spec on release.
In a spec PR those same files must remain unchanged from the base. -/
def checkTree (root : FilePath) (target : Target) (editable : List String) : IO Unit := do
  checkCheckout root target
  ensure (!editable.isEmpty) "List the implementation and proof files after --editable"
  for file in editable do
    discard <| Update.checkedPath file
    ensure (file.endsWith ".lean" && file != "lakefile.lean") s!"Expected a Lean source path: {file}"
  for file in ["lakefile.lean", "lean-toolchain", "lake-manifest.json"] ++ editable do
    let entry ← Commit.git root #["--literal-pathspecs", "ls-tree", target.candidate, "--", file]
    ensure (entry.startsWith "100644 blob ") s!"Missing or non-regular file: {file}"
  let reference ← match target.scope with
    | .spec => pure target.base
    | .release => approved root target.base
  let diff ← Commit.git root #["diff", "--name-only", "-z", "--no-ext-diff", "--no-textconv",
    "--no-renames", "--ignore-submodules=none", reference, target.candidate, "--"]
  for path in diff.splitOn "\x00" do
    if path.isEmpty then continue
    ensure (editable.contains path == (target.scope == .release))
      s!"Unexpected {target.scope} change: {path.quote}"

/-- In explicit Git mode the trusted caller supplies the approved specification.
    Do not read a branch, tag or policy from the implementation PR. -/
structure GitRequest where
  app : String
  target : Target
  spec : Option String
  editableDirectory : Option String

def gitRequest (scope : Scope) (args : List String) : IO GitRequest := do
  let opts ← Args.parse [("--app", 1), ("--base", 1), ("--spec", 1),
    ("--candidate", 1), ("--editable-dir", 1), ("--history", 0)] args
  ensure opts.positional.isEmpty "Unexpected positional arguments"
  let spec ← opts.optional "--spec"
  ensure (spec.isSome == (scope == .release)) "Supply --spec only for a release"
  let dir ← opts.optional "--editable-dir"
  let history := opts.options.filter (·.1 == "--history")
  ensure (history.length ≤ 1 && (history.isEmpty || dir.isNone)) "Conflicting or repeated policies"
  let editableDirectory := if history.isEmpty then some (dir.getD "LLMGenerated") else none
  return { app := (← opts.optional "--app").getD "."
           target := ⟨scope, ← opts.required "--base", ← opts.required "--candidate"⟩
           spec, editableDirectory }

def checkDirectory (root : FilePath) (target : Target) (spec : Option String)
    (dir : String) : IO Unit := do
  checkCheckout root target
  discard <| Update.checkedPath dir
  ensure (!dir.startsWith "." && !dir.contains "/" && !dir.contains "\\")
    "Expected a top-level implementation directory"
  let reference ← match target.scope, spec with
    | .spec, none => pure target.base
    | .release, some id => fullCommit root id; pure id
    | _, _ => throw <| IO.userError "Unexpected specification argument"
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

private def env (key : String) : IO String := do
  let some value ← IO.getEnv key | throw <| IO.userError s!"Missing {key}"
  return value

private def lake (args : Array String) : IO Unit := do
  let command := "lake " ++ String.intercalate " " args.toList
  IO.eprintln command
  let child ← IO.Process.spawn {
    cmd := ← lakeExecutable, args, env := ← archiveChildEnv, stdin := .null }
  let code ← child.wait
  ensure (code == 0) s!"{command} failed ({code})"

def usage := "lake exe pdd.ci (spec|release) --git --base SHA --candidate SHA [--spec SHA] " ++
  "[--app DIR] [--editable-dir LLMGenerated | --history]\n" ++
  "lake exe PddCi <app> (github|spec <base> <candidate>|release <base> <candidate>) " ++
  "(--editable <file.lean> ...|--history)"

private def verify (root : FilePath) (target : Target) (policy : List String)
    (request : Option GitRequest) : IO Unit := do
  IO.eprintln s!"PDD {target.scope}: {target.base} → {target.candidate}"
  ReleasePreparation.inDirectory root do
    match request.bind (·.editableDirectory), policy with
    | some dir, _ => checkDirectory root target (request.bind (·.spec)) dir
    | none, "--editable" :: files => checkTree root target files
    | none, ["--history"] =>
      checkCheckout root target
      let code ← match target.scope with
        | .spec => StateHistory.run ["check", "--base", target.base]
        | .release => do
          let spec ← match request.bind (·.spec) with
            | some id => fullCommit root id; pure id
            | none => approved root target.base
          ReleasePreparation.run ["check", "--base", target.base, "--spec", spec]
      ensure (code == 0) "History verification failed"
    | _, _ => throw <| IO.userError usage
    match target.scope with
    | .spec => lake #["run", "pdd.check", "--no-llm"]
    | .release =>
      lake #["run", "pdd.check"]
      lake #["build"]
      lake #["test"]
    clean root target.candidate

def run (args : List String) : IO Unit := do
  if args == ["--help"] || args == ["-h"] then IO.println usage; return
  if let kind :: "--git" :: tail := args then
    let scope ← match kind with
      | "spec" => pure Scope.spec
      | "release" => pure Scope.release
      | _ => throw <| IO.userError usage
    let req ← gitRequest scope tail
    return ← verify (← IO.FS.realPath req.app) req.target ["--history"] (some req)
  let dir :: rest := args | throw <| IO.userError usage
  let root ← IO.FS.realPath dir
  match rest with
  | "github" :: tail =>
    let t ← githubTarget (← env "GITHUB_EVENT_NAME") (← env "GITHUB_REPOSITORY") (← env "GITHUB_SHA")
      (← loadJson (← env "GITHUB_EVENT_PATH"))
    verify root t tail none
  | "spec" :: base :: head :: tail => verify root ⟨.spec, base, head⟩ tail none
  | "release" :: base :: head :: tail => verify root ⟨.release, base, head⟩ tail none
  | _ => throw <| IO.userError usage

end PddCore.Ci
