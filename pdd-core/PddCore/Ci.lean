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

private def checkCheckout (root : FilePath) (target : Target) : IO Unit := do
  Commit.requireCompleteHistory root
  for id in [target.base, target.candidate] do
    ensure ([40, 64].contains id.length && id.toList.all Char.isHexDigit &&
      (← Commit.resolve root id) == id) "Expected a full commit ID"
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

def usage := "lake exe PddCi <app> (github|spec <base> <candidate>|release <base> <candidate>) " ++
  "(--editable <file.lean> ...|--history)"

def run (args : List String) : IO Unit := do
  if args == ["--help"] || args == ["-h"] then IO.println usage; return
  let dir :: args := args | throw <| IO.userError usage
  let root ← IO.FS.realPath dir
  let (target, policy) ← match args with
    | "github" :: tail => do
      let t ← githubTarget (← env "GITHUB_EVENT_NAME") (← env "GITHUB_REPOSITORY") (← env "GITHUB_SHA")
        (← loadJson (← env "GITHUB_EVENT_PATH"))
      pure (t, tail)
    | "spec" :: base :: head :: tail => pure (⟨.spec, base, head⟩, tail)
    | "release" :: base :: head :: tail => pure (⟨.release, base, head⟩, tail)
    | _ => throw <| IO.userError usage
  IO.eprintln s!"PDD {target.scope}: {target.base} → {target.candidate}"
  ReleasePreparation.inDirectory root do
    match policy with
    | "--editable" :: files => checkTree root target files
    | ["--history"] =>
      checkCheckout root target
      let code ← match target.scope with
        | .spec => StateHistory.run ["check", "--base", target.base]
        | .release => do
          let spec ← approved root target.base
          ReleasePreparation.run ["check", "--base", target.base, "--spec", spec]
      ensure (code == 0) "History verification failed"
    | _ => throw <| IO.userError usage
    match target.scope with
    | .spec => lake #["run", "pdd.check", "--no-llm"]
    | .release =>
      lake #["run", "pdd.check"]
      lake #["build"]
      lake #["test"]
    clean root target.candidate

end PddCore.Ci
