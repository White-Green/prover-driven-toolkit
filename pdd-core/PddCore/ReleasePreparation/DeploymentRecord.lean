import PddCore.ReleasePreparation.Plan

namespace PddCore.ReleasePreparation.DeploymentRecord
open System Lean Archive

/-- A protected build job supplies the artifacts it produced at this commit.
    The release identity and state come from the committed lock. -/
def build (repo : FilePath) (ref : String) (artifacts : List (String × String)) : IO Json := do
  let commit ← Commit.resolve repo ref
  let bytes ← Commit.blob repo (commit ++ ":release.lock")
  let lock ← readJson bytes
  let state : StateHistory.Head ← IO.ofExcept <| lock.getObjValAs? StateHistory.Head "state"
  checkSha state.sha256
  ensure (!artifacts.isEmpty && (artifacts.map Prod.fst).eraseDups.length == artifacts.length)
    "Supply one file per distinct build target"
  let pins ← artifacts.mapM fun (name, file) => do
    StateHistory.identifier name
    return (name, toJson (← fileDigest file))
  return Json.mkObj [("version", toJson 1), ("commit", toJson commit), ("lockSha256", toJson (digest bytes)),
    ("state", toJson state), ("artifacts", Json.mkObj pins)]

private inductive Source where
  | base | target
deriving FromJson

private structure Role where
  source : Source
  artifact : String
  /-- A legacy executable recorded beside the new one at initial adoption.
      On later updates the predecessor supplies its ordinary artifact. -/
  adoptionArtifact : Option String := none
  mode : String
deriving FromJson

/-- Read the admission policy from the approved destination commit. An
    observed process never gets to select its own role or build. -/
private def activeRoles (repo : FilePath) (base target phase : String) : IO (List (String × Role)) := do
  let lock ← readJson (← Commit.blob repo (target ++ ":release.lock"))
  let kind ← asString (← field lock "kind")
  if kind == "adoption" then
    ensure (base == target) "Initial adoption must use the adopted commit as its own baseline"
  else
    ensure (kind == "prepared" && (← field lock "base") == toJson base)
      "The destination was not prepared from this baseline"
  let config ← readJson (← Commit.blob repo (target ++ ":" ++ configPath))
  let policy ← field config "deployment"
  let definitions ← field policy "roles"
  let selected : List String ← IO.ofExcept <| (← field policy "phases").getObjValAs? (List String) phase
  ensure (selected.eraseDups == selected) s!"Repeated role in deployment phase {phase}"
  selected.mapM fun name => do
    StateHistory.identifier name
    let role : Role ← IO.ofExcept <| definitions.getObjValAs? Role name
    StateHistory.identifier role.artifact
    ensure (!role.mode.trimAscii.isEmpty) s!"Missing launch mode for role {name}"
    if let some legacy := role.adoptionArtifact then
      ensure (role.source matches .base) "Only a baseline role can select an adoption artifact"
      StateHistory.identifier legacy
      if kind == "adoption" then return (name, {role with artifact := legacy})
    return (name, role)

/-- The baseline pins the transition, not the list of still-running builds.
    A single binary may run in several modes in the same phase. -/
def check (repo : FilePath) (base target environment phase : String)
    (builds : List Json) (observed : Json) : IO Unit := do
  let expectedBase ← Commit.resolve repo base
  let expectedTarget ← Commit.resolve repo target
  let roles ← activeRoles repo expectedBase expectedTarget phase
  ensure ((← field observed "environment") == toJson environment && (← field observed "phase") == toJson phase)
    "Observed environment or rollout phase differs from the selected deployment"
  let mut approved := []
  for record in builds do
    let commit ← asString (← field record "commit")
    ensure ((← Commit.resolve repo commit) == commit) "Build record requires a full commit ID"
    let lock ← Commit.blob repo (commit ++ ":release.lock")
    ensure ((← field record "version") == toJson 1 && (← field record "lockSha256") == toJson (digest lock) &&
      (← field record "state") == (← field (← readJson lock) "state")) "Build record does not match the released commit"
    let artifacts ← field record "artifacts"
    let files ← Update.stringFields artifacts
    ensure (!files.isEmpty && !(approved.map Prod.fst).contains commit) "Duplicate build or empty artifacts"
    for (name, pin) in files do
      StateHistory.identifier name
      checkSha pin
    approved := (commit, artifacts) :: approved
  let mut active := []
  let mut needed := []
  for (name, role) in roles do
    let commit := match role.source with
      | .base => expectedBase
      | .target => expectedTarget
    let some artifacts := approved.lookup commit
      | throw <| IO.userError s!"Missing approved build for {name} at {commit}"
    let pin ← field artifacts role.artifact
    needed := commit :: needed
    active := (name, Json.mkObj [("commit", toJson commit), ("artifact", toJson role.artifact),
      ("mode", toJson role.mode), ("sha256", pin)]) :: active
  ensure ((approved.map Prod.fst).mergeSort == needed.eraseDups.mergeSort)
    "Supply exactly one build per active commit in the selected phase"
  ensure ((← field observed "active") == Json.mkObj active)
    "Active roles, commits, launch modes or measured artifact hashes differ from the selected rollout phase"

def run (repo : FilePath) (cmd : String) (args : List String) : IO Unit := do
  if cmd == "record-build" then
    let opts ← Args.parse [("--commit", 1), ("--artifact", 2)] args
    ensure opts.positional.isEmpty "Unexpected record-build argument"
    let files ← (opts.options.filter (·.1 == "--artifact")).mapM fun (_, values) => do
      let [name, path] := values | throw <| IO.userError "Expected --artifact TARGET FILE"
      pure (name, path)
    IO.println (← build repo (← opts.required "--commit") files).pretty
  else
    let opts ← Args.parse [("--base", 1), ("--target", 1), ("--environment", 1), ("--phase", 1),
      ("--build", 1), ("--observed", 1)] args
    ensure opts.positional.isEmpty "Unexpected check-environment argument"
    check repo (← opts.required "--base") (← opts.required "--target")
      (← opts.required "--environment") (← opts.required "--phase")
      (← (opts.many "--build").mapM (fun path => loadJson (FilePath.mk path))) (← loadJson (← opts.required "--observed"))
    IO.println "Verified the transition and observed roles, launch modes and builds for the selected phase"

end PddCore.ReleasePreparation.DeploymentRecord
