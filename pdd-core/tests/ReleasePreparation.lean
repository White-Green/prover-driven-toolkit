import PddCore.ReleasePreparation
import PddCore.Trust

open Lean System PddCore.Archive PddCore.ReleasePreparation PddCore.StateHistory

private def repository (temp : FilePath) : IO Unit := do
  let repo := temp / "repo"
  IO.FS.createDirAll repo
  let git := Commit.git repo
  discard <| git #["init", "-q"]
  for (k,v) in [("user.name","pdd test"), ("user.email","test@example.invalid"),
      ("core.autocrlf","false"), ("commit.gpgSign","false")] do
    discard <| git #["config", k, v]
  let original := ByteArray.mk #[0, 10, 13, 10, 255]
  Commit.put repo "data.bin" original
  Commit.put repo "spec/removed" "old".toUTF8
  discard <| git #["add", "."]
  discard <| git #["commit", "-qm", "base"]
  let base ← Commit.resolve repo "HEAD"
  Commit.put repo "data.bin" "dirty".toUTF8
  Commit.put repo "untracked" "outside archive".toUTF8
  let out := temp / "committed"
  Commit.materialize repo out base
  ensure ((← IO.FS.readBinFile (out / "data.bin")) == original && !(← (out / "untracked").pathExists))
    "capture included working-tree data or changed binary bytes"
  Commit.put repo "spec/new" "new".toUTF8
  discard <| git #["rm", "-q", "--", "spec/removed"]
  discard <| git #["add", "spec/new"]
  discard <| git #["commit", "-qm", "approved spec"]
  let approved ← Commit.resolve repo "HEAD"
  let specFiles := (← Commit.files repo approved).filter (·.path.startsWith "spec/")
  Commit.put out "release.lock" "prepared".toUTF8
  let staged ← prepareCommit repo temp base [("release.lock", out / "release.lock")]
    ["spec/removed"] specFiles
  let names := (← Commit.files repo staged).map (·.path)
  ensure (names == ["data.bin","release.lock","spec/new"]) "incorrect prepared Git tree"
  ensure ((← Commit.blob repo (staged ++ ":data.bin")) == original) "candidate inherited a dirty implementation"
  ensure ((← Commit.resolve repo "HEAD") == approved && !(← (repo / "release.lock").pathExists))
    "staging modified the checkout before publication"
  let head : Head := ⟨"A", digest original⟩
  Commit.put repo "release.lock" (jsonBytes (Json.mkObj [("kind", "adoption"), ("state", toJson head)]))
  Commit.put repo "release.config.json" (r#"{
    "deployment": {
      "roles": {
        "original": {"source":"base","artifact":"Service","adoptionArtifact":"LegacyService","mode":"serve"},
        "bridge": {"source":"target","artifact":"Service","mode":"bridge-http"},
        "serving": {"source":"target","artifact":"Service","mode":"serve"}
      },
      "phases": {"initial":["original"],"mixed12":["original","bridge"],"mixed23":["bridge","serving"],"current":["serving"]}
    }
  }"#).toUTF8
  discard <| git #["add", "release.lock", "release.config.json"]
  discard <| git #["commit", "-qm", "published release"]
  let merged ← Commit.resolve repo "HEAD"
  let built ← DeploymentRecord.build repo merged [("Service", (out / "data.bin").toString)]
  Commit.put repo "release.lock" (jsonBytes (Json.mkObj [("kind","prepared"), ("base",toJson merged),
    ("state", toJson head)]))
  discard <| git #["add", "release.lock"]
  discard <| git #["commit", "-qm", "next release"]
  let target ← Commit.resolve repo "HEAD"
  let next ← DeploymentRecord.build repo target [("Service", (repo / "data.bin").toString)]
  let active := fun (commit mode hash : String) => Json.mkObj [("commit", toJson commit),
    ("artifact","Service"), ("mode", toJson mode), ("sha256", toJson hash)]
  let old := active merged "serve" (digest original)
  let bridge := active target "bridge-http" (digest "dirty".toUTF8)
  let serving := active target "serve" (digest "dirty".toUTF8)
  let report := fun (phase : String) roles => Json.mkObj [("environment", "test"),
    ("phase", toJson phase), ("active", Json.mkObj roles)]
  let check := fun phase builds roles =>
    DeploymentRecord.check repo merged target "test" phase builds (report phase roles)
  check "mixed12" [built, next] [("original", old), ("bridge", bridge)]
  check "mixed23" [next] [("bridge", bridge), ("serving", serving)]
  check "current" [next] [("serving", serving)]
  let reject := fun (action : IO Unit) => do
    ensure (!(← action.toBaseIO).isOk) "accepted a rollout that violates the committed policy"
  let adopted ← DeploymentRecord.build repo merged [
    ("Service", (out / "data.bin").toString), ("LegacyService", (repo / "data.bin").toString)]
  let legacy := (active merged "serve" (digest "dirty".toUTF8)).setObjVal! "artifact" "LegacyService"
  let adoption := fun phase build roles =>
    DeploymentRecord.check repo merged merged "test" phase [build] (report phase roles)
  adoption "initial" adopted [("original", legacy)]
  adoption "current" adopted [("serving", old)]
  reject (adoption "initial" built [("original", old)])
  reject (adoption "initial" adopted [("original", old)])
  reject (adoption "current" adopted [("serving", legacy)])
  reject (check "current" [built, next] [("original", old), ("serving", serving)])
  reject (check "current" [next] [("serving", bridge)])
  reject (check "current" [next] [("serving", serving.setObjVal! "sha256" (toJson (digest original)))])
  reject (check "mixed12" [next] [("bridge", bridge)])
  reject (check "inventedPhase" [next] [("serving", serving)])
  reject (DeploymentRecord.check repo base target "test" "current" [next] (report "current" [("serving", serving)]))
  Commit.requireCompleteHistory repo
  -- Git treats an advertised shallow boundary as another root even when both
  -- requested commit objects are present. Emulate that boundary in this fixture.
  IO.FS.writeFile (repo / ".git" / "shallow") (merged ++ "\n")
  for command in ["prepare", "check"] do
    let attempt ← (inDirectory repo <| PddCore.ReleasePreparation.run
      [command, "--base", merged, "--spec", target]).toBaseIO
    match attempt with
    | .error e => ensure (e.toString.contains "complete Git history") s!"wrong shallow-check error: {e}"
    | .ok _ => throw <| IO.userError "shallow Git ancestry accepted"
  Commit.put repo ".gitattributes" "data.bin -text\n".toUTF8
  Commit.put repo "notes.txt" "one\r\ntwo\r\n".toUTF8
  Commit.put repo "data.bin" original
  let stagedDep := temp / "dependency"
  let first ← contentPin repo (some stagedDep)
  Commit.put repo "notes.txt" "one\ntwo\n".toUTF8
  ensure (first == (← contentPin repo) && (← IO.FS.readBinFile (stagedDep / "data.bin")) == original &&
    (← IO.FS.readFile (stagedDep / "notes.txt")) == "one\ntwo\n") "nonportable dependency pin or rewritten binary"
  discard <| Commit.git repo #["add", "notes.txt"]
  IO.FS.rename (repo / "notes.txt") (repo / "moved.txt")
  let moved := temp / "renamed-dependency"
  let changed ← contentPin repo (some moved)
  ensure (changed != first && !(← (moved / "notes.txt").pathExists) &&
    (← IO.FS.readFile (moved / "moved.txt")) == "one\ntwo\n") "dependency pin lost an unstaged rename"
  discard <| Commit.git repo #["add", "-A", "--", "notes.txt", "moved.txt"]
  ensure (changed == (← contentPin repo)) "staging a rename changed the working-tree pin"

private def approvedBuildChange (repo : FilePath) : IO Unit := do
  let git := Commit.git repo
  discard <| git #["init", "-q"]
  let save := fun (pin tool command : String) => do
    let deps := [({path := "../lib", commit := some pin} : Dependency)]
    Commit.put repo configPath (jsonBytes <| Json.mkObj [("dependencies", toJson deps), ("projectTool", toJson command)])
    Commit.put repo "lean-toolchain" tool.toUTF8
    Commit.put repo "lake-manifest.json" (jsonBytes <| Json.mkObj [("tool", toJson tool)])
    discard <| git #["-c", "core.autocrlf=false", "add", "."]
    discard <| git #["-c", "user.name=PDD test", "-c", "user.email=test@example.invalid",
      "-c", "commit.gpgSign=false", "commit", "-qm", "build inputs"]
    Commit.files repo "HEAD"
  let before ← save "previous" "old" "Generator"
  let after ← save "new" "current" "Generator"
  let files ← approvedBuildInputs repo before after
  ensure (files.map (·.path) == [configPath, "lean-toolchain", "lake-manifest.json"])
    "a dependency or build tool upgrade was omitted"
  ensure ((← approvedBuildInputs repo before before).isEmpty) "unchanged build inputs selected"
  let changed ← save "new" "current" "UnreviewedGenerator"
  ensure (!(← (approvedBuildInputs repo before changed).toBaseIO).isOk)
    "dependency upgrade modified the release policy"

private def node (name : String) (parent : Option Head := none) : Node :=
  { node := name, parent, files := [], toolchain := "test", surface := name ++ ".State",
    durable := name ++ ".State", projection := "id", migrate := parent.map (fun _ => name ++ ".migrate") }

private def relations : IO Unit := do
  let a := node "A"
  let b := node "B" (some a.head)
  let c := node "C" (some b.head)
  let path ← migrationPath [a,b,c] a.head
  let source := relationText "Fixture.Migration" a path.tail!
  ensure (source.contains "A.State → C.State" && source.contains "∃ mid, through1 old mid ∧ C.migrate mid new")
    "intermediate state relationship was dropped"
  ensure ((relationText "Fixture.Migration" c []).contains "C.State → C.State → Prop :=\n  Eq")
    "unchanged surface state must be related by equality"
  let result ← (migrationPath [a,b,c] {a.head with sha256 := b.head.sha256}).toBaseIO
  ensure (!result.isOk) "state name without its exact pin was accepted"

/-- Malformed prepared locks must fail before reading an archive, building
    the previous edition or falling back to unversioned templates. -/
private def editionLocks (repo : FilePath) : IO Unit := do
  let entry : Entry := ⟨"App.Driver", "App.Driver.main"⟩
  let binding : PddCore.ReleasePreparation.Binding :=
    ⟨entry, entry, entry, entry, entry, entry, [entry], none⟩
  let edition : EditionConfig := ⟨["App"], [], [⟨"AppExe", "App.Driver", none⟩], ["App.Driver"], none⟩
  let cfg := Json.mkObj [("specInputs", toJson ["state"]), ("relationModule", "App.Migration"),
    ("projectTool", .null), ("dependencies", .arr #[]), ("parents", .arr #[]),
    ("editableModules", .arr #[]), ("history", Json.mkObj []),
    ("binding", toJson binding), ("edition", toJson edition)]
  let base := digest "base".toUTF8
  let spec := digest "spec".toUTF8
  let lock := Json.mkObj [("version", toJson 1), ("kind", "prepared"),
    ("base", toJson base), ("specCommit", toJson spec)]
  let withEdition := fun e => lock.setObjVal! "edition" e
  let pinned := withEdition (toJson (Edition.id base spec))
  let reject := fun (args : List String) (reason : String) => do
    let result ← (inDirectory repo (PddCore.ReleasePreparation.run args)).toBaseIO
    match result with
    | .error e => ensure (e.toString.contains reason) s!"unexpected edition lock error: {e}"
    | .ok _ => throw <| IO.userError "accepted a detached edition"
  let localCheck := fun contents reason => do
    Commit.put repo "release.lock" (jsonBytes contents)
    reject ["check-local"] reason
  Commit.put repo configPath (jsonBytes cfg)
  let mismatch := "release.lock edition does not match"
  for contents in [lock, withEdition .null, withEdition (toJson 5),
      withEdition (toJson (Edition.id spec base)), withEdition (toJson (Edition.originId base))] do
    localCheck contents mismatch
  localCheck (pinned.setObjVal! "specCommit" "HEAD") "full base and specification"
  Commit.put repo configPath (jsonBytes (cfg.setObjVal! "edition" .null))
  localCheck pinned mismatch
  Commit.put repo configPath (jsonBytes cfg)
  Commit.put repo "release.lock" (jsonBytes (withEdition .null))
  let git := Commit.git repo
  discard <| git #["init", "-q"]
  discard <| git #["-c", "core.autocrlf=false", "add", "release.lock", configPath]
  discard <| git #["-c", "user.name=PDD test", "-c", "user.email=test@example.invalid",
    "-c", "commit.gpgSign=false", "commit", "-qm", "damaged prepared lock"]
  reject ["prepare", "--base", "HEAD", "--spec", "HEAD"] mismatch

/-- The old layout and the new relation are independent inputs. In particular,
    a change of the published layout's type must not rebind the old one. -/
private def storageEdition (root : FilePath) : IO Unit := do
  let put := fun name (text : String) => Commit.put root name text.toUTF8
  put "state/config.json" r#"{"currentModule":"Demo.State","currentNamespace":"Demo","bindings":[{"module":"Demo.Driver","name":"Demo.answer","argument":0}]}"#
  put "Demo/Generated/Previous.lean" "namespace Demo.Generated.Previous\nabbrev release := 0\nend Demo.Generated.Previous\n"
  put "Demo/Driver.lean" "import Demo.Generated.Previous\nnamespace Demo\ndef answer := 7\nend Demo\n"
  put "Demo/Main.lean" "import Demo.Driver\ndef main : IO Unit := pure ()\n"
  put "Demo/Storage.lean" "namespace Demo\ndef layout : Nat := 1\nend Demo\n"
  let entry : Entry := ⟨"Demo.Driver", "Demo.answer"⟩
  let binding : PddCore.ReleasePreparation.Binding :=
    ⟨entry, entry, entry, entry, entry, entry, [entry], none⟩
  let edition : EditionConfig :=
    ⟨["Demo"], ["Demo.Generated"], [⟨"DemoExe", "Demo.Main", none⟩], ["Demo.Driver"], none⟩
  let rollover : Rollover := {
    module := "Demo.Generated.Previous", driver := entry, incoming := entry, outgoing := entry,
    incomingKey := "Bool.true", outgoingKey := "Bool.false", bootstrap := entry,
    storage := some ⟨"Demo.Storage", "Demo.layout"⟩ }
  let raw := Json.mkObj [("specInputs", toJson ["state", "Demo/Storage.lean"]),
    ("relationModule", "ReleaseHistory.Relation"), ("projectTool", .null), ("editableModules", .arr #[]),
    ("dependencies", .arr #[]), ("parents", .arr #[]), ("history", Json.mkObj [("roots", toJson [entry])]),
    ("binding", toJson binding), ("edition", toJson edition), ("rollover", toJson rollover)]
  Commit.put root configPath (jsonBytes (raw.setObjVal! "editableModules" (toJson ["Demo.Storage"])))
  ensure (!(← (PddCore.ReleasePreparation.readConfig root).toBaseIO).isOk)
    "accepted an editable storage contract"
  Commit.put root configPath (jsonBytes raw)
  let cfg ← PddCore.ReleasePreparation.readConfig root
  let old := Edition.originId "base"
  let next := Edition.id "base" "approved"
  let resolved ← Edition.resolve cfg (some old)
  let some storage := resolved.rollover.bind (·.storage)
    | throw <| IO.userError "missing storage contract"
  let roots ← IO.ofExcept <| (← historyRegistration resolved).getObjValAs? (List Entry) "roots"
  ensure (storage.name == old ++ ".Demo.layout" && roots.contains storage)
    "the original storage contract is not an archive root"
  let head := node "A"
  discard <| Edition.materialize root cfg old head (origin := true)
  put "Demo/Storage.lean" "namespace Demo\ndef layout : String := \"new\"\nend Demo\n"
  discard <| Edition.materialize root cfg next head (shipped := resolved.rollover.map (·.outgoing))
    (shippedStorage := some storage)
  let relation := next ++ "." ++ cfg.relationModule
  put (leanPath relation) s!"namespace {relation}\ndef migrate (old : Nat) (new : String) := toString old = new\nend {relation}\n"
  let previous := next ++ "." ++ rollover.module
  put "Check.lean" (s!"import {previous}\nimport {next}.Demo.Storage\n" ++
    s!"example : {previous}.storage = 1 := rfl\n" ++
    s!"example : {next}.Demo.layout = \"new\" := rfl\n" ++
    s!"example : {previous}.migrate = {relation}.migrate := rfl\n")
  let compiler := (← findSysroot) / "bin" / (if Platform.isWindows then "lean.exe" else "lean")
  for m in [old ++ "." ++ rollover.module, old ++ ".Demo.Driver", storage.module,
      relation, previous, next ++ ".Demo.Storage", "Check"] do
    let path := FilePath.mk (leanPath m)
    let result ← IO.Process.output {
      cmd := compiler.toString, args := #["-j1", "--trust=0", path.toString, "-o", (path.withExtension "olean").toString]
      cwd := some root, env := #[("LEAN_PATH", some root.toString)] }
    ensure (result.exitCode == 0) (result.stdout ++ result.stderr)

namespace tests.ReleasePreparation

structure OldWorld where
  row : Nat

structure NewWorld where
  row : Option Nat
  cached : Nat

def oldRead (value : Nat) (w : OldWorld) := w.row = value
def newRead (value : Nat) (w : NewWorld) := w.cached = value
def migrate (old new : Nat) := old = new
def move (w : OldWorld) : NewWorld := ⟨none, w.row⟩
def driver := move
def decoy (w : OldWorld) : NewWorld := if w.row = 42 then move w else ⟨none, 0⟩
def runs (program : OldWorld → NewWorld) (before : OldWorld) (after : NewWorld) := after = program before

theorem preserves (before value after) (read : oldRead value before) (run : runs move before after) :
    ∃ next, newRead next after ∧ migrate value next := by
  cases run
  exact ⟨value, read, rfl⟩

end tests.ReleasePreparation

/-- Compile the actual generated obligation. Only its output world is registered;
    its input world must come from the archived reader. -/
private def changePhysicalWorld (temp : FilePath) : IO Unit := do
  let mod := "tests.ReleasePreparation"
  let entry := fun (name : String) => (⟨mod, mod ++ "." ++ name⟩ : Entry)
  let b : PddCore.ReleasePreparation.Binding := ⟨entry "NewWorld", entry "oldRead", entry "newRead", entry "runs",
    entry "move", entry "preserves", [entry "driver"], none⟩
  let cfg : PddCore.ReleasePreparation.Config := {
    specInputs := [], relationModule := mod, projectTool := none
    dependencies := [], parents := [], history := .null, binding := b }
  let file := temp / "CheckWorldChange.lean"
  let check := fun (source : Entry) => do
    IO.FS.writeFile file (bindingSource cfg source)
    discard <| IO.Process.run { cmd := "lean", args := #["--trust=0", "-DwarningAsError=true", file.toString] }
  check (entry "oldRead")
  let detached := { cfg with binding := { b with drivers := [entry "decoy"] } }
  IO.FS.writeFile file (bindingSource detached (entry "oldRead"))
  let bad ← (IO.Process.run { cmd := "lean", args := #["--trust=0", file.toString] }).toBaseIO
  ensure (!bad.isOk) "a reference to move in an unrelated branch passed the dispatch check"
  let wrong ← (check (entry "newRead")).toBaseIO
  ensure (!wrong.isOk) "accepted the new backend's reader in place of the locked old backend"

private def specWorkflow (core repo : FilePath) : IO Unit := do
  let write := fun path (code : String) => Commit.put repo path code.toUTF8
  let check := fun args => inDirectory repo do
    discard <| PddCore.StateHistory.run args
  let reject := fun args (fragment : String) => do
    match ← (check args).toBaseIO with
    | .error e => ensure (e.toString.contains fragment) s!"unexpected spec diagnostic: {e}"
    | .ok _ => throw <| IO.userError s!"spec accepted {args}"
  write "lean-toolchain" (← IO.FS.readFile (core / "lean-toolchain"))
  write "lakefile.toml" ("name = \"spec_fixture\"\n[[require]]\nname = \"pdd_core\"\npath = " ++
    (toJson core.toString).compress ++ "\n[[lean_lib]]\nname = \"state\"\n[[lean_lib]]\nname = \"App\"\n" ++
    "[[lean_exe]]\nname = \"SpecTool\"\nsupportInterpreter = true\n")
  write "SpecTool.lean" r#"import PddCore.Command
open PddCore
def main (args : List String) : IO UInt32 := do
  let spec ← IO.FS.readFile "api.txt"
  Command.dispatch {
    name := "spec_fixture"
    core := {
      id := "fixture"
      generatedFiles := pure [("App/Contract.lean", "def answer : Nat := " ++ spec)]
      verificationTargets := [{
        id := "spec"
        scope := .nonLlm
        artifact := { rootModule := "App.Contract", buildTarget := "App.Contract", trustZeroFile := "App/Contract.lean" } }] }
    sourcePolicy? := some {
      leanRoot := "App"
      artifactRoots := [⟨"App/Contract.lean", .generated⟩]
      externalImports := [] }
  } args
"#
  write ".gitignore" ".lake/\n"
  write "state/config.json" r#"{
    "currentModule":"App.Now","currentNamespace":"App.Now","aliases":["UserId"],
    "bindings":[{"module":"App.Api","name":"App.claim","argument":0}]
  }"#
  write "release.config.json" r#"{"projectTool":"SpecTool"}"#
  write "App/Api.lean" "import App.Now\ndef App.claim (_ : App.Now.SurfaceState) := True\n"
  write "App/Impl.lean" "this implementation is unfinished\n"
  write "api.txt" "41\n"
  write "App/Contract.lean" "def answer : Nat := 41\n"
  write "state/A/State.lean" ("namespace state.A\nabbrev UserId := Nat\nabbrev SurfaceState := Nat\n" ++
    "abbrev DurableSurfaceState := Nat\ndef durableSurfaceState (s : SurfaceState) := s\nend state.A\n")
  discard <| PddCore.Archive.run "lake" #["--offline", "update"] repo
  check ["seal", "--node", "A"]
  -- Simulate a committed node issued by an older compatible compiler. The
  -- selected toolchain must recompile the sources without rewriting its pin.
  let previous := { (← capture repo "A" none) with toolchain := "leanprover/lean4:v4.30.0" }
  let manifest := jsonBytes (toJson previous)
  Commit.put repo (manifestPath "A") manifest
  Commit.put repo "state/head.json" (jsonBytes (toJson previous.head))
  let first ← readHead repo
  let oldAlias ← IO.FS.readBinFile (repo / "App/Now.lean")
  let git := Commit.git repo
  discard <| git #["init", "-q"]
  discard <| git #["-c", "core.autocrlf=false", "add", "."]
  discard <| git #["-c", "user.name=PDD test", "-c", "user.email=test@example.invalid",
    "-c", "commit.gpgSign=false", "commit", "-qm", "spec baseline"]
  check ["check", "--base", "HEAD"]
  ensure ((← readHead repo) == first && (← IO.FS.readBinFile (repo / manifestPath "A")) == manifest)
    "toolchain revalidation changed an existing state head or node"
  check ["next", "--node", "B"]
  let draft ← IO.FS.readFile (repo / "state/B/State.lean")
  let inherited := "abbrev UserId := @state.A.UserId\n"
  ensure (draft.contains inherited) "did not inherit the public names in the draft"
  -- Simulate an interrupted old writer and a retry of the new writer.
  IO.FS.removeFile (repo / "state/draft.json")
  check ["next"]
  reject ["next", "--node", "C"] "resume existing"
  write "state/B/State.lean" (draft ++ "-- retained user edits\n")
  IO.FS.removeFile (repo / "state/B/FromParent.lean")
  check ["next"]
  ensure ((← IO.FS.readFile (repo / "state/B/State.lean")).contains "retained user edits" &&
    (← IO.FS.readFile (repo / "state/B/FromParent.lean")).contains "exact ?_")
    "resuming a draft lost edits or filled in the migration"
  write "state/B/FromParent.lean" ("import state.B.State\n" ++
    "def state.B.migrate (s : state.A.SurfaceState) (t : state.B.SurfaceState) := s = t\n")
  write "state/B/State.lean" (draft.replace inherited "")
  reject ["seal"] "UserId"
  ensure ((← readHead repo) == first && (← IO.FS.readBinFile (repo / "App/Now.lean")) == oldAlias &&
    (← (repo / "state/draft.json").pathExists) && !(← (repo / "state/B/node.json").pathExists))
    "a failed state seal published the alias, changed the chain, or discarded the draft"
  let saved ← loadJson (repo / "state/draft.json")
  ensure ((← field saved "aliases") == toJson ["UserId"])
    "resuming the draft lost the alias comparison baseline"
  let config ← IO.FS.readFile (repo / "state/config.json")
  write "state/config.json" (config.replace "UserId" "AccountId")
  write "state/B/State.lean" (draft.replace "abbrev UserId" "abbrev AccountId")
  check ["seal"]
  let gate := ["check", "--base", "HEAD"]
  check gate
  write "api.txt" "42\n"
  reject gate "stale App/Contract.lean"
  ensure ((← IO.FS.readFile (repo / "App/Contract.lean")) == "def answer : Nat := 41\n")
    "the state gate silently replaced stale generated code"
  write "release.config.json" r#"{"projectTool":null}"#
  reject gate "cannot detach"
  write "release.config.json" r#"{"projectTool":"SpecTool"}"#
  write "api.txt" "false\n"
  write "App/Contract.lean" "def answer : Nat := false\n"
  reject gate "App.Contract"

def main : IO Unit := do
  relations
  withArchiveTempDir editionLocks
  withArchiveTempDir storageEdition
  withArchiveTempDir changePhysicalWorld
  withArchiveTempDir repository
  withArchiveTempDir approvedBuildChange
  let core ← archiveRealPath "."
  withWorkspace core (specWorkflow core)
  IO.println "verified commit-based release inputs, preparation and state migration paths"
