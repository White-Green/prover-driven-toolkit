import PddCore.ReleasePreparation

open Lean System PddCore.Archive PddCore.StateHistory PddCore.ReleasePreparation

private partial def copy (src dst : FilePath) : IO Unit := do
  if ← src.isDir then
    IO.FS.createDirAll dst
    for file in ← src.readDir do copy file.path (dst / file.fileName)
  else IO.FS.writeBinFile dst (← IO.FS.readBinFile src)

private def setup (repo core : FilePath) : IO Unit := do
  IO.FS.createDirAll (repo / "toolkit")
  for f in ["PddCore", "platform", "vendor", "lakefile.lean", "lean-toolchain", "lake-manifest.json"] do
    copy (core / f) (repo / "toolkit" / f)
  copy (core / "lean-toolchain") (repo / "lean-toolchain")
  let write := fun name (s : String) => Commit.put repo name s.toUTF8
  write ".gitignore" ".lake/\n**/.lake/\n"
  write "lakefile.toml" ("name = \"prepare_test\"\n[[require]]\nname = \"pdd_core\"\npath = \"toolkit\"\n" ++
    "[[require]]\nname = \"fixture_shared\"\npath = \"../shared\"\n" ++
    "[[lean_lib]]\nname = \"state\"\n[[lean_lib]]\nname = \"App\"\n[[lean_lib]]\nname = \"ReleaseHistory\"\n" ++
    "[[lean_exe]]\nname = \"FixtureMain\"\nroot = \"ReleaseHistory.Current.FixtureMain\"\n")
  write "spec.txt" "old API\n"
  write "App/Spec.lean" "namespace App.Spec\ndef token : Nat := 1\nend App.Spec\n"
  write "state/A/State.lean" ("namespace state.A\nabbrev SurfaceState := Nat\n" ++
    "abbrev DurableSurfaceState := Nat\ndef durableSurfaceState (s : SurfaceState) := s\nend state.A\n")
  write "App/Boundary.lean" ("import state.A.State\nnamespace App.Boundary\n" ++
    "abbrev World := Nat\ndef represents (s : state.A.SurfaceState) (w : World) := s = w\n" ++
    "def runs (op : World → World) (w z : World) := z = op w\nend App.Boundary\n")
  write "App/Baseline.lean" "namespace App.Baseline\ndef release (w : Nat) := w\nend App.Baseline\n"
  write "App/Generated/Previous.lean" "import App.Baseline\nnamespace App.Generated.Previous\nabbrev release := App.Baseline.release\nend App.Generated.Previous\n"
  write "App/Driver.lean" ("import App.Boundary\nimport App.Generated.Previous\nimport App.Spec\nnamespace App.Driver\nopen App.Boundary\n" ++
    "def checkedToken : Nat := App.Spec.token\n" ++
    "def program (w : World) := w\ndef dispatch (old : Bool) := if old then App.Generated.Previous.release else program\n" ++
    "def previousRelease := dispatch true\ndef shippedRelease := dispatch false\n" ++
    "theorem correct (w s z) (h : represents s w) (run : runs program w z) : " ++
    "∃ t, represents t z ∧ s = t := ⟨s, h.trans run.symm, rfl⟩\nend App.Driver\n")
  write "state/config.json" ("{\"currentModule\":\"App.CurrentState\",\"currentNamespace\":\"App.State\"," ++
    "\"aliases\":[],\"bindings\":[{\"module\":\"App.Boundary\",\"name\":\"App.Boundary.represents\"," ++
    "\"argument\":0,\"parameters\":[],\"target\":\"surface\"}]}")
  write "App/Main.lean" "import App.Driver\n\ndef main : IO UInt32 := pure (App.Driver.program 0).toUInt32\n"
  let stateCfg ← PddCore.StateHistory.readConfig repo
  let node ← capture repo "A" none
  Commit.put repo (manifestPath "A") (jsonBytes (toJson node))
  Commit.put repo "state/head.json" (jsonBytes (toJson node.head))
  write (leanPath stateCfg.currentModule) (aliasSource stateCfg node)
  let e := fun (n : String) =>
    let mod := if ["World", "represents", "runs"].contains n then "App.Boundary" else "App.Driver"
    Json.mkObj [("module", toJson mod), ("name", toJson (mod ++ "." ++ n))]
  let b := Json.mkObj [("source", e "represents"), ("target", e "represents"), ("world", e "World"),
    ("program", e "program"), ("semantics", e "runs"), ("proof", e "correct"), ("drivers", .arr #[e "dispatch"]),
    ("route", Json.mkObj [("argument", "Bool.false")])]
  Commit.put repo configPath <| jsonBytes <| Json.mkObj [
    ("specInputs", toJson ["state", "spec.txt", "App/Spec.lean"]), ("binding", b), ("relationModule", "ReleaseHistory.Relation"),
    ("dependencies", .arr #[]), ("parents", .arr #[]), ("projectTool", .null),
    ("editableModules", toJson ["App.Driver"]),
    ("rollover", Json.mkObj [("module", "App.Generated.Previous"), ("driver", e "dispatch"),
      ("incomingKey", "Bool.true"), ("outgoingKey", "Bool.false"),
      ("storage", Json.mkObj [("module", "App.Spec"), ("name", "App.Spec.token")]),
      ("incoming", e "previousRelease"), ("outgoing", e "shippedRelease"),
      ("bootstrap", Json.mkObj [("module", "App.Baseline"), ("name", "App.Baseline.release")])]),
    ("edition", Json.mkObj [("localRoots", toJson ["App"]), ("generatedRoots", toJson ["App.Generated"]),
      ("verificationModules", toJson ["App.Driver"]), ("executables", .arr #[Json.mkObj [("target", "FixtureMain"), ("module", "App.Main")]])]),
    ("history", Json.mkObj [("roots", .arr #[e "correct"])])]
  discard <| PddCore.Archive.run "lake" #["--offline", "update"] repo

private def publishDependency (shared : FilePath) (generation : Nat) : IO String := do
  Commit.put shared "FixtureShared.lean" s!"def FixtureShared.generation : Nat := {generation}\n".toUTF8
  let git := Commit.git shared
  discard <| git #["-c", "core.autocrlf=false", "add", "lakefile.toml", "FixtureShared.lean"]
  discard <| git #["-c", "user.name=PDD test", "-c", "user.email=test@example.invalid",
    "-c", "commit.gpgSign=false", "commit", "-qm", "dependency release"]
  Commit.resolve shared "HEAD"

private def pinDependency (repo : FilePath) (commit : String) : IO Unit := do
  let cfg ← loadJson (repo / configPath)
  let deps := [({path := "../shared", commit := some commit} : Dependency)]
  Commit.put repo configPath (jsonBytes (cfg.setObjVal! "dependencies" (toJson deps)))

private def suite (root core : FilePath) : IO Unit := do
  let repo := root / "app"
  let shared := root / "shared"
  let package := "name = \"fixture_shared\"\n[[lean_lib]]\nname = \"FixtureShared\"\n"
  Commit.put shared "lakefile.toml" package.toUTF8
  discard <| Commit.git shared #["init", "-q"]
  let depA ← publishDependency shared 1
  setup repo core
  pinDependency repo depA
  let cfg ← PddCore.ReleasePreparation.readConfig repo
  let wrapper := "ReleaseHistory/Current/FixtureMain.lean"
  let archive : Update.Revision := ⟨"fixture", digest "previous".toUTF8⟩
  Commit.put repo wrapper "def main : IO UInt32 := pure 0\n".toUTF8
  let rejected ← (Edition.checkAdoptedExecutables repo cfg archive).toBaseIO
  ensure (!rejected.isOk) "adoption accepted an executable detached from the registered program"
  Commit.put repo wrapper "import App.Main\n".toUTF8
  Edition.checkAdoptedExecutables repo cfg archive
  let git := Commit.git repo
  discard <| git #["init", "-q"]
  for (k,v) in [("user.name","PDD test"), ("user.email","pdd@example.invalid"), ("core.autocrlf","false"),
      ("commit.gpgSign","false")] do discard <| git #["config", k, v]
  discard <| git #["add", "."]
  discard <| git #["commit", "-qm", "old release"]
  let base ← Commit.resolve repo "HEAD"
  let depB ← publishDependency shared 2
  pinDependency repo depB
  Commit.put shared "untracked-notes.md" "unrelated local edits".toUTF8
  Commit.put repo "spec.txt" "approved API\n".toUTF8
  Commit.put repo "App/Spec.lean" ("import FixtureShared\nexample : FixtureShared.generation = 2 := rfl\n" ++
    "namespace App.Spec\ndef token : Bool := true\nend App.Spec\n").toUTF8
  for short in ["B", "C"] do
    let previous ← readHead repo
    let parent := declPrefix previous.node
    let name := nodeId "state" short
    Commit.put repo "state/State.lean"
      s!"import {parent}.State\n\nabbrev SurfaceState := {parent}.SurfaceState\nabbrev DurableSurfaceState := SurfaceState\ndef durableSurfaceState (s : SurfaceState) := s\n".toUTF8
    Commit.put repo "state/FromParent.lean"
      s!"import state.State\n\ndef migrate (old : {parent}.SurfaceState) (new : SurfaceState) := old = new\n".toUTF8
    inDirectory repo <| Editable.prepare "state" name (some previous)
    let node ← capture repo name (some previous)
    Commit.put repo (manifestPath name) (jsonBytes (toJson node))
    Commit.put repo "state/head.json" (jsonBytes (toJson node.head))
    let cfg ← PddCore.StateHistory.readConfig repo
    Commit.put repo (leanPath cfg.currentModule) (aliasSource cfg node).toUTF8
    discard <| git #["add", "."]
    discard <| git #["commit", "-qm", s!"approved state {name}"]
  let approved ← Commit.resolve repo "HEAD"
  discard <| git #["checkout", "-qb", "implementation", base]
  inDirectory repo do
    let refs := ["--base", base, "--spec", approved]
    discard <| PddCore.Archive.run "lake" (#["--offline", "exe", "pdd_core/PddHistoryTool", "release", "prepare"] ++ refs.toArray) repo
    ensure ((← Commit.resolve repo "HEAD") != base && (← IO.FS.readFile "spec.txt") == "approved API\n") "failed to prepare implementation"
    let edition := Edition.id base approved
    let driver := leanPath (edition ++ ".App.Driver")
    let code ← IO.FS.readFile driver
    let edited := (s!"import {edition}.ReleaseHistory.Relation\n" ++ code)
      |>.replace "checkedToken : Nat" "checkedToken : Bool"
      |>.replace "∧ s = t" s!"∧ {edition}.ReleaseHistory.Relation.migrate s t"
      |>.replace "h.trans run.symm, rfl" "h.trans run.symm, s, rfl, rfl"
    Commit.put repo driver edited.toUTF8
    discard <| PddCore.Archive.run "lake" #["--offline", "exe", "pdd_core/PddHistoryTool", "release", "check-local"] repo
    discard <| git #["add", "--", driver]
    discard <| git #["commit", "-qm", "prove the composed migration in the prepared edition"]
    let candidate ← Commit.resolve repo "HEAD"
    discard <| PddCore.Archive.run "lake" (#["--offline", "exe", "pdd_core/PddHistoryTool", "release", "check"] ++ refs.toArray) repo
    ensure ((← Commit.resolve repo "HEAD") == candidate) "verification advanced the branch"
    -- Shipping does not use the verifier's staged imports.
    discard <| PddCore.Archive.run "lake" #["--offline", "build", "FixtureMain"] repo
    let old := Edition.originId base
    let probe := repo / ".lake" / "OldAndNew.lean"
    IO.FS.writeFile probe (s!"import {edition}.App.Driver\n" ++
      s!"example : {old}.App.Driver.checkedToken = (1 : Nat) := rfl\n" ++
      s!"example : {edition}.App.Driver.checkedToken = true := rfl\n" ++
      s!"example : {edition}.App.Generated.Previous.storage = (1 : Nat) := rfl\n" ++
      s!"example : {edition}.App.Generated.Previous.migrate 7 7 := ⟨7, rfl, rfl⟩\n")
    discard <| PddCore.Archive.run "lake" #["--offline", "env", "lean", probe.toString] repo
    let lock ← loadJson "release.lock"
    let saved ← asString (← field (← field lock "archive") "release")
    let archived ← loadJson (FilePath.mk "releases" / saved / "release.json")
    let stamp ← field archived "archivedAt"
    let pin := (← field lock "archive").setObjVal! "archivedAt" stamp
    ensure ((← verifiedHistory repo) == Json.mkObj [("asOf", stamp), ("history", toJson [pin])])
      "the freshly archived predecessor was not pinned in release.lock"
    let oldDeps ← field (← field archived "provenance") "dependencies"
    let pinned := fun pin => toJson [({path := "../shared", commit := some pin} : Dependency)]
    ensure (oldDeps == pinned depA && (← field lock "dependencies") == pinned depB &&
      (← field (← loadJson configPath) "dependencies") == pinned depB)
      "archived and approved dependency pins were conflated"
    ensure ((← field lock "base") == .str base && (← field lock "specCommit") == .str approved)
      "release did not pin the approved commits"
    let path : List Head ← IO.ofExcept <| lock.getObjValAs? (List Head) "path"
    ensure (path.map (·.node) == ["A", "state.archive.B", "state.archive.C"])
      "missing unreleased intermediate specification"
    -- Replay the prepared edition from the same workspace layout used by
    -- updateArchive. Neither the application nor the dependency has Git here,
    -- and the Lake package names differ from their development directories.
    let pkg := fun (name : String) (dir : FilePath) (config : String) (deps : List String) =>
      Json.arr #[toJson name, toJson dir.toString, toJson config, "lake-manifest.json", toJson deps]
    let packages := Json.arr #[
      pkg "prepare_test" repo "lakefile.toml" ["pdd_core", "fixture_shared"],
      pkg "pdd_core" (repo / "toolkit") "lakefile.lean" [],
      pkg "fixture_shared" shared "lakefile.toml" []]
    let source := root / "snapshot"
    let pin ← Release.buildSource packages source "prepared"
      [edition ++ ".App.Driver:" ++ edition ++ ".App.Driver.correct"] [] "fixture"
    let metadata ← Release.verify source pin
    let parent := repo / "releases" / saved
    let restored ← Update.restoreSources source metadata [(← Release.releaseDigest parent, parent)] (root / "replay")
    ensure (!(← (restored / ".git").pathExists) && !(← (root / "replay/packages/shared").pathExists))
      "test unexpectedly has a development checkout"
    let manifest := source / "release.json"
    inDirectory restored do
      discard <| PddCore.ReleasePreparation.run ["check-restored", manifest.toString, pin]
      Commit.put restored driver (edited ++ "-- changed after capture\n").toUTF8
      let tampered ← (Update.verifyRestored restored manifest pin).toBaseIO
      ensure (!tampered.isOk) "accepted an edited input in the restored release"

def main : IO Unit := do
  let core ← IO.FS.realPath "."
  withWorkspace core fun dir => suite dir core
  IO.println "verified preparation and release proof using independently committed inputs"
