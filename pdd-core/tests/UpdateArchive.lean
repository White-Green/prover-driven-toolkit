import tests.ArchiveInterop
import PddCore.Archive.Update
import Lean.Util.Path

open Lean System PddCore.Archive PddCore.Archive.Update
namespace UpdateArchiveTest

private def write (p : FilePath) (s : String) : IO Unit := writeBytes p s.toUTF8
private def set (j : Json) (k : String) (v : Json) := j.setObjVal! k v

private def step (label : String) (action : IO α) : IO α := do
  try action catch e => throw (IO.userError s!"{label}: {e}")

def cleanupLink : IO Unit := do
  let root ← IO.FS.createTempDir
  withTreeCleanup root do
    let stage := root / "stage"
    let outside := root / "outside"
    IO.FS.createDir stage
    IO.FS.createDir outside
    IO.FS.writeFile (outside / "sentinel") "untouched"
    if Platform.isWindows then
      let windows := FilePath.mk ((← IO.getEnv "SystemRoot").getD "C:/Windows")
      let powershell := windows / "System32/WindowsPowerShell/v1.0/powershell.exe"
      let create := "try { New-Item -ErrorAction Stop -Type Junction -Path stage/linked -Target outside | Out-Null } " ++
        "catch [System.ComponentModel.Win32Exception] { if ($_.Exception.NativeErrorCode -in 5,1314) { exit 77 }; throw } " ++
        "catch [System.UnauthorizedAccessException] { exit 77 }"
      let proc ← IO.Process.output {
        cmd := powershell.toString
        cwd := root
        args := #["-NoProfile", "-NonInteractive", "-Command", create] }
      if proc.exitCode == 77 then
        IO.println "Skipping junction cleanup test: this account cannot create a junction"
        return
      ensure (proc.exitCode == 0) proc.stderr
    else discard <| run "ln" #["-s", "../outside", "stage/linked"] (some root)
    withTreeCleanup stage (pure ())
    ensure (!(← stage.pathExists) && (← IO.FS.readFile (outside / "sentinel")) == "untouched")
      "Cleanup followed a directory link"

private def rejects (label : String) (act : IO α) (reason : String) : IO Unit := do
  try discard act
  catch e =>
    ensure (e.toString.toLower.contains reason.toLower) s!"{label}: unexpected error: {e}"
    return
  throw (IO.userError s!"Expected rejection: {label}")

private def fakeBinding (before : Revision) (canary : String) : String :=
  "import History.V1\nnamespace PddEvolution\n" ++
  "structure ArchivedRevision where\n  release : String\n  sha256 : String\n" ++
  "structure UpdateIdentity where\n  before : ArchivedRevision\n  intermediate : List ArchivedRevision\n  after : String\n  environment : String\n" ++
  "structure UpdateInterface where\n  identity : UpdateIdentity\n  Program : Type\n  Obligations : Program → Prop\n  execute : Program → List String → IO UInt32\n" ++
  "structure CheckedUpdate (spec : UpdateInterface) where\n  program : spec.Program\n  certificate : spec.Obligations program\n" ++
  "def CheckedUpdate.run {spec : UpdateInterface} (v : CheckedUpdate spec) := spec.execute v.program\nend PddEvolution\n" ++
  "namespace Demo\ndef spec : PddEvolution.UpdateInterface := {\n" ++
  s!"  identity := ⟨⟨\"{before.release}\", \"{before.sha256}\"⟩, [⟨\"canary\", \"{canary}\"⟩], \"new\", \"fixture\"⟩\n" ++
  "  Program := Nat, Obligations := (· = 17)\n  execute := fun n args => do\n" ++
  "    let some path ← IO.getEnv \"PDD_TEST_OUTPUT\" | return 4\n    if args != [\"apply\"] then return 3\n" ++
  "    IO.FS.writeFile path (toString n)\n    return 0 }\n" ++
  "def program : Nat := History.V1.value\ntheorem proof : spec.Obligations program := History.V1.valid\n" ++
  "def checked : PddEvolution.CheckedUpdate spec := ⟨program, proof⟩\nend Demo\n"

structure Fixture where
  root : FilePath
  core : FilePath
  lake : FilePath
  older : FilePath
  oldPin : String
  canary : FilePath
  canaryPin : String
  source : FilePath
  sourcePin : String
  archive : FilePath
  updatePin : String
  plan : Json

def fixture (stage core lake : FilePath) : IO Fixture := do
  let tool ← toolInfo lake
  let selected ← stringField tool "toolchain"
  discard <| run "git" #["init","--quiet",stage.toString]
  let project := stage / "demo"
  let dep := stage / "pdd_core"
  for n in "lake-manifest.json" :: verifierSources true do
    writeBytes (dep / n) (← IO.FS.readBinFile (core / n))
  let mf ← loadJson (core / "lake-manifest.json")
  let localPkg := Json.mkObj [("name","pdd_core"),("type","path"),("scope",""),("dir","../pdd_core"),
    ("configFile","lakefile.lean"),("manifestFile","lake-manifest.json"),("inherited", false)]
  writeBytes (project / "lake-manifest.json")
    (jsonBytes (set (set mf "name" "demo") "packages" (.arr (#[localPkg] ++ (← asArray (← field mf "packages"))))))
  let package := fun (n : String) (p : FilePath) (cfg : String) (deps : List String) =>
    Json.arr #[.str n,.str p.toString,.str cfg,"lake-manifest.json",toJson deps]
  let workspace := Json.arr #[package "demo" project "lakefile.lean" ["pdd_core"], package "pdd_core" dep "lakefile.lean" []]
  let snapshot := fun (n ex : String) =>
    Release.buildSource workspace (stage / n) n [ex] [] selected (fun _ => pure ())
  let oldName := "History/V1.lean"
  let body := "namespace History.V1\ndef value : Nat := 17\ntheorem valid : value = 17 := rfl\nend History.V1\n".toUTF8
  let policy := Json.mkObj [("modules", toJson ["History.V1"]), ("roots", .arr #[Json.mkObj [
    ("module","History.V1"),("name","History.V1.valid")]]), ("contracts",.arr #[]),
    ("foundationModules",.arr #[]),("historicalModules",.arr #[]),("statements",.arr #[])]
  let oldMeta := Json.mkObj [("version",toJson 3),("kind","lean-history"),("toolchain",.str selected),
    ("archivedAt","2024-05-06T07:08:09Z"),("files",Json.mkObj [(oldName,.str (digest body))]),("foundations",Json.mkObj []),
    ("parents",Json.mkObj []),("policy",policy)]
  let header := jsonBytes oldMeta
  let oldPin := digest header
  let before : Revision := ⟨"v20240506070809Z-" ++ (oldPin.take 16).toString, oldPin⟩
  let older := stage / before.release
  discard <| step "freeze proof history" <| Release.publish older before.release [(oldName,body),("release.json",header)]
  write (project / "lakefile.lean") ("import Lake\nopen Lake DSL\npackage demo\n" ++
    "require pdd_core from \"../pdd_core\"\nlean_lib Example\nlean_lib History where\n" ++
    s!"  srcDir := \"history/{before.release}\"\n" ++
    "lean_exe UpdateDemo where\n  root := `Example.Main\n" ++
    "lean_exe ExampleTool where\n  root := `Example.Tool\n")
  -- A restored build must explicitly supply the pin of the staged manifest.
  -- The full release verifier is exercised in tests/PrepareWorkflow.lean.
  write (project / "Example/Tool.lean") ("import PddCore.Archive.Common\n" ++
    "def main (args : List String) : IO UInt32 := do\n" ++
    "  match args with\n  | [\"generate\", \"--check\"] => return 0\n" ++
    "  | [\"check\", \"--restored-source\", manifest, pin] =>\n" ++
    "    if ← (System.FilePath.mk \".git\").pathExists then return 1\n" ++
    "    return if PddCore.Archive.digest (← IO.FS.readBinFile manifest) == pin then 0 else 2\n" ++
    "  | _ => return 3\n")
  let canary := stage / "canary"
  let canaryPin ← step "freeze canary source" <| snapshot "canary" "Example.Main:main"
  discard <| copyRelease older (project / "history" / before.release) oldPin
  let binding := Json.mkObj [("module","Example.Binding"),("interface","Demo.spec"),("program","Demo.program"),
    ("proof","Demo.proof"),("checked","Demo.checked"),("mainModule","Example.Main"),("target","UpdateDemo")]
  let raw := Json.mkObj [("before", toJson before), ("intermediate",toJson [Revision.mk "canary" canaryPin]),
    ("after","new"),("environment","fixture"),("runtimeEnv",toJson ["PDD_TEST_OUTPUT"]),
    ("projectTool","ExampleTool"),("binding",binding)]
  let parsed ← step "read reviewed plan" <| readPlan raw
  write (project / "Example/Binding.lean") (fakeBinding before canaryPin)
  write (project / "Example/Main.lean") (mainSource parsed.binding)
  writeBytes (project / "plan.json") (jsonBytes raw)
  let source := stage / "new"
  let sourcePin ← step "freeze current source" <| snapshot "new" "Example.Binding:Demo.checked"
  let archive := stage / "fixture.pdd-update"
  let updatePin ← step "seal native update" <| freeze (project / "plan.json") source sourcePin archive [older,canary] [] lake dep
  return {root := stage, core := dep, lake, older, oldPin, canary, canaryPin, source, sourcePin, archive, updatePin, plan := raw}

def testOperate (f : Fixture) : IO Unit := do
  let observed := f.root / "observed"
  let config := f.root / "target.json"
  let plainPlan := Json.mkObj ((← fields f.plan).filter (fun (n, _) => n != "runtimeEnv"))
  let defaults ← readPlan plainPlan
  let plainTarget := Json.mkObj [("baseline", toJson defaults.before), ("environment", .str defaults.environment),
    ("args", .arr #[])]
  ensure (defaults.runtimeEnv.isEmpty && defaults.companions == Json.mkObj [] &&
    (← readTarget plainTarget defaults).env == Json.mkObj []) "Missing optional fields must use empty collections"
  let target := Json.mkObj [("baseline", ← field f.plan "before"),("environment","fixture"),("args",toJson ["apply"]),
    ("env",Json.mkObj [("PDD_TEST_OUTPUT",.str observed.toString)])]
  writeBytes config (jsonBytes target)
  let exec := fun yes => operate f.archive f.updatePin config yes
  ensure ((← exec false) == 0 && !(← observed.pathExists)) "Dry check ran the update"
  ensure ((← exec true) == 0 && (← IO.FS.readFile observed) == "17") "Verified runner did not execute archived program"
  IO.FS.removeFile observed
  rejects "wrong artifact" (operate f.archive f.oldPin config true) "SHA-256"
  rejects "reviewed runner" (operate f.archive f.updatePin config true (some f.oldPin)) "runner digest"
  writeBytes config (jsonBytes (set target "environment" "different"))
  rejects "environment" (exec true) "environment"
  writeBytes config (jsonBytes (set target "baseline" (toJson (Revision.mk "stale" f.oldPin))))
  rejects "baseline" (exec true) "baseline"
  writeBytes config (jsonBytes (set target "env" (Json.mkObj [("PATH","unbound")])))
  rejects "environment injection" (exec true) "environment keys"
  writeBytes config (jsonBytes (set target "args" (toJson ["private-argument"])))
  rejects "reviewed target" (operate f.archive f.updatePin config true none (some (digest (jsonBytes target)))) "target configuration"
  let receipt := f.root / "attempt"
  ensure ((← operate f.archive f.updatePin config true none none (some receipt)) == 3) "Lost runner exit code"
  let submitted ← IO.FS.readBinFile (receipt / "submitted.json")
  let first ← readJson submitted
  let returned ← loadJson (receipt / "returned.json")
  ensure ((← stringField first "updateSha256") == f.updatePin && (← field first "before") == (← field f.plan "before") &&
    (← stringField (← field first "after") "sha256") == f.sourcePin &&
    (← stringField first "targetSha256") == digest (jsonBytes (← loadJson config)) &&
    (← stringField returned "submittedSha256") == digest submitted && (← field returned "attempt") == (← field first "attempt") &&
    (← field returned "exitCode") == toJson 3) "Receipt does not identify this update"
  let text := String.fromUTF8! submitted
  ensure (!text.contains "private-argument" && !text.contains "PDD_TEST_OUTPUT") "Receipt disclosed target configuration"
  writeBytes config (jsonBytes target)
  rejects "used receipt" (operate f.archive f.updatePin config true none none (some receipt)) "exist"
  ensure (!(← observed.pathExists)) "Rejected operation ran"
  let contents ← Zip.read f.archive
  for (name, file) in [("source/packages/demo/Example/Main.lean", f.source / "packages/demo/Example/Main.lean"),
      ("history/" ++ f.oldPin ++ "/release.json", f.older / "release.json"),
      ("history/" ++ f.oldPin ++ "/History/V1.lean", f.older / "History/V1.lean")] do
    ensure (contents.toList.lookup name == some (← IO.FS.readBinFile file)) s!"Lost direct source member {name}"
  ensure (!(contents.any fun (n,_) => n == "source.pdd-release" || n.startsWith ("history/" ++ f.oldPin ++ "/packages/")))
    "Unexpected nested workspace in proof history"
  let manifest ← readJson (contents.toList.lookup "update.json").get!
  let runner ← stringField manifest "runner"
  let corrupt := f.root / "modified"
  for (name, reason) in [(runner,"sha-256"),("source/packages/demo/Example/Main.lean","sha-256"),
      ("history/" ++ f.oldPin ++ "/History/V1.lean","sha-256"),("other","inventory")] do
    let changed := (contents.filter (fun (n,_) => n != name)).push (name,"changed".toUTF8)
    Zip.write corrupt changed
    rejects name (operate corrupt (← fileDigest corrupt) config true) reason
  ensure (!(← observed.pathExists)) "Tampered update ran"
  -- A load failure after durable submission must leave the outcome unknown.
  let badBinary := "#!/pdd-test/missing/interpreter\n".toUTF8
  let badManifest := set manifest "files" (set (← field manifest "files") runner (.str (digest badBinary)))
  Zip.write corrupt ((contents.filter (fun (n,_) => n != runner && n != "update.json")) ++
    #[(runner,badBinary),("update.json",jsonBytes badManifest)])
  let pending := f.root / "incomplete"
  try discard <| operate corrupt (← fileDigest corrupt) config true none none (some pending)
  catch _ => pure ()
  ensure ((← (pending / "submitted.json").pathExists) && !(← (pending / "returned.json").pathExists)) "Lost pending receipt"

def testSources (f : Fixture) : IO Unit := do
  let m ← Release.verify f.source f.sourcePin
  let p ← readPlan f.plan
  let prior := [(f.oldPin, f.older), (f.canaryPin, f.canary)]
  let oldMeta ← Release.verify f.older f.oldPin
  let prev := [(f.oldPin,oldMeta), (f.canaryPin, ← Release.verify f.canary f.canaryPin)]
  let read := fun n => Release.readSource f.source n (m.getObjValD "files")
  let compiler := Json.mkObj [("toolchain",← field m "toolchain")]
  rejects "unregistered proof" (verifyProvenance read (set m "parents" (Json.mkObj [])) prev f.plan p compiler) "registered"
  let unknown := set oldMeta "parents" (Json.mkObj [("history/missing", .str (digest "missing".toUTF8))])
  rejects "historical dependency" (verifyProvenance read m ((f.oldPin,unknown) :: prev.tail!) f.plan p compiler) "missing dependency"
  rejects "missing history" (verifyProvenance read m prev.tail! f.plan p compiler) "historical"
  let wrongBefore := {p with before := {p.before with release := "wrong"}}
  rejects "timestamped revision" (verifyProvenance read m prev f.plan wrongBefore compiler) "historical revision"
  rejects "external plan" (verifyProvenance read m prev (set f.plan "runtimeEnv" (.arr #[])) p compiler) "plan is absent"
  rejects "proof history is not build source" (verifyProvenance read oldMeta prev f.plan p compiler) "build-source"
  let deep := f.root / String.join (List.replicate 8 "nested-release-") / String.join (List.replicate 5 "history-directory-")
  let restored ← restoreSources f.source m prior deep
  let sourceManifest := f.source / "release.json"
  verifyRestored restored sourceManifest f.sourcePin
  rejects "workspace manifest substitution"
    (verifyRestored restored sourceManifest f.canaryPin) "digest mismatch"
  writeBytes (restored / "Unregistered.lean") "def unregistered := 0\n".toUTF8
  rejects "injected project source" (verifyRestored restored sourceManifest f.sourcePin)
    "unexpected or changed restored input"
  IO.FS.removeFile (← ioPath (restored / "Unregistered.lean"))
  writeBytes (restored / ".lake/package-overrides.json") "{}".toUTF8
  rejects "replaced package overrides" (verifyRestored restored sourceManifest f.sourcePin)
    "unexpected or changed restored input"
  let history := "history/" ++ p.before.release
  discard <| Release.verify (restored / history) f.oldPin p.before.release
  ensure ((← IO.FS.readFile (← ioPath (restored / history / "History/V1.lean"))) == (← IO.FS.readFile (f.older / "History/V1.lean")))
    "Nested history did not retain its source"
  let wrong := { p with binding := {p.binding with checked := "Demo.other"} }
  rejects "entry binding" (buildRunner f.source m f.sourcePin prior wrong (f.root / "wrong") f.lake f.core) "does not directly run"
  -- Rebind installed history to a different, logically equivalent source.
  let alternate := f.root / "different"
  discard <| copyRelease f.source alternate f.sourcePin
  let change := "packages/demo/lakefile.lean"
  let cfg := (← IO.FS.readFile (alternate / change)).replace history "shadow"
  let shadow := "packages/demo/shadow/History/V1.lean"
  let implementation := (← IO.FS.readFile (f.older / "History/V1.lean")).replace ":= 17" ":= 16 + 1"
  write (alternate / change) cfg
  write (alternate / shadow) implementation
  let files := set (set (← field m "files") change (.str (digest cfg.toUTF8))) shadow (.str (digest implementation.toUTF8))
  let different := set m "files" files
  writeBytes (alternate / "release.json") (jsonBytes different)
  rejects "shadowed import" (buildRunner alternate different (digest (jsonBytes different)) prior p
    (f.root / "shadowed") f.lake f.core) "--linked"
  rejects "different proof identity" (buildRunner f.source m f.sourcePin prior {p with after := "other"} (f.root / "bad-id") f.lake f.core)
    "PddUpdateArchiveGate.lean"

end UpdateArchiveTest

def main : IO Unit := do
  ArchiveInterop.check
  UpdateArchiveTest.cleanupLink
  UpdateArchiveTest.rejects "Unicode portable archive identity" (checkMemberPaths ["cafÉ", "café"]) "collision"
  UpdateArchiveTest.rejects "full Unicode case folding" (checkMemberPaths ["Straße", "STRASSE"]) "collision"
  UpdateArchiveTest.rejects "nested under file" (checkMemberPaths ["Readme", "README/child"]) "directory"
  UpdateArchiveTest.rejects "file replaces directory" (checkMemberPaths ["bin/file", "BIN"]) "collision"
  let core ← IO.FS.realPath "."
  let lake := (← Lean.findSysroot) / "bin" / (if System.Platform.isWindows then "lake.exe" else "lake")
  -- Lake itself must compile and link projects below this directory.
  -- Some Windows sandbox temp directories already exceed 140 characters.
  let tmp := core / ".lake" / ("update-test-" ++ ((digest (← IO.getRandomBytes 16)).take 12).toString)
  IO.FS.createDir tmp
  withTreeCleanup tmp do
    let f ← UpdateArchiveTest.step "set up archive" <| UpdateArchiveTest.fixture tmp core lake
    UpdateArchiveTest.step "native runtime" <| UpdateArchiveTest.testOperate f
    UpdateArchiveTest.step "source verification" <| UpdateArchiveTest.testSources f
  IO.println "Native update archive tests passed"
