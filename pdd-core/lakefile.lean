import Lake
open Lake DSL

package pdd_core where

@[default_target]
lean_lib PddCore where

lean_lib Zip where
  srcDir := "vendor/lean-zip"
  globs := #[.submodules `Zip]

lean_lib ZipCommon where
  srcDir := "vendor/lean-zip"
  globs := #[.submodules `ZipCommon]

lean_lib PddArchiveSystem where
  srcDir := if System.Platform.isWindows then "platform/windows" else "platform/posix"

lean_lib PddArchiveTestSupport where
  roots := #[`tests.ArchiveInterop, `tests.StateEdition]

-- These development commands run under Lake. Share the installed Lean runtime
-- on Windows instead of linking a separate copy into every tool and test.
lean_exe PddReleaseArchive where
  root := `PddCore.Archive.ReleaseMain
  supportInterpreter := System.Platform.isWindows

lean_exe PddUpdateArchive where
  root := `PddCore.Archive.UpdateMain
  supportInterpreter := System.Platform.isWindows

lean_exe PddHistoryTool where
  root := `PddCore.HistoryMain
  supportInterpreter := System.Platform.isWindows

lean_exe PddCi where
  root := `PddCore.CiMain
  supportInterpreter := System.Platform.isWindows

lean_exe pdd.ci where
  root := `PddCore.CiAlias
  supportInterpreter := System.Platform.isWindows

lean_exe PddCiTest where
  root := `tests.Ci
  supportInterpreter := System.Platform.isWindows

lean_exe PddReleasePreparationTest where
  root := `tests.ReleasePreparation
  supportInterpreter := System.Platform.isWindows

lean_exe PddPrepareWorkflowTest where
  root := `tests.PrepareWorkflow
  supportInterpreter := System.Platform.isWindows

lean_exe PddStateLayoutTest where
  root := `tests.StateLayout
  supportInterpreter := System.Platform.isWindows

lean_exe PddCoreUpdateArchiveTest where
  root := `tests.UpdateArchive
  supportInterpreter := System.Platform.isWindows

lean_exe PddCoreReleaseArchiveTest where
  root := `tests.ReleaseArchive
  supportInterpreter := System.Platform.isWindows

lean_lib PddCoreTestFixtures where
  srcDir := "tests"
  roots := #[`PddCoreTestFixtures.TrustAuditFixture, `PddCoreTestFixtures.TrustAuditClean,
             `PddCoreTestFixtures.History.Port, `PddCoreTestFixtures.History.Prior,
             `PddCoreTestFixtures.History.Current, `PddCoreTestFixtures.History.Leak,
             `PddCoreTestFixtures.History.PrivateUse, `PddCoreTestFixtures.History.ClaimSet,
             `PddCoreTestFixtures.History.NativeOverride]

lean_exe PddCoreSourcePolicyTest where
  root := `PddCore.SourcePolicyTest
  supportInterpreter := true

lean_exe PddCoreSourcePolicyAstTest where
  root := `PddCore.SourcePolicyAstTest
  supportInterpreter := true

lean_exe PddCoreTrustAuditTest where
  root := `PddCore.TrustAuditTest
  supportInterpreter := true

lean_exe PddSemanticHistory where
  root := `PddCore.SemanticHistory
  supportInterpreter := true

def runProcess (cmd : String) (args : Array String) : ScriptM UInt32 := do
  let child <- IO.Process.spawn { cmd := cmd, args := args }
  child.wait

/-- A consuming package only needs to declare its configured PddProjectTool.
    Resolve it in the application, never in another workspace dependency. -/
private def projectCommand (command : String) (args : List String) : ScriptM UInt32 := do
  let ws ← getWorkspace
  unless (ws.root.findLeanExe? `PddProjectTool).isSome do
    error "Declare lean_exe PddProjectTool in the application lakefile"
  runProcess ws.lakeEnv.lake.lake.toString
    (#["exe", s!"{ws.root.baseName}/PddProjectTool", command] ++ args.toArray)

script pdd.generate args do projectCommand "generate" args

script pdd.check args do
  let fresh ← projectCommand "generate" ["--check"]
  if fresh != 0 then return fresh
  projectCommand "check" args

private def historyCommand (family : String) (args : List String) : ScriptM UInt32 := do
  let ws ← getWorkspace
  runProcess ws.lakeEnv.lake.lake.toString
    (#["exe", "pdd_core/PddHistoryTool", family] ++ args.toArray)

script pdd.spec args do historyCommand "spec" args
script pdd.release args do historyCommand "release" args

/-- Recheck the current source with its built module's transitive import
    artifacts. This also works when nested launches lose the outer LEAN_PATH. -/
script checkSource args do
  let [file] := args | error "expected a Lean source file"
  let ws ← getWorkspace
  let path ← IO.FS.realPath file
  let mut argv := #[path.toString, "--trust=0"]
  if let some mod := ws.findModuleBySrc? path then
    if ← mod.setupFile.pathExists then
      argv := argv ++ #["--setup", mod.setupFile.toString]
  let child ← IO.Process.spawn {
    cmd := ws.lakeEnv.lean.lean.toString
    args := argv
    env := #[("LEAN_PATH", some ws.leanPath.toString)] }
  child.wait

/-- Resolve saved sources, or discover the local import closure of selected
    entries. The latter stops at each registered library and predecessor. -/
script historyContext args do
  let [input, output] := args | error "expected request.json and result.json"
  let ws ← getWorkspace
  let request ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile input)
  let discover := request.getObj?.isOk
  let (names, sourceDir, stops) ← IO.ofExcept <| do
    if discover then
      return (← request.getObjValAs? (List String) "roots", none,
        ← request.getObjValAs? (List String) "boundaries")
    let (names, dir) ← (Lean.fromJson? request : Except String (List String × Option String))
    return (names, dir, [])
  let mut modules := #[]
  let mut compiler := []
  let mut pending := names
  let mut visited : Std.HashSet String := {}
  while let name :: remaining := pending do
    pending := remaining
    if visited.contains name then continue
    visited := visited.insert name
    let candidates := (ws.findModules name.toName).toList
    let found ← candidates.filterM fun m => m.leanFile.pathExists
    if found.length > 1 then error s!"ambiguous history module {name}"
    let live := found.head?
    if let some m := live then
      compiler := (name, Lean.Json.mkObj [
        ("options", Lean.toJson m.leanOptions),
        ("args", Lean.toJson (m.weakLeanArgs ++ m.leanArgs)),
        ("native", Lean.toJson (!m.plugins.isEmpty || !m.dynlibs.isEmpty))]) :: compiler
    let path := if discover && !stops.contains name && live.any (·.pkg.baseName == ws.root.baseName)
      then live.map (·.leanFile)
      else sourceDir.map (fun dir => Lean.modToFilePath ⟨dir⟩ name.toName "lean")
    let mut imports := #[]
    if let some p := path then
      if ← p.pathExists then
        let hdr ← Lean.parseImports' (← IO.FS.readFile p) p.toString
        imports := hdr.imports.map (·.module.toString)
        if discover then
          pending := imports.toList.filter (fun dep =>
            !(visited.contains dep || ["Init", "Std", "Lean", "Lake"].contains (dep.splitOn ".").head!)) ++ pending
    modules := modules.push <| Lean.Json.arr #[Lean.toJson name,
      Lean.toJson (live.map (·.pkg.baseName.toString)), Lean.toJson (live.map (·.leanFile.toString)),
      Lean.toJson imports, Lean.toJson (live.map (·.oleanFile.toString)),
      Lean.toJson (live.map (·.setupFile.toString))]
  let some core := ws.findPackageByName? `pdd_core | error "pdd_core is missing"
  let some auditor := core.findLeanExe? `PddSemanticHistory | error "semantic history auditor is missing"
  IO.FS.writeFile output (Lean.Json.mkObj [
    ("root", Lean.toJson ws.root.baseName.toString), ("modules", Lean.Json.arr modules),
    ("compiler", Lean.Json.mkObj compiler),
    ("lean", Lean.toJson ws.lakeEnv.lean.lean.toString), ("auditor", Lean.toJson auditor.file.toString),
    ("search", Lean.toJson ws.leanPath.toString),
    ("toolchain", Lean.toJson s!"{Lean.versionString}@{ws.lakeEnv.leanGithash}")]).compress
  return 0

/-- History freezes resolve selected application modules. Only native builds
    need a copy of Lake's entire resolved workspace. -/
script releaseArchive args do
  let ws ← getWorkspace
  let mut argv := #["exe", "pdd_core/PddReleaseArchive"] ++ args.toArray
  if args.head? == some "build-source" then
    let packages := ws.packages.map fun pkg => Lean.Json.arr #[
      Lean.toJson pkg.baseName.toString, Lean.toJson pkg.dir.toString,
      Lean.toJson pkg.relConfigFile.toString, Lean.toJson pkg.relManifestFile.toString,
      Lean.toJson (pkg.depPkgs.map (·.baseName.toString))]
    argv := argv ++ #["--workspace", (Lean.Json.arr packages).compress,
      "--toolchain", s!"{Lean.versionString}@{ws.lakeEnv.leanGithash}"]
  runProcess ws.lakeEnv.lake.lake.toString argv

/-- Resolve the native target through Lake itself in the reconstructed workspace. -/
script updateTargetInfo args do
  let [exeName, moduleName, output] := args | error "expected TARGET MODULE OUTPUT"
  let ws ← getWorkspace
  let some exe := ws.root.findLeanExe? exeName.toName | error s!"unknown root executable {exeName}"
  unless exe.root.name == moduleName.toName do error s!"{exeName} does not build {moduleName}"
  let resolved := ws.packages.map fun pkg => Lean.Json.arr #[
    Lean.toJson pkg.baseName.toString, Lean.toJson pkg.dir.toString,
    Lean.toJson pkg.relConfigFile.toString, Lean.toJson pkg.relManifestFile.toString,
    Lean.toJson (pkg.depPkgs.map (·.baseName.toString))]
  IO.FS.writeFile output (Lean.Json.arr #[Lean.toJson exe.root.leanFile.toString,
    Lean.toJson exe.file.toString, Lean.Json.arr resolved]).compress
  return 0

/-- Build and seal, check, or run a source- and proof-bound native state update. -/
script updateArchive args do
  let ws ← getWorkspace
  let mut argv := #["exe", "pdd_core/PddUpdateArchive"] ++ args.toArray
  if args.head? == some "freeze" then
    let some core := ws.findPackageByName? `pdd_core | error "pdd_core package is missing"
    argv := argv ++ #["--lake", ws.lakeEnv.lake.lake.toString,
      "--core-dir", core.dir.toString]
  runProcess ws.lakeEnv.lake.lake.toString argv

@[test_driver]
script tests do
  let ci ← runProcess "lake" #["exe", "PddCiTest"]
  if ci != 0 then return ci
  let state ← runProcess "lake" #["exe", "PddStateLayoutTest"]
  if state != 0 then return state
  let preparation ← runProcess "lake" #["exe", "PddReleasePreparationTest"]
  if preparation != 0 then return preparation
  let workflow ← runProcess "lake" #["exe", "PddPrepareWorkflowTest"]
  if workflow != 0 then return workflow
  let built ← runProcess "lake" #["build", "PddReleaseArchive"]
  if built != 0 then return built
  let archiveResult ← runProcess "lake" #["exe", "PddCoreReleaseArchiveTest"]
  if archiveResult != 0 then return archiveResult
  let semanticResult ← runProcess "lake" #["env", "lean", "--run", "tests/HistoryArchive.lean"]
  if semanticResult != 0 then return semanticResult
  let updateResult ← runProcess "lake" #["exe", "PddCoreUpdateArchiveTest"]
  if updateResult != 0 then return updateResult
  let source ← runProcess "lake" #["exe", "PddCoreSourcePolicyTest"]
  if source != 0 then return source
  let astResult ← runProcess "lake" #["exe", "PddCoreSourcePolicyAstTest"]
  if astResult != 0 then return astResult
  let fixture ← runProcess "lake" #["build", "PddCoreTestFixtures", "PddSemanticHistory"]
  if fixture != 0 then return fixture
  let historyResult ← runProcess "lake" #["env", "lean", "tests/SemanticHistory.lean"]
  if historyResult != 0 then return historyResult
  let auditResult ← runProcess "lake" #["exe", "PddCoreTrustAuditTest"]
  if auditResult != 0 then return auditResult
  let freshnessResult ← runProcess "lake"
    #["env", "lean", "--run", "tests/VerificationRootFreshness.lean"]
  if freshnessResult != 0 then return freshnessResult
  runProcess "lake" #["env", "lean", "--run", "tests/GeneratedFileIdentity.lean"]
