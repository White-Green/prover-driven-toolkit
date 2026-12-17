import PddCore.Archive.UpdatePlan
import Std.Internal.UV.System

open System Lean
namespace PddCore.Archive.Update

def stringField (j : Json) (name : String) : IO String := do asString (← field j name)

def toolInfo (lake : FilePath) : IO Json := do
  let lean := lake.withFileName (if System.Platform.isWindows then "lean.exe" else "lean")
  let version := (← run lean.toString #["--version"]).trimAscii.toString
  let ver :: triple :: git :: _ := (version.drop "Lean (version ".length).toString.splitOn ", "
    | throw (IO.userError s!"Unrecognized Lean version: {version}")
  ensure (version.startsWith "Lean (version " && git.startsWith "commit " && !triple.isEmpty) "Invalid compiler identity"
  return Json.mkObj [("toolchain", toJson (ver ++ "@" ++ (git.drop 7).toString)),
    ("triple", .str triple), ("lean", .str (← fileDigest lean)), ("lake", .str (← fileDigest lake))]

def writeBytes (path : FilePath) (data : ByteArray) : IO Unit := do
  IO.FS.createDirAll (← ioPath (path.parent.getD "."))
  IO.FS.writeBinFile (← ioPath path) data

def copyRelease (source dest : FilePath) (pin : String) : IO Json := do
  let metadata ← Release.verify source pin
  let files ← field metadata "files"
  let inventory ← stringFields files
  checkMemberPaths ("release.json" :: inventory.map Prod.fst)
  IO.FS.createDirAll (← ioPath dest)
  for (name, hash) in inventory do
    let bytes ← IO.FS.readBinFile (← ioPath (source / name))
    ensure (digest bytes == hash) s!"Source changed while staging: {name}"
    writeBytes (dest / name) bytes
  let header ← IO.FS.readBinFile (← ioPath (source / "release.json"))
  ensure (digest header == pin) "Manifest changed while staging"
  writeBytes (dest / "release.json") header
  return ← Release.verify dest pin

private def staged (root name : String) : Bool :=
  !(name.splitOn "/").contains ".lake" || name == "packages/" ++ root ++ "/.lake/package-overrides.json"

def restoreSources (source : FilePath) (sourceMeta : Json) (previous : List (String × FilePath)) (work : FilePath) : IO FilePath := do
  requireBuildSource sourceMeta
  let packages ← fields (← field sourceMeta "packages")
  let root ← stringField sourceMeta "root"
  ensure ((packages.lookup root).isSome) "Missing workspace root"
  let mut overrides := []
  for (name, pkg) in packages do
    discard <| checkedPath name
    ensure (!name.contains '/') "Invalid Lake package name"
    keys pkg ["config","manifest","deps"]
    let cfg ← checkedPath (← stringField pkg "config")
    let mf ← checkedPath (← stringField pkg "manifest")
    let deps : List String ← IO.ofExcept (fromJson? (← field pkg "deps"))
    ensure (deps.all (fun d => (packages.lookup d).isSome)) "Incomplete Lake dependency graph"
    if name != root then
      overrides := (name, Json.mkObj [("name", .str name), ("type", .str "path"), ("dir", .str ("../" ++ name)),
        ("scope", .str ""), ("configFile", .str cfg), ("manifestFile", .str mf), ("inherited", .bool false)]) :: overrides
  let overrideName := "packages/" ++ root ++ "/.lake/package-overrides.json"
  let supplied ← loadJson (source / overrideName)
  let specs ← asArray (← field supplied "packages")
  let pairs ← specs.toList.mapM fun p => do return (← stringField p "name", p)
  ensure ((← field supplied "version") == .str "1.2.0" && pairs.length == overrides.length &&
    distinct (pairs.map Prod.fst) && pairs.all (fun (n,p) => overrides.lookup n == some p))
    "Source package overrides must resolve inside the verified workspace"
  let sources ← stringFields (← field sourceMeta "files")
  let parents ← getParents sourceMeta
  checkMemberPaths ((sources ++ parents).map Prod.fst)
  for (name, pin) in sources ++ parents do
    let parts := (← checkedPath name).splitOn "/"
    ensure (parts.length ≥ 3 && parts[0]? == some "packages" && parts[1]?.any (fun pkg => (packages.lookup pkg).isSome))
      s!"Unexpected source member {name}"
    if !staged root name then continue
    if (parents.lookup name).isSome then
      let some parent := previous.lookup pin | throw (IO.userError "Missing required historical release")
      discard <| copyRelease parent (work / name) pin
    else writeBytes (work / name) (← Release.readSource source name (← field sourceMeta "files"))
  return work / "packages" / root

/-- Recheck the exact app, dependencies, overrides and history on which the
    project verifier is about to run. Lake's output directories are disposable.
    No checkout, remote or neighbouring development repository is consulted. -/
def verifyRestored (app manifest : FilePath) (expected : String) : IO Unit := do
  checkSha expected
  let bytes ← IO.FS.readBinFile (← ioPath manifest)
  ensure (digest bytes == expected) "Restored workspace manifest digest mismatch"
  let metadata ← readJson bytes
  requireBuildSource metadata
  let root ← stringField metadata "root"
  let some packages := app.parent | throw <| IO.userError "Missing restored packages directory"
  ensure (packages.fileName == some "packages" && app.fileName == some root)
    "Restored application is not the recorded root package"
  let some work := packages.parent | throw <| IO.userError "Missing restored workspace"
  let names := (← fields (← field metadata "packages")).map Prod.fst
  ensure (names.contains root) "Missing restored root package"
  let inputs ← stringFields (← field metadata "files")
  let parents ← getParents metadata
  checkMemberPaths ((inputs ++ parents).map Prod.fst)
  let mut required : Std.TreeMap String String := {}
  for (name, pin) in inputs ++ parents do
    let "packages" :: pkg :: _ :: _ := name.splitOn "/"
      | throw <| IO.userError s!"Invalid restored path: {name}"
    ensure (names.contains pkg) s!"Unregistered restored package for {name}"
    if staged root name then required := required.insert name pin
  let overrides := "packages/" ++ root ++ "/.lake/package-overrides.json"
  ensure (required.contains overrides) "Missing restored Lake package overrides"
  let mut todo := ["packages", overrides]
  while let name :: rest := todo do
    todo := rest
    let path := work / name
    let kind := (← (← ioPath path).symlinkMetadata).type
    ensure (kind == .dir || kind == .file) s!"Unexpected restored path: {name}"
    if let some pin := parents.lookup name then
      discard <| Release.verify path pin
      required := required.erase name
    else if kind == .dir then
      for entry in ← readEntries path do
        if entry.fileName != ".lake" then todo := (name ++ "/" ++ entry.fileName) :: todo
    else
      ensure (required.get? name == some (← fileDigest path)) s!"Unexpected or changed restored input: {name}"
      required := required.erase name
  ensure required.isEmpty s!"Missing restored inputs: {required.keys.take 3}"

private def within (root file : FilePath) : Bool :=
  root.normalize.components.isPrefixOf file.normalize.components && root.normalize != file.normalize

private def checkedText (path : FilePath) : IO String := do
  return (← IO.FS.readFile (← ioPath path)).replace "\r\n" "\n"

private def sameTool (core live : FilePath) (name : String) : IO Unit := do
  ensure ((← checkedText (core / name)) == (← checkedText (live / name)))
    s!"Archived verification tool differs from the builder's trusted pdd-core: {name}"

/-- Exact implementations the reconstructed verifier executes from the archived core package. -/
def verifierSources (linked : Bool) : List String :=
  let required := ["lakefile.lean", "PddCore/Trust.lean"]
  if !linked then required else required ++
    ["PddCore/Basic.lean", "PddCore/SourcePolicy.lean", "PddCore/HistoryPolicy.lean",
     "PddCore/HistoryVocabulary.lean", "PddCore/SemanticHistory.lean", "PddCore/StateHistory/Manifest.lean",
     "PddCore/Archive/Path.lean", "PddCore/Archive/Cleanup.lean", "PddCore/Archive/Common.lean", "PddCore/Archive/History.lean",
     "PddCore/Archive/Release.lean", "PddCore/Archive/ReleaseMain.lean", "PddCore/Archive/Args.lean",
     "PddCore/Archive/Sha256.lean"]

private def archiveLakeEnv (lake : FilePath) : IO (Array (String × Option String)) := do
  let mut env := #[]
  for (key, value) in ← Std.Internal.UV.System.osEnviron do
    let k := key.toUpper
    unless ["LEAN", "LAKE", "ELAN_"].any (fun p => k.startsWith p) ||
      ["PATH","LD_PRELOAD","DYLD_INSERT_LIBRARIES"].contains k do
      env := env.push (key, some value)
  let paths ← archiveChildPath (some (lake.parent.getD "."))
  return env ++ #[("PATH", some paths), ("LAKE_NO_CACHE", some "1"), ("LAKE_ARTIFACT_CACHE", some "false")]

def buildRunner (source : FilePath) (sourceMeta : Json) (sourceSha : String)
    (previous : List (String × FilePath)) (plan : Plan)
    (work lake coreDir : FilePath) : IO FilePath := do
  let root ← IO.FS.realPath (← restoreSources source sourceMeta previous work)
  let core := work / "packages" / "pdd_core"
  let mut histories := []
  for (name, pin) in ← getParents sourceMeta do
    let folder := work / name
    let saved ← loadJson (folder / "release.json")
    if Release.isHistory saved then
      histories := (folder, pin, ← Release.manifestRevision saved pin) :: histories
  for name in verifierSources (!histories.isEmpty) do sameTool core coreDir name
  let env ← archiveLakeEnv lake
  let runLake := fun (args : Array String) (extra : Array (String × Option String)) => do
    let proc ← IO.Process.spawn {
      cmd := lake.toString, cwd := some root
      args := #["--offline","--no-cache"] ++ args, inheritEnv := false, env := env ++ extra }
    ensure ((← proc.wait) == 0) s!"Archived Lake command failed: {args}"
  let info := work / "target.json"
  let b := plan.binding
  runLake #["run","pdd_core/updateTargetInfo",b.target,b.mainModule,info.toString] #[]
  let #[mainValue, nativeValue, graph] ← asArray (← loadJson info)
    | throw (IO.userError "Invalid update target metadata")
  let mainPath ← asString mainValue
  let nativePath ← asString nativeValue
  let resolved ← asArray graph
  let packages ← fields (← field sourceMeta "packages")
  let mut names := []
  for entry in resolved do
    let #[pkgName, directory, cfg, mf, deps] ← asArray entry
      | throw (IO.userError "Invalid resolved package record")
    let n ← asString pkgName
    let p ← asString directory
    let some pkg := packages.lookup n | throw (IO.userError "Unexpected package in resolved graph")
    ensure ((← IO.FS.realPath (root / p)) == (← IO.FS.realPath (work / "packages" / n)) &&
      (← field pkg "config") == cfg && (← field pkg "manifest") == mf && (← field pkg "deps") == deps)
      "Lake resolved a different package graph or a path outside the archived workspace"
    names := n :: names
  ensure (names.mergeSort == (packages.map Prod.fst).mergeSort) "Incomplete resolved graph"
  let mainPath ← IO.FS.realPath (root / mainPath)
  let native := (root / nativePath).normalize
  ensure (within root mainPath && within root native && !native.components.contains ".." && mainPath != native)
    "Target must build a staged root-package executable"
  ensure ((← checkedText mainPath) == mainSource b) "Native entry does not directly run the certified update"
  ensure (!(← native.pathExists)) "Unexpected prebuilt runner in source archive"
  let packageName ← stringField sourceMeta "root"
  if let some tool := plan.projectTool then
    runLake #["exe",packageName ++ "/" ++ tool,"generate","--check"] #[]
    let manifest := source / "release.json"
    runLake #["exe",packageName ++ "/" ++ tool,"check","--restored-source",manifest.toString,sourceSha] #[]
    ensure ((← checkedText mainPath) == mainSource b) "Project verification changed the native entry"
  for (folder, pin, rev) in histories do
    runLake #["run","pdd_core/releaseArchive","verify", rev, folder.toString, pin, "--linked"] #[]
  runLake #["build",packageName ++ "/" ++ b.target,"PddCore.Trust"] #[]
  let gate := work / "PddUpdateArchiveGate.lean"
  let oleans := work / "audit"
  IO.FS.writeFile gate (bindingSource plan)
  IO.FS.createDir oleans
  runLake #["env","lean","-DwarningAsError=true","--trust=0","-R",work.toString,"-o",
    (oleans / "PddUpdateArchiveGate.olean").toString,gate.toString] #[]
  let audit := work / "Check.lean"
  IO.FS.writeFile audit ("import PddCore.Trust\n\ndef main : IO UInt32 := do\n" ++
    "  let check : PddCore.AssumptionCheck := {\n    generatedFile := \"\"\n" ++
    "    importModule := `PddUpdateArchiveGate\n    rules := [PddCore.AssumptionRule.withLeanFoundations [\n" ++
    "      `PddArchiveGate.identity, `PddArchiveGate.obligations,\n" ++
    "      `PddArchiveGate.bound, `PddArchiveGate.runner]] }\n  return if ← check.audit then 0 else 1\n")
  runLake #["env","lean","--run",audit.toString] #[("LEAN_PATH", some oleans.toString)]
  let real ← IO.FS.realPath native
  ensure ((← native.symlinkMetadata).type == .file && within root real && real.normalize == native.normalize)
    "Missing or redirected built executable"
  return real

end PddCore.Archive.Update
