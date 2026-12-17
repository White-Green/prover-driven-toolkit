import PddCore.Archive.UpdateBuild
import PddCore.Archive.Zip
import PddCore.Archive.Receipt
import Std.Time

open System Lean
namespace PddCore.Archive.Update

open PddCore.Archive.Receipt

private def host : IO Json := do
  let sys ← Std.Internal.UV.System.osUname
  let os := if System.Platform.isWindows then "win32" else if System.Platform.isOSX then "darwin" else sys.sysname.toLower
  let machine := sys.machine.toLower
  let machine := if System.Platform.isWindows && machine == "x86_64" then "amd64" else machine
  return Json.mkObj [("os", .str os), ("arch", .str machine)]

private def inventory (sourceMeta : Json) (pin : String) : IO (List (String × String)) := do
  discard <| Release.manifestRevision sourceMeta pin
  let files ← stringFields (← field sourceMeta "files")
  ensure ((files.lookup "release.json").isNone) "Source manifest contains itself"
  return ("release.json", pin) :: files

private def freshId : IO String := do
  let bytes ← IO.getRandomBytes 16
  let bytes := (bytes.set! 6 ((bytes[6]! &&& 0x0f) ||| 0x40)).set! 8 ((bytes[8]! &&& 0x3f) ||| 0x80)
  let mut result := ""
  for i in [:16] do
    if [4, 6, 8, 10].contains i then result := result.push '-'
    let b := bytes[i]!.toNat
    result := (result.push (b / 16).digitChar).push (b % 16).digitChar
  return result

private def withAdjacentStage (output : FilePath) (f : FilePath → IO α) : IO α := do
  let parent := output.parent.getD "."
  IO.FS.createDirAll parent
  let stage := (← IO.FS.realPath parent) / (".pdd-freeze-" ++ (← freshId))
  IO.FS.createDir stage
  withTreeCleanup stage (f stage)

def freeze (planPath sourcePath : FilePath) (sourceSha : String) (output : FilePath)
    (parents companions : List FilePath) (lake coreDir : FilePath) : IO String := do
  let raw ← loadJson planPath
  let plan ← readPlan raw
  let lake ← IO.FS.realPath lake
  let compiler ← toolInfo lake
  checkSha sourceSha
  withAdjacentStage output fun stage => do
    let some name := output.fileName | throw (IO.userError "Expected a file name for the update")
    let destination := stage.parent.get! / name
    for input in sourcePath :: parents do
      let root ← IO.FS.realPath input
      ensure (!root.normalize.components.isPrefixOf stage.normalize.components) "Place the update outside the source release"
    let source := stage / "source"
    let sourceMeta ← copyRelease sourcePath source sourceSha
    let mut previous := []
    let mut metadata := []
    let mut snapshots := [("source", source, sourceMeta, sourceSha)]
    for (p, index) in parents.zipIdx do
      let pin ← Release.releaseDigest p
      ensure ((previous.lookup pin).isNone) "Duplicate historical release"
      let dest := stage / s!"parent-{index}"
      let m ← copyRelease p dest pin
      previous := (pin, dest) :: previous
      metadata := (pin, m) :: metadata
      snapshots := ("history/" ++ pin, dest, m, pin) :: snapshots
    verifyProvenance (fun n => Release.readSource source n (sourceMeta.getObjValD "files")) sourceMeta metadata raw plan compiler
    let native ← buildRunner source sourceMeta sourceSha previous plan (stage / "work") lake coreDir
    let runner := "native/" ++ native.fileName.get!
    let mut payload := #[(runner, ← IO.FS.readBinFile (← ioPath native))]
    for path in companions do
      let name ← checkedPath (path.fileName.getD "")
      payload := payload.push ("native/" ++ name, ← IO.FS.readBinFile (← ioPath path))
    ensure (distinct (payload.toList.map (fun (n,_) => pathFold n))) "Duplicate native companion"
    let nativePins := payload.toList.map fun (n,b) => (n, Json.str (digest b))
    let companionPins := (nativePins.filter (fun (n,_) => n != runner)).map fun (n,pin) => ((n.drop 7).toString, pin)
    ensure (Json.mkObj companionPins == plan.companions) "Native companions differ from the reviewed plan"
    let manifest := Json.mkObj [("format", toJson 2), ("plan", raw), ("source", .str sourceSha), ("platform", ← host),
      ("compiler", compiler), ("runner", .str runner), ("parents", toJson ((previous.map Prod.fst).mergeSort)),
      ("files", Json.mkObj nativePins)]
    let mut members := #[("update.json", jsonBytes manifest), ("Binding.lean", (bindingSource plan).toUTF8)]
    for (dir, folder, m, pin) in snapshots.mergeSort (fun a b => a.1 ≤ b.1) do
      for (name, sum) in (← inventory m pin).mergeSort (fun a b => a.1 ≤ b.1) do
        discard <| checkedPath name
        let content ← IO.FS.readBinFile (← ioPath (folder / name))
        ensure (digest content == sum) s!"Frozen source changed while sealing: {name}"
        members := members.push (dir ++ "/" ++ name, content)
    let packaged := stage / "update"
    let entries := members ++ payload.qsort (fun a b => a.1 < b.1)
    checkMemberPaths (entries.toList.map Prod.fst)
    Zip.write packaged entries
    let pin ← fileDigest packaged
    try publishFile packaged.toString destination.toString
    catch err =>
      if !(← destination.pathExists) then throw err
      ensure ((← fileDigest destination) == pin) "A different update already exists at destination"
    return pin

private abbrev Members := Std.TreeMap.Raw String ByteArray

private def asMembers (entries : Array (String × ByteArray)) : IO Members := do
  checkMemberPaths (entries.toList.map Prod.fst)
  let mut files : Members := {}
  for (name, data) in entries do
    files := files.insert name data
  return files

private def member (files : Members) (name : String) : IO ByteArray := do
  let some b := files.get? name | throw (IO.userError s!"Update inventory differs: missing {name}")
  return b

private def verifyMembers (entries : Members) (pins : List (String × String)) (extra : List String) : IO Unit := do
  ensure (((pins.map Prod.fst ++ extra).mergeSort) == (entries.toList.map Prod.fst)) "Update inventory differs"
  for (name, pin) in pins do
    checkSha pin
    ensure (digest (← member entries name) == pin) s!"Update member SHA-256 mismatch: {name}"

private def verifyPackagedSources (entries : Members) (manifest : Json) (native : List (String × String))
    (planRaw : Json) (plan : Plan) (parentPins : List String) (v1 : Bool) : IO Unit := do
  let mut expected := native
  let mut previous := []
  for (dir, pin) in parentPins.map (fun p => ("history/" ++ p, p)) ++ [("source", ← stringField manifest "source")] do
    checkSha pin
    let (read, sourceMeta) ← if v1 then do
        let path := dir ++ ".pdd-release"
        let nested ← member entries path
        let contents ← asMembers (← Zip.decode nested)
        let raw ← member contents "release.json"
        let m ← readJson raw
        -- Format 1 identifies predecessors by the SHA-256 of a nested ZIP.
        -- Timestamped histories require a pin of the manifest itself.
        ensure (m.getObjValD "version" != toJson 3) "Timestamped proof history requires update format 2"
        verifyMembers contents (← inventory m (digest raw)) []
        pure (member contents, m)
      else do
        let read := fun n => member entries (dir ++ "/" ++ n)
        pure (read, ← readJson (← read "release.json"))
    if v1 then expected := (dir ++ ".pdd-release", pin) :: expected
    else
      for (n,h) in ← inventory sourceMeta pin do
        expected := (dir ++ "/" ++ (← checkedPath n), h) :: expected
    if dir == "source" then
      verifyProvenance read sourceMeta previous planRaw plan (← field manifest "compiler")
    else previous := (pin, sourceMeta) :: previous
  if v1 then
    ensure (Json.mkObj (expected.map fun (n,pin) => (n,.str pin)) == (← field manifest "files"))
      "Incomplete historical update inventory"
  verifyMembers entries expected ["update.json", "Binding.lean"]

private def inspect (entries : Members) (config : Json) : IO (Json × Plan × Target) := do
  let manifest ← readJson (← member entries "update.json")
  keys manifest ["format","plan","source","platform","compiler","runner","parents","files"]
  let fmt ← field manifest "format"
  ensure ((fmt == toJson 1 || fmt == toJson 2) && (← field manifest "platform") == (← host)) "Update format or host mismatch"
  let tool ← field manifest "compiler"
  keys tool ["toolchain","triple","lean","lake"]
  discard <| stringField tool "toolchain"
  ensure (!(← stringField tool "triple").isEmpty) "Missing compiler identity"
  for name in ["lean","lake"] do checkSha (← stringField tool name)
  let raw ← field manifest "plan"
  let p ← readPlan raw
  let target ← readTarget config p
  let parents : List String ← IO.ofExcept (fromJson? (← field manifest "parents"))
  ensure (parents == parents.eraseDups.mergeSort) "Invalid parent inventory"
  let files ← stringFields (← field manifest "files")
  let runner ← stringField manifest "runner"
  let native := files.filter (fun (n,_) => n.startsWith "native/")
  ensure ((native.lookup runner).isSome && native.all (fun (n,_) => (n.splitOn "/").length == 2)) "Invalid native runner or companion path"
  ensure (fmt == toJson 1 || native == files) "Unexpected non-native file in update header"
  ensure (Json.mkObj ((native.filter (fun (n,_) => n != runner)).map (fun (n,v) => ((n.drop 7).toString,.str v))) == p.companions)
    "Native companions differ from the reviewed plan"
  ensure ((← member entries "Binding.lean") == (bindingSource p).toUTF8) "Stale certificate binding"
  verifyPackagedSources entries manifest native raw p parents (fmt == toJson 1)
  return (manifest, p, target)

private def recordEvent (path : FilePath) (data : Json) : IO String := do
  let bytes := jsonBytes data
  let pending := path.withFileName ("pending-" ++ (← freshId))
  try
    IO.FS.withFile pending .writeNew fun fp => fp.write bytes *> fp.flush
    syncPath pending.toString false
    publishFile pending.toString path.toString
    syncPath (path.parent.getD ".").toString true
  finally
    if ← pending.pathExists then IO.FS.removeFile pending
  return digest bytes

private def timestamp : IO String := do
  let now : Std.Time.DateTime .UTC ← Std.Time.DateTime.now
  return now.toISO8601String

def operate (path : FilePath) (expected : String) (targetPath : FilePath) (apply : Bool)
    (expectedRunner expectedTarget : Option String := none) (receipt : Option FilePath := none) : IO UInt32 := do
  ensure (apply || receipt.isNone) "An execution receipt requires apply"
  let config ← loadJson targetPath
  let targetPin := digest (jsonBytes config)
  if let some required := expectedTarget then
    checkSha required
    ensure (targetPin == required) "Expected target configuration digest mismatch"
  withArchiveTempDir fun tmp => do
    let stage ← IO.FS.realPath tmp
    let raw ← IO.FS.readBinFile (← ioPath path)
    checkSha expected
    ensure (digest raw == expected) "Update archive SHA-256 mismatch"
    let entries ← asMembers (← Zip.decode raw)
    let (manifest, plan, target) ← inspect entries config
    let runner ← stringField manifest "runner"
    let pins ← field manifest "files"
    let actual ← stringField pins runner
    if let some approved := expectedRunner then
      checkSha approved
      ensure (approved == actual) "Expected native runner digest mismatch"
    for (name, pin) in ← stringFields pins do
      if name.startsWith "native/" then
        let dest := stage / name
        writeBytes dest (← member entries name)
        ensure ((← fileDigest dest) == pin) s!"Materialized native artifact SHA-256 mismatch: {name}"
    IO.println s!"Verified {plan.after} runner {actual}, target {targetPin}"
    unless apply do return 0
    let native := stage / runner
    IO.setAccessRights native { user := { read := true, write := true, execution := true } }
    let mut env := #[]
    for key in ["SYSTEMROOT","WINDIR","TMP","TEMP","TMPDIR","LANG","TZ"] do
      env := env.push (key, ← IO.getEnv key)
    let dir := (native.parent.getD stage).toString
    let systemPath ← if System.Platform.isWindows then do
        pure <| ((FilePath.mk ((← IO.getEnv "SystemRoot").getD "C:/Windows")) / "System32").toString
      else pure "/bin:/usr/bin"
    env := env.push ("PATH", some (dir ++ String.singleton System.SearchPath.separator ++ systemPath))
    unless System.Platform.isWindows do
      env := env.push (if System.Platform.isOSX then "DYLD_LIBRARY_PATH" else "LD_LIBRARY_PATH", some dir)
    for (k,v) in ← stringFields target.env do env := env.push (k, some v)
    let attempt ← freshId
    let mut submitted := ""
    if let some folder := receipt then
      IO.FS.createDir folder
      syncPath (folder.parent.getD ".").toString true
      submitted ← recordEvent (folder / "submitted.json") (Json.mkObj [
        ("format", toJson 1), ("event", .str "submitted"), ("attempt", .str attempt), ("at", .str (← timestamp)),
        ("updateSha256", .str expected), ("runnerSha256", .str actual), ("targetSha256", .str targetPin),
        ("before", toJson plan.before), ("intermediate", toJson plan.intermediate),
        ("after", Json.mkObj [("release", .str plan.after), ("sha256", ← field manifest "source")]),
        ("environment", .str plan.environment)])
    let process ← IO.Process.spawn {
      cmd := native.toString, args := target.args.toArray, cwd := some stage
      inheritEnv := false, env}
    let code ← process.wait
    if let some folder := receipt then
      discard <| recordEvent (folder / "returned.json") (Json.mkObj [
        ("format", toJson 1), ("event", .str "returned"), ("attempt", .str attempt), ("at", .str (← timestamp)),
        ("submittedSha256", .str submitted), ("exitCode", toJson code.toNat)])
    return code

end PddCore.Archive.Update
