import PddCore.Archive.Common
import PddCore.Archive.Cleanup
import PddCore.Archive.Path
import Std.Data.TreeMap
import Std.Data.HashMap
import Std.Time

namespace PddCore.Archive.Release
open Lean System

private def spelling (path : FilePath) : String :=
  let raw := path.normalize.toString.replace "\\" "/"
  if !Platform.isWindows then raw
  else if raw.startsWith "//?/UNC/" then "//" ++ (raw.drop 8).toString
  else (raw.dropPrefix "//?/").toString

private def pathKey (s : String) : String :=
  if System.Platform.isWindows then s.toLower else s

private def within (path base : FilePath) : Bool :=
  let key := pathKey (spelling path)
  let parent := pathKey (spelling base)
  key == parent || key.startsWith (if parent.endsWith "/" then parent else parent ++ "/")

private partial def resolveFuture (path : FilePath) : IO FilePath := do
  let fsPath ← ioPath path
  if ← fsPath.pathExists then return ← IO.FS.realPath fsPath
  let some parent := path.parent | return (← IO.currentDir) / path
  let some name := path.fileName | throw <| IO.userError s!"Expected a file name: {path}"
  let dir ← resolveFuture parent
  return dir / name

private def outputPath (path : FilePath) : IO FilePath := do
  let some name := path.fileName | throw <| IO.userError s!"Missing release directory name: {path}"
  ensure (name != "." && name != "..") s!"Invalid release directory name: {path}"
  return (← resolveFuture (path.parent.getD ".")) / name

def releaseDigest (path : FilePath) : IO String := fileDigest (path / "release.json")

def isHistory (metadata : Json) : Bool :=
  let version := (metadata.getObjVal? "version").toOption
  (metadata.getObjVal? "kind").toOption == some (.str "lean-history") &&
    (version == some (toJson 2) || version == some (toJson 3))

/-- The digest is of the original manifest bytes. A dated history does not
store its own name, because that name includes part of the digest. -/
def manifestRevision (metadata : Json) (pin : String) : IO String := do
  let version ← field metadata "version"
  if version == toJson 1 || (isHistory metadata && version == toJson 2) then
    return ← asString (← field metadata "release")
  ensure (isHistory metadata && version == toJson 3) "Unsupported release manifest"
  ensure ((metadata.getObjVal? "release").isOk == false) "A dated history cannot override its release name"
  checkSha pin
  let stamp ← asString (← field metadata "archivedAt")
  let format := Std.Time.Formats.leanDateTime24HourNoNanos
  let invalid := s!"Invalid archivedAt: expected YYYY-MM-DDTHH:mm:ssZ, got {stamp}"
  let .ok date := format.parse (stamp.dropEnd 1).toString | throw (IO.userError invalid)
  let digits := String.ofList (stamp.toList.filter Char.isDigit)
  ensure (stamp.length == 20 && digits.length == 14 && format.format date ++ "Z" == stamp) invalid
  return s!"v{digits}Z-{pin.take 16}"

def isReleaseDirectory (path : FilePath) : IO Bool := do
  let manifest := path / "release.json"
  unless ← (← ioPath manifest).pathExists do return false
  if ← (← ioPath (path / "packages")).isDir then return true
  try
    let header ← loadJson manifest
    return (header.getObjVal? "kind").toOption == some (.str "lean-history")
  catch _ => return false

private def validateOutput (path : FilePath) : IO Unit := do
  let mut parent := path.parent
  while let some dir := parent do
    ensure (!(← isReleaseDirectory dir)) s!"Cannot save a new release inside {dir}"
    parent := dir.parent

private def ordinaryType (path : FilePath) : IO IO.FS.FileType := do
  let fsPath ← ioPath path
  let kind := (← fsPath.symlinkMetadata).type
  ensure (kind == .dir || kind == .file) s!"Expected an ordinary release path: {path}"
  if Platform.isWindows then
    if let some name := path.fileName then
      let parent ← archiveRealPath (path.parent.getD ".")
      let resolved ← archiveRealPath path
      ensure (pathKey (spelling (parent / name)) == pathKey (spelling resolved))
        s!"Expected an ordinary release path: {path}"
  return kind

private partial def releaseMembers (dir : FilePath) (relative : String := "") :
    IO (Array String) := do
  let mut files := #[]
  for entry in ← readEntries dir do
    let name := if relative.isEmpty then entry.fileName else relative ++ "/" ++ entry.fileName
    if (← ordinaryType entry.path) == .dir then
      files := files ++ (← releaseMembers entry.path name)
    else
      files := files.push name
  return files

private def sameMembers (root : FilePath) (declared listed : Array String) : IO Bool := do
  if (declared.map pathKey).qsort == (listed.map pathKey).qsort then return true
  unless Platform.isWindows && declared.size == listed.size do return false
  -- Win32 may return a different Unicode case spelling from the frozen
  -- inventory. Ask the filesystem for the actual name of each existing file.
  let resolve := fun (name : String) => do
    return spelling (← IO.FS.realPath (← ioPath (root / name)))
  return (← declared.mapM resolve).qsort == (← listed.mapM resolve).qsort

def verify (path : FilePath) (expected : String) (revision : Option String := none) : IO Json := do
  ensure ((← ordinaryType path) == .dir) s!"Expected a source release directory: {path}"
  let manifest := path / "release.json"
  ensure ((← ordinaryType manifest) == .file) s!"Expected a regular release manifest: {manifest}"
  let bytes ← IO.FS.readBinFile (← ioPath manifest)
  ensure (digest bytes == expected) s!"SHA-256 mismatch for {path}"
  let metadata ← readJson bytes
  let id ← manifestRevision metadata expected
  ensure (revision.all (· == id)) s!"Unexpected release {id} at {path}"
  let entries ← fields (← field metadata "files")
  let mut names : Std.HashSet String := {"release.json"}
  for (name, _) in entries do
    let key := pathKey (← portablePath name)
    ensure (!names.contains key) s!"Duplicate release file: {name}"
    names := names.insert key
  for name in names do
    let mut dir := ""
    for part in (name.splitOn "/").dropLast do
      dir := if dir.isEmpty then part else dir ++ "/" ++ part
      ensure (!names.contains dir) s!"Release file is also a directory: {dir}"
  let declared := #["release.json"] ++ (entries.map Prod.fst).toArray
  ensure (← sameMembers path declared (← releaseMembers path)) s!"Release files differ from the frozen inventory: {path}"
  for (name, hash) in entries do
    ensure ((← fileDigest (path / name)) == (← asString hash)) s!"Invalid release input {name}"
  return metadata

def readSource (root : FilePath) (name : String) (checksums : Json) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile (← ioPath (root / (← portablePath name)))
  ensure (digest bytes == (← asString (← field checksums name))) s!"Invalid release input {name}"
  return bytes

private def withStaging {α : Type} (dir : FilePath) (action : FilePath → IO α) : IO α := do
  for _ in [:16] do
    let nonce ← IO.getRandomBytes 16
    let stage := dir / (".pdd-freeze-" ++ ((digest nonce).take 24).toString)
    try IO.FS.createDir (← ioPath stage) catch
      | .alreadyExists .. => continue
      | e => throw e
    return ← withTreeCleanup stage (action stage)
  throw <| IO.userError s!"Could not create an exclusive staging directory in {dir}"

private def entryExists (path : FilePath) : IO Bool := do
  try
    discard path.symlinkMetadata
    return true
  catch
    | .noFileOrDirectory .. => return false
    | e => throw e

def publish (output : FilePath) (revision : String) (data : List (String × ByteArray)) : IO String := do
  let output ← outputPath output
  validateOutput output
  let some (_, manifest) := data.find? (fun item => item.1 == "release.json")
    | throw <| IO.userError "Missing release.json"
  let pin := digest manifest
  let parent := output.parent.getD "."
  IO.FS.createDirAll (← ioPath parent)
  withStaging parent fun staging => do
    let snapshot := staging / "snapshot"
    for (name, bytes) in data do
      let dest := snapshot / (← portablePath name)
      IO.FS.createDirAll (← ioPath (dest.parent.getD snapshot))
      IO.FS.writeBinFile (← ioPath dest) bytes
    let dest ← ioPath output
    unless ← entryExists dest do
      try
        IO.FS.rename (← ioPath snapshot) dest
        return pin
      catch e => unless ← entryExists dest do throw e
    try
      discard <| verify output pin revision
    catch error =>
      throw <| IO.userError s!"A different or damaged release is already frozen at {output}: {error}"
    return pin

private partial def repositoryOf (directory : FilePath) : IO FilePath := do
  if ← (← ioPath (directory / ".git")).pathExists then return directory
  let some parent := directory.parent | throw <| IO.userError s!"No Git inventory for {directory}"
  repositoryOf parent

private def git (directory : FilePath) (args : Array String) : IO String := do
  let root ← repositoryOf directory
  run "git" (#["-c", s!"safe.directory={spelling root}", "-c", "core.longpaths=true",
    "-C", directory.toString] ++ args)

private def sourceFiles (root : FilePath) : IO (List String) := do
  let names ← git root #["ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "."]
  return (names.splitOn "\u0000").filter (!·.isEmpty)

private def gitlink (path : FilePath) : IO String := do
  let output ← git (path.parent.getD ".") #["ls-files", "--stage", "--", path.fileName.getD ""]
  match output.splitOn " " with
  | "160000" :: id :: _ => return id
  | _ => throw <| IO.userError s!"Unexpected directory in Git inventory: {path}"

private structure Package where
  name : String
  root : FilePath
  config : String
  manifest : String
  deps : List String

private def Package.fromJson (j : Json) : IO Package := do
  let #[name, root, config, manifest, deps] ← asArray j | throw <| IO.userError "Invalid Lake package"
  let name ← portablePath (← asString name)
  ensure (!(name.contains '/')) s!"Invalid package name: {name}"
  return { name, root := ← IO.FS.realPath (← ioPath (← asString root)),
           config := ← portablePath (← asString config), manifest := ← portablePath (← asString manifest),
           deps := ← (← asArray deps).toList.mapM asString }

private structure Snapshot (α : Type) where
  files : Std.TreeMap String α := {}
  links : Std.TreeMap String String := {}
  parents : Std.TreeMap String String := {}

/-- Remember the outermost previously published release for each source directory. -/
private partial def previousRelease (cache : IO.Ref (Std.HashMap String (Option FilePath)))
    (root directory : FilePath) : IO (Option FilePath) := do
  if directory == root then return none
  if let some found := (← cache.get)[directory.toString]? then return found
  let some parent := directory.parent | throw <| IO.userError s!"Outside package {root}: {directory}"
  let inherited ← previousRelease cache root parent
  let found ← match inherited with
    | some dir => pure (some dir)
    | none => do return if ← isReleaseDirectory directory then some directory else none
  cache.modify (·.insert directory.toString found)
  return found

private def collect {α : Type} (packages : List Package) (output : FilePath) (read : FilePath → IO α) :
    IO (Snapshot α) := do
  let mut snapshot := {}
  for pkg in packages do
    let cache ← IO.mkRef ({} : Std.HashMap String (Option FilePath))
    let mut todo ← sourceFiles pkg.root
    while let relative :: rest := todo do
      todo := rest
      let relative ← portablePath relative
      let path := pkg.root / relative
      if within path output || (relative.splitOn "/").dropLast.any (·.startsWith ".pdd-freeze-") ||
         packages.any (fun other => other.name != pkg.name && within other.root pkg.root && within path other.root) then continue
      let kind ← try some <$> ordinaryType path catch
        | .noFileOrDirectory .. => pure none
        | e => throw e
      let dir := if kind == some .dir then path else path.parent.getD pkg.root
      if let some previous ← previousRelease cache pkg.root dir then
        let name := "packages/" ++ pkg.name ++ "/" ++ ((spelling previous).drop ((spelling pkg.root).length + 1)).toString
        unless snapshot.parents.contains name do
          let pin ← releaseDigest previous
          discard <| verify previous pin
          snapshot := { snapshot with parents := snapshot.parents.insert name pin }
        continue
      if kind.isNone then continue
      let resolved ← IO.FS.realPath (← ioPath path)
      ensure (pathKey (spelling resolved) == pathKey (spelling path)) s!"Expected an ordinary source file: {path}"
      let name := "packages/" ++ pkg.name ++ "/" ++ relative
      if kind == some .dir then
        snapshot := { snapshot with links := snapshot.links.insert name (← gitlink path) }
        if ← (← ioPath (path / ".git")).pathExists then
          todo := (← sourceFiles path).map (fun member => relative ++ "/" ++ member) ++ todo
      else
        snapshot := { snapshot with files := snapshot.files.insert name (← read path) }
    ensure (snapshot.files.contains ("packages/" ++ pkg.name ++ "/" ++ pkg.config)) s!"Missing Lake configuration for {pkg.name}"
  return snapshot

def validateEntries (entries : List String) : IO Unit := do
  let mut owners : Std.TreeMap String (Array String) := {}
  for entry in entries do
    let [owner, declaration] := entry.splitOn ":" | throw <| IO.userError s!"Expected MODULE:DECLARATION: {entry}"
    discard <| leanName owner
    discard <| leanName declaration
    owners := owners.insert owner ((owners.get? owner).getD #[] |>.push declaration)
  let lake := (← IO.getEnv "LAKE").getD "lake"
  discard <| run lake (#["build"] ++ owners.keysArray)
  for (owner, decls) in owners do
    discard <| run lake (#["exe", "pdd_core/PddSemanticHistory", "entries", owner] ++ decls)

def buildSource (workspace : Json) (output : FilePath) (revision : String) (entries : List String)
    (binaries : List (String × FilePath)) (toolchain : String)
    (validate : List String → IO Unit := validateEntries) : IO String := do
  let packages ← (← asArray workspace).toList.mapM Package.fromJson
  let root :: deps := packages | throw <| IO.userError "Empty Lake workspace"
  let names := packages.map (·.name)
  ensure (names.eraseDups == names) "Duplicate Lake package name"
  let output ← outputPath output
  validateOutput output
  for pkg in packages do
    ensure (!within pkg.root output) "Release output must not contain a source package"
    ensure (pkg.deps.all names.contains) "Incomplete resolved Lake workspace"
  ensure (!entries.isEmpty && entries.eraseDups == entries) "Supply distinct entry declarations"
  let overrides := Json.mkObj [("version", "1.2.0"), ("packages", toJson (deps.map fun pkg =>
    Json.mkObj [("name", pkg.name), ("type", "path"), ("dir", toJson ("../" ++ pkg.name)), ("scope", ""),
      ("configFile", pkg.config), ("manifestFile", pkg.manifest), ("inherited", false)]))]
  let captured ← collect packages output fun path => do IO.FS.readBinFile (← ioPath path)
  let mut hashes : Std.TreeMap String String := {}
  for (name, path) in binaries do
    discard <| portablePath name
    ensure (!hashes.contains name) s!"Duplicate executable {name}"
    hashes := hashes.insert name (← fileDigest path)
  validate entries
  let observed ← collect packages output fileDigest
  let mut data := captured.files
  let mut inputs := Std.TreeMap.empty
  for (name, bytes) in data do inputs := inputs.insert name (digest bytes)
  ensure (inputs == observed.files && captured.links == observed.links && captured.parents == observed.parents)
    "Release inputs changed during capture"
  for (name, path) in binaries do
    ensure (hashes.get? name == some (← fileDigest path)) "Release executable changed during capture"
  let key := "packages/" ++ root.name ++ "/.lake/package-overrides.json"
  let bytes := jsonBytes overrides
  data := data.insert key bytes
  inputs := inputs.insert key (digest bytes)
  let obj := fun (map : Std.TreeMap String String) => Json.mkObj (map.toList.map fun (k, v) => (k, toJson v))
  let packageJson := packages.map fun pkg => (pkg.name, Json.mkObj [("config", pkg.config), ("manifest", pkg.manifest), ("deps", toJson pkg.deps)])
  let metadata := Json.mkObj [("version", toJson 1), ("release", revision), ("root", root.name),
    ("entries", toJson entries.mergeSort), ("packages", Json.mkObj packageJson), ("binaries", obj hashes),
    ("gitlinks", obj captured.links), ("parents", obj captured.parents), ("toolchain", toolchain), ("files", obj inputs)]
  publish output revision (("release.json", jsonBytes metadata) :: data.toList)

end PddCore.Archive.Release
