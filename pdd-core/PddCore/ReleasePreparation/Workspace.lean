import PddCore.ReleasePreparation.Plan

namespace PddCore.ReleasePreparation
open Lean System Archive

/-- Lake and native compilers on Windows have stricter path limits than our
    own filesystem code. Prefer a short, isolated directory on the project volume. -/
def withWorkspace (repo : FilePath) (action : FilePath → IO α) : IO α := do
  let dir := (← IO.getEnv "PDD_RELEASE_TMP").map FilePath.mk |>.getD (repo / ".lake")
  IO.FS.createDirAll (← ioPath dir)
  let root ← archiveRealPath dir
  let nonce ← IO.getRandomBytes 16
  let stage := root / ("p-" ++ ((digest nonce).take 14).toString)
  IO.FS.createDir (← ioPath stage)
  withTreeCleanup stage (action stage) (allowEmptyDirs := true)

private def dependencyName (path : String) : IO String := do
  let ["..", name] := path.splitOn "/"
    | throw <| IO.userError s!"Expected an adjacent repository such as ../pdd, got {path}"
  discard <| Update.checkedPath name
  ensure (!name.startsWith ".") s!"Invalid adjacent repository {path}"
  return name

private def canonicalText (bytes : ByteArray) : ByteArray := Id.run do
  let mut result := ByteArray.emptyWithCapacity bytes.size
  for i in [:bytes.size] do
    if bytes[i]! == 13 && bytes[i + 1]? == some 10 then continue
    result := result.push bytes[i]!
  return result

/-- Snapshot a reviewed local dependency before it is published as a commit.
    Git-classified text uses repository line endings on every platform. Binary
    and -text files, including pinned release inputs, retain every byte. -/
def contentPin (root : FilePath) (dest : Option FilePath := none) : IO String := do
  -- A working tree may move a tracked file without staging the rename.
  -- The snapshot must contain the new file and omit the deleted path.
  let removed := (← Commit.git root #["ls-files", "-z", "--deleted"]).splitOn "\x00"
  let listing ← Commit.git root #["ls-files", "-z", "--eol", "--cached", "--others", "--exclude-standard"]
  let entries ← ((listing.splitOn "\x00").filter (!·.isEmpty)).mapM fun row => do
    let [info, name] := row.splitOn "\t" | throw <| IO.userError "Invalid dependency file inventory"
    let header := (info.splitOn " ").filter (!·.isEmpty)
    let text := !(header.contains "attr/-text") && (header.contains "w/crlf" || header.contains "w/mixed")
    return (name, text)
  let entries := entries.filter fun entry => !removed.contains entry.1
  Update.checkMemberPaths (entries.map Prod.fst)
  let mut hashes := []
  for (name, normalize) in entries do
    let path ← StateHistory.checkedPath root name
    ensure ((← path.symlinkMetadata).type == .file) s!"Expected regular dependency file: {name}"
    let raw ← IO.FS.readBinFile (← ioPath path)
    let bytes := if normalize then canonicalText raw else raw
    hashes := (name, toJson (digest bytes)) :: hashes
    if let some dir := dest then Commit.put dir name bytes
  return digest (jsonBytes (Json.mkObj hashes))

private def stageGitPackage (repo app : FilePath) (packagesDir : String) (item : Json) : IO Unit := do
  let raw ← asString (← field item "name")
  let name := ((raw.dropPrefix "«").dropSuffix "»").toString
  discard <| Update.checkedPath name
  ensure (!name.contains '/') s!"Invalid Lake package name {name}"
  let donor ← archiveRealPath (repo / packagesDir / name)
  let dest := app / packagesDir / name
  let oid ← asString (← field item "rev")
  ensure ((← Commit.resolve donor oid) == oid) s!"Missing pinned Lake dependency {name}@{oid}"
  IO.FS.createDirAll (← ioPath dest.parent.get!)
  -- Clone only the local Git object database. Uncommitted dependency sources
  -- are never copied. Lake uses the pinned origin to recognise this checkout.
  discard <| Commit.git donor #["clone", "--local", "--no-hardlinks", "--no-checkout",
    "--", donor.toString, dest.toString]
  discard <| Commit.git dest #["-c", "core.autocrlf=false", "checkout", "--detach", oid]
  discard <| Commit.git dest #["remote", "set-url", "origin", ← asString (← field item "url")]

def stageDependencies (repo stage : FilePath) (cfg : Config) : IO Unit := do
  let app := stage / "app"
  let mut siblings := []
  for dep in cfg.dependencies do
    let name ← dependencyName dep.path
    ensure (name != "app" && !siblings.contains name) s!"Duplicate release dependency {dep.path}"
    siblings := name :: siblings
    let donor ← IO.FS.realPath (repo / dep.path)
    let dest := stage / name
    match dep.commit, dep.sha256 with
    | some pin, none =>
        ensure ((← Commit.resolve donor pin) == pin) s!"Expected a full commit ID for {dep.path}"
        Commit.materialize donor dest pin
    | none, some pin =>
        checkSha pin
        ensure ((← contentPin donor (some dest)) == pin) s!"Content pin mismatch for {dep.path}"
    | _, _ => throw <| IO.userError s!"Expected one commit or content pin for {dep.path}"
  -- Fail before invoking Lake if a manifest would reach outside this snapshot.
  if ← (app / "lake-manifest.json").pathExists then
    let manifest ← loadJson (app / "lake-manifest.json")
    let packagesDir ← Update.checkedPath (← asString (← field manifest "packagesDir"))
    for item in ← asArray (← field manifest "packages") do
      let kind ← asString (← field item "type")
      if kind == "git" then
        stageGitPackage repo app packagesDir item
        continue
      ensure (kind == "path") s!"Release workspace needs a pinned local source for Lake dependency {item.compress}"
      let path ← asString (← field item "dir")
      let parts := path.splitOn "/"
      match parts with
      | ".." :: name :: tail =>
          ensure (siblings.contains name) s!"Unpinned adjacent dependency {path}"
          if !tail.isEmpty then discard <| Update.checkedPath (String.intercalate "/" tail)
      | _ => discard <| Update.checkedPath path

/-- Local feedback includes unsaved-to-Git implementation changes. Only the
    local gate uses these bytes; authoritative release checks use Commit.blob. -/
def stageWorkingApplication (repo dest : FilePath) : IO Unit := do
  let paths ← Commit.git repo #["ls-files", "--cached", "--others", "--exclude-standard", "-z"]
  for name in (paths.splitOn "\x00").filter (!·.isEmpty) do
    if (name.splitOn "/").contains ".lake" then continue
    let path ← StateHistory.checkedPath repo name
    if ← path.pathExists then
      match (← path.symlinkMetadata).type with
      | .file => Commit.put dest name (← IO.FS.readBinFile (← ioPath path))
      | .dir =>
        let row ← Commit.git repo #["ls-files", "--stage", "--", name]
        let ["160000", pin, _] := ((row.splitOn "\t").head!).splitOn " "
          | throw <| IO.userError s!"Unregistered directory in local application inputs: {name}"
        Commit.materialize path (dest / name) pin
      | _ => throw <| IO.userError s!"Unsupported local application input: {name}"

def inDirectory (dir : FilePath) (action : IO α) : IO α := do
  let previous ← IO.currentDir
  IO.Process.setCurrentDir dir
  try action finally IO.Process.setCurrentDir previous

def approvedEntries (cfg : Config) (entries : List Commit.Entry) : IO (List Commit.Entry) := do
  let list := entries.filter fun e => selected cfg e.path
  for p in cfg.specInputs do
    ensure (list.any (fun e => e.path == p || e.path.startsWith (p ++ "/")))
      s!"Missing registered specification input: {p}"
  ensure (!list.any (·.submodule)) "A specification directory contains an unresolved Git submodule"
  return list

/-- A dependency upgrade is approved in the specification commit. Import
    just the build inputs. The old release's archive policy, executable
    bindings, editing scope and deployment roles remain protected. -/
def approvedBuildInputs (repo : FilePath) (base approved : List Commit.Entry) :
    IO (List Commit.Entry) := do
  let mut changes := []
  for name in [configPath, "lean-toolchain", "lake-manifest.json"] do
    let old := base.find? (·.path == name)
    let some target := approved.find? (·.path == name)
      | do
        ensure old.isNone s!"Approved specification removes required build input {name}"
        continue
    ensure (target.mode == "100644") s!"Expected a regular build input {name}"
    if old.any (·.oid == target.oid) then continue
    if name == configPath then
      let some previous := old | throw <| IO.userError "Missing base release configuration"
      let before ← readJson (← Commit.blob repo previous.oid)
      let after ← readJson (← Commit.blob repo target.oid)
      let deps ← field after "dependencies"
      ensure (before.setObjVal! "dependencies" deps == after)
        "Only dependencies may change in release.config.json during a specification upgrade"
      if (← field before "dependencies") == deps then continue
      let _: List Dependency ← IO.ofExcept <| fromJson? deps
    changes := target :: changes
  return changes.reverse

def copyApproved (repo app : FilePath) (before after : List Commit.Entry) : IO Unit := do
  let targets := Std.HashSet.ofList (after.map (·.path))
  for e in before do
    unless targets.contains e.path do IO.FS.removeFile (← ioPath (app / e.path))
  for e in after do Commit.put app e.path (← Commit.blob repo e.oid)

/-- Publish the approved spec, checked archive and relation as one normal
    fast-forward commit. No preparation files enter the caller's index. -/
def prepareTree (repo temp : FilePath) (base : String) (adds : List (String × FilePath))
    (removes : List String) (specFiles : List Commit.Entry) : IO String := do
  let env := (← archiveChildEnv).push ("GIT_INDEX_FILE", some (temp / "index").toString)
  let invoke : Array String → Option String → IO String := fun args input => do
    let out ← IO.Process.output {cmd := "git", args := Commit.gitArgs repo ++ args, env} input
    ensure (out.exitCode == 0) s!"git {args} failed: {out.stderr}"
    return out.stdout.trimAscii.toString
  discard <| invoke #["read-tree", base] none
  let mut lines := ""
  for path in removes do lines := lines ++ "0 " ++ String.ofList (List.replicate base.length '0') ++ "\t" ++ path ++ "\x00"
  for e in specFiles do lines := lines ++ e.mode ++ " " ++ e.oid ++ "\t" ++ e.path ++ "\x00"
  for (path, file) in adds do
    let oid ← invoke #["hash-object", "-w", "--no-filters", "--", file.toString] none
    lines := lines ++ "100644 " ++ oid ++ "\t" ++ path ++ "\x00"
  discard <| invoke #["update-index", "-z", "--index-info"] (some lines)
  invoke #["write-tree"] none

def prepareCommit (repo temp : FilePath) (base : String) (adds : List (String × FilePath))
    (removes : List String) (specFiles : List Commit.Entry) : IO String := do
  let tree ← prepareTree repo temp base adds removes specFiles
  return (← Commit.git repo #["commit-tree", tree, "-p", base, "-m",
    "Prepare reviewed specification and archive previous implementation"]).trimAscii.toString

end PddCore.ReleasePreparation
