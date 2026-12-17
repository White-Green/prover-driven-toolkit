import PddCore.Archive.Release
import tests.StateEdition
import Lean.Util.Path

open Lean System PddCore.Archive

private def rejects (action : IO α) (message : String := "") : IO Unit := do
  let failure ← try
    discard action
    pure none
  catch e => pure (some e.toString)
  let some reason := failure | throw <| IO.userError s!"Expected rejection: {message}"
  ensure (reason.contains message) s!"Expected '{message}' in '{reason}'"

private def makeWorkspace (dir : FilePath) : IO (FilePath × Json) := do
  let src := dir / "source"
  IO.FS.createDir src
  discard <| run "git" #["init", "--quiet", src.toString]
  IO.FS.writeFile (src / "lakefile.lean") "import Lake\n"
  IO.FS.writeFile (src / "Example.lean") "def exampleValue := 1\n"
  return (src, .arr #[.arr #["example", toJson src.toString, "lakefile.lean", "lake-manifest.json", .arr #[]]])

private def capture (ws : Json) (out : FilePath) (revision := "v1")
    (validate : List String → IO Unit := fun _ => pure ()) : IO String :=
  Release.buildSource ws out revision ["Example:exampleValue"] [] "test-compiler" validate

private def integrity (dir : FilePath) : IO Unit := do
  let (src, ws) ← makeWorkspace dir
  let out := dir / "v1"
  let pin ← capture ws out
  ensure (pin == (← fileDigest (out / "release.json"))) "Manifest pin"
  let source := src / "Example.lean"
  let saved := out / "packages/example/Example.lean"
  let contents ← IO.FS.readBinFile source
  ensure (contents == (← IO.FS.readBinFile saved)) "Source copy differs"
  ensure (pin == (← capture ws out)) "Idempotent freeze changed its pin"
  let metadata ← Release.verify out pin "v1"
  ensure (metadata == (← loadJson (out / "release.json"))) "Manifest mismatch"
  rejects (Release.verify out (String.ofList (List.replicate 64 '0'))) "SHA-256"
  IO.FS.writeFile source "def exampleValue := 2\n"
  rejects (capture ws out) "already frozen"
  discard <| Release.verify out pin
  IO.FS.writeFile saved "-- changed"
  rejects (Release.verify out pin) "Invalid release input"
  IO.FS.removeFile saved
  rejects (Release.verify out pin) "frozen inventory"
  IO.FS.writeBinFile saved contents
  let extra := saved.withFileName "Additional.lean"
  IO.FS.writeFile extra "-- extra"
  rejects (Release.verify out pin) "frozen inventory"
  IO.FS.removeFile extra
  discard <| Release.verify out pin

private def nestedReleases (dir : FilePath) : IO Unit := do
  let (src, ws) ← makeWorkspace dir
  let history := src / "history"
  let first ← capture ws (history / "v1")
  ensure (first == (← capture ws (history / "v1"))) "Nested freeze changed"
  IO.FS.writeFile (src / "Example.lean") "def exampleValue := 2\n"
  let second ← capture ws (history / "v2") "v2"
  let metadata ← Release.verify (history / "v2") second "v2"
  ensure ((← field metadata "parents") == Json.mkObj [("packages/example/history/v1", first)]) "Missing predecessor pin"
  ensure (!(← (history / "v2/packages/example/history").pathExists)) "Duplicated historical sources"
  let saved := "packages/example/Example.lean"
  ensure ((← IO.FS.readFile (history / "v1" / saved)) == "def exampleValue := 1\n") "Changed predecessor"
  ensure ((← IO.FS.readFile (history / "v2" / saved)) == "def exampleValue := 2\n") "Missing new sources"
  ensure (second == (← capture ws (history / "v2") "v2")) "Retry changed successor pin"
  rejects (capture ws (history / "v1/sub/release")) "inside"

private def changingInput (dir : FilePath) : IO Unit := do
  let (src, ws) ← makeWorkspace dir
  rejects (capture ws (dir / "v1") "v1" fun _ =>
    IO.FS.writeFile (src / "Example.lean") "def exampleValue := 3\n") "changed during capture"
  ensure (!(← (dir / "v1").pathExists)) "Published an inconsistent snapshot"

private def symlink (dir : FilePath) : IO Unit := do
  let (_, ws) ← makeWorkspace dir
  let out := dir / "v1"
  let pin ← capture ws out
  let packages := out / "packages"
  IO.FS.rename (packages / "example") (dir / "equal-contents")
  if System.Platform.isWindows then
    let create := "try { New-Item -ErrorAction Stop -Type Junction -Path v1/packages/example -Target equal-contents | Out-Null } " ++
      "catch [System.ComponentModel.Win32Exception] { if ($_.Exception.NativeErrorCode -in 5,1314) { exit 77 }; throw } " ++
      "catch [System.UnauthorizedAccessException] { exit 77 }"
    let result ← IO.Process.output {
      cmd := "powershell.exe", cwd := dir,
      args := #["-NoProfile", "-NonInteractive", "-Command", create] }
    if result.exitCode == 77 then
      IO.println "Skipping junction test: this account cannot create a junction"
      return
    ensure (result.exitCode == 0) result.stderr
  else discard <| run "ln" #["-s", "../../equal-contents", "v1/packages/example"] dir
  try rejects (Release.verify out pin)
  finally
    if System.Platform.isWindows then IO.FS.removeDir (packages / "example")
    else IO.FS.removeFile (packages / "example")

private def historicalCase (dir : FilePath) (collision : Bool) : IO Unit := do
  let (_, ws) ← makeWorkspace dir
  let out := dir / "v1"
  let pin ← capture ws out
  let metadata ← Release.verify out pin
  let mut inventory ← fields (← field metadata "files")
  let first := if collision then "Example.lean" else "First.lean"
  let second := if collision then "Example.lean" else "Second.lean"
  for (folder, leaf) in [("Tests", first), ("tests", second)] do
    let relative := s!"packages/example/{folder}/{leaf}"
    let path := out / relative
    IO.FS.createDirAll (path.parent.getD out)
    let bytes := s!"-- {leaf}\n".toUTF8
    IO.FS.writeBinFile path bytes
    inventory := (relative, toJson (digest bytes)) :: inventory
  let updated := metadata.setObjVal! "files" (Json.mkObj inventory)
  IO.FS.writeBinFile (out / "release.json") (jsonBytes updated)
  let updatedPin ← Release.releaseDigest out
  let package := out / "packages/example"
  let bothSpellings := ((← package.readDir).filter fun e => e.fileName.toLower == "tests").size == 2
  if (collision && (System.Platform.isWindows || !bothSpellings)) ||
      (!System.Platform.isWindows && !bothSpellings) then
    rejects (Release.verify out updatedPin)
  else
    discard <| Release.verify out updatedPin
    if !System.Platform.isWindows && !collision then
      IO.FS.rename (package / "tests/Second.lean") (package / "Tests/Second.lean")
      rejects (Release.verify out updatedPin)

private def nativeUnicodeMembers (dir : FilePath) : IO Unit := do
  let (src, ws) ← makeWorkspace dir
  for name in ["Straße.lean", "STRASSE.lean", "É.lean"] do
    IO.FS.writeFile (src / name) "-- archive member\n"
  let out := dir / "v1"
  let pin ← capture ws out
  let metadata ← Release.verify out pin
  if System.Platform.isWindows && (← (out / "packages/example/é.lean").pathExists) then
    let entries ← fields (← field metadata "files")
    let files := Json.mkObj (entries.map fun (k, v) => (k.replace "É.lean" "é.lean", v))
    IO.FS.writeBinFile (out / "release.json") (jsonBytes (metadata.setObjVal! "files" files))
    discard <| Release.verify out (← Release.releaseDigest out)

private def childEnvironment (expectedPath : Bool) : IO Unit := do
  let env ← archiveChildEnv
  ensure (env.contains ("LEAN_PATH", none) && env.contains ("LEAN_SRC_PATH", none)) "Inherited Lean paths"
  if expectedPath then
    ensure (env.contains ("PATH", some "tools;other")) "Windows child PATH did not preserve the first spelling"

private def sha256Vectors : IO Unit := do
  for (message, hash) in [
    ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")] do
    ensure (digest message.toUTF8 == hash) "SHA-256 known-answer mismatch"

private def historyIdentities (dir : FilePath) : IO Unit := do
  let manifest := Json.mkObj [("version", toJson 3), ("kind", "lean-history"),
    ("archivedAt", "2024-02-29T23:59:59Z"), ("files", Json.mkObj [])]
  let bytes := jsonBytes manifest
  let pin := digest bytes
  let id ← Release.manifestRevision manifest pin
  ensure (id == s!"v20240229235959Z-{pin.take 16}") "Unexpected UTC history identity"
  let next := manifest.setObjVal! "archivedAt" "2024-03-01T00:00:00Z"
  ensure (id < (← Release.manifestRevision next (digest (jsonBytes next)))) "UTC histories sorted out of order"
  let other := manifest.setObjVal! "parents" (Json.mkObj [])
  ensure (id != (← Release.manifestRevision other (digest (jsonBytes other)))) "Different snapshots share an ID"
  for timestamp in ["2023-02-29T23:59:59Z", "2024-02-29T23:59:59+00:00", "2024-2-29T23:59:59Z"] do
    rejects (Release.manifestRevision (manifest.setObjVal! "archivedAt" timestamp) pin)
  rejects (Release.manifestRevision (manifest.setObjVal! "release" "manual") pin)
  rejects (Release.manifestRevision manifest (pin.take 16).toString)
  let old := Json.mkObj [("version", toJson 2), ("kind", "lean-history"), ("release", "old")]
  ensure ((← Release.manifestRevision old (digest (jsonBytes old))) == "old") "Lost legacy history identity"
  IO.FS.writeBinFile (dir / "release.json") bytes
  discard <| Release.verify dir pin id
  rejects (Release.verify dir pin "wrong")

private def deepListing (tmp : FilePath) : IO Unit := do
  let tree := tmp / "listing"
  IO.FS.createDir tree
  withTreeCleanup tree do
    let component := String.join (List.replicate 12 "archive-")
    let deep := tree / component / component / component
    IO.FS.createDirAll (← ioPath (deep / "inner"))
    IO.FS.writeFile (← ioPath (deep / "仕様.txt")) "saved"
    let names := (← readEntries deep).map (·.fileName)
    ensure (names.qsort == #["inner", "仕様.txt"]) "Deep directory listing did not match its contents"
    ensure ((← readEntries (deep / "inner")).isEmpty) "An empty deep directory listed unrelated files"

def main (args : List String) : IO Unit := do
  if args == ["--test-child-path"] then return ← childEnvironment true
  if args == ["--editions"] then return ← IO.FS.withTempDir PddCore.Tests.StateEdition.check
  IO.FS.withTempDir PddCore.Tests.StateEdition.check
  sha256Vectors
  IO.FS.withTempDir historyIdentities
  childEnvironment false
  if System.Platform.isWindows then
    let lean := (← Lean.findSysroot) / "bin" / "lean.exe"
    let child ← IO.Process.output {
      cmd := lean.toString, args := #["--run", "tests/ReleaseArchive.lean", "--test-child-path"],
      env := #[("Path", none), ("PATH", some "tools;other;TOOLS")] }
    ensure (child.exitCode == 0) (child.stdout ++ child.stderr)
  IO.FS.withTempDir integrity
  IO.FS.withTempDir nestedReleases
  IO.FS.withTempDir changingInput
  IO.FS.withTempDir symlink
  IO.FS.withTempDir (historicalCase · false)
  IO.FS.withTempDir (historicalCase · true)
  IO.FS.withTempDir nativeUnicodeMembers
  IO.FS.withTempDir deepListing
  let entries := #["exe", "pdd_core/PddSemanticHistory", "entries"]
  discard <| run "lake" (entries ++ #["PddCore.Trust", "PddCore.leanFoundationalAxioms"])
  rejects (run "lake" (entries ++ #["PddCore.SemanticHistory", "PddCore.leanFoundationalAxioms"])) "not a public entry"
  rejects (run "lake" (entries ++ #["PddCore.Trust", "PddCore.unknownArchiveEntry"])) "unattributed declaration"
  IO.println "Release archive tests passed"
