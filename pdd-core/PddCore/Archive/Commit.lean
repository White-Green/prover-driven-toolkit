import PddCore.Archive.UpdatePlan

namespace PddCore.Archive.Commit
open System

/-- Names and bytes both come from the committed tree. Git filters, export
    attributes, the index and the checked-out working files are not inputs. -/
structure Entry where
  path : String
  oid : String
  mode : String
  submodule : Bool

def gitArgs (root : FilePath) : Array String :=
  #["-c", "safe.directory=" ++ root.normalize.toString.replace "\\" "/",
    "-c", "core.longpaths=true", "-C", root.toString]

def git (root : FilePath) (args : Array String) : IO String :=
  Archive.run "git" (gitArgs root ++ args)

/-- Shallow boundaries are reported as roots by rev-list. They must never
    become part of the permanent identity of a release. -/
def requireCompleteHistory (root : FilePath) : IO Unit := do
  let shallow ← git root #["rev-parse", "--is-shallow-repository"]
  ensure (shallow.trimAscii == "false")
    "Release preparation and verification require complete Git history. Fetch the full history (git fetch --unshallow, or fetch-depth: 0 in CI) first."

def resolve (root : FilePath) (ref : String) : IO String := do
  let oid := (← git root #["rev-parse", "--verify", "--end-of-options", ref ++ "^{commit}"]).trimAscii.toString
  ensure ([40, 64].contains oid.length && oid.toList.all Char.isHexDigit) "Git returned an invalid commit ID"
  return oid

def files (root : FilePath) (oid : String) : IO (List Entry) := do
  let raw ← git root #["ls-tree", "-rz", "--full-tree", oid]
  let entries ← ((raw.splitOn "\x00").filter (!·.isEmpty)).mapM fun row => do
    let [header, path] := row.splitOn "\t" | throw <| IO.userError "Unsupported Git tree entry"
    let [mode, kind, blob] := header.splitOn " " | throw <| IO.userError s!"Invalid Git tree entry {path}"
    let submodule := mode == "160000" && kind == "commit"
    ensure (submodule || (["100644", "100755"].contains mode && kind == "blob"))
      s!"Unsupported Git file mode {mode} at {path}"
    ensure (!(path.splitOn "/").any (fun p => [".git", ".lake"].contains p.toLower))
      s!"Reserved workspace path in commit: {path}"
    return { path, oid := blob, mode, submodule : Entry }
  Update.checkMemberPaths (entries.map (·.path))
  return entries

def blob (root : FilePath) (id : String) : IO ByteArray := do
  let proc ← IO.Process.spawn {
    cmd := "git", args := gitArgs root ++ #["cat-file", "blob", id], stdout := .piped }
  let bytes ← proc.stdout.readBinToEnd
  ensure ((← proc.wait) == 0) s!"Missing Git blob {id}"
  return bytes

def put (root : FilePath) (name : String) (bytes : ByteArray) : IO Unit := do
  let path := root / (← Update.checkedPath name)
  IO.FS.createDirAll (← ioPath path.parent.get!)
  IO.FS.writeBinFile (← ioPath path) bytes

private partial def readExactly (h : IO.FS.Handle) (size : Nat) (buf := ByteArray.empty) : IO ByteArray := do
  if buf.size == size then return buf
  let chunk ← h.read (min 65536 (size - buf.size)).toUSize
  ensure (!chunk.isEmpty) "Truncated git cat-file response"
  readExactly h size (buf ++ chunk)

/-- Use one binary Git process per repository. Gitlinks are resolved at the
    exact child commit recorded in the parent, including nested submodules. -/
partial def materialize (root dest : FilePath) (commit : String) (parents : List String := []) : IO Unit := do
  ensure (!parents.contains commit) s!"Cyclic Git dependency {commit}"
  let entries ← files root commit
  let proc ← IO.Process.spawn {
    cmd := "git", args := gitArgs root ++ #["cat-file", "--batch"], stdin := .piped, stdout := .piped }
  try
    for e in entries do
      if e.submodule then
        let nested ← IO.FS.realPath (root / e.path)
        let _ ← resolve nested e.oid
        materialize nested (dest / e.path) e.oid (commit :: parents)
      else
        proc.stdin.putStrLn e.oid
        proc.stdin.flush
        let [oid, "blob", size] := (← proc.stdout.getLine).trimAscii.toString.splitOn " "
          | throw <| IO.userError s!"Cannot read committed blob {e.path}"
        let some size := size.toNat? | throw <| IO.userError s!"Invalid blob size for {e.path}"
        ensure (oid == e.oid) s!"Unexpected Git blob at {e.path}"
        let bytes ← readExactly proc.stdout size
        ensure ((← readExactly proc.stdout 1) == "\n".toUTF8) "Invalid Git batch delimiter"
        put dest e.path bytes
        if e.mode == "100755" && !Platform.isWindows then
          IO.Prim.setAccessRights (dest / e.path) 0o755
  finally
    let (_, child) ← proc.takeStdin
    discard child.wait

end PddCore.Archive.Commit
