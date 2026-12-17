import PddCore.Archive.Path

namespace PddCore.Archive
open System

/-- Directory handles and file operations each need a valid native spelling.
Do not follow a link when discarding a staged workspace. -/
private def transient : IO.Error → Bool
  | .resourceBusy .. | .permissionDenied .. | .unsatisfiedConstraints .. | .noFileOrDirectory .. => true
  | _ => false

private partial def removeTree (path : FilePath) (held : IO.Ref (List FilePath)) : IO Unit := do
  let fsPath ← ioPath path
  let metadata ← try some <$> fsPath.symlinkMetadata catch
    | .noFileOrDirectory .. => pure none
    | error => throw error
  let some metadata := metadata | return
  let kind := metadata.type
  if kind == .dir then
    if Platform.isWindows then
      -- Lean's Windows symlinkMetadata follows directory junctions.
      -- Names from readEntries use the actual directory-entry spelling.
      let some name := path.fileName | throw (IO.userError s!"Cannot clean a filesystem root: {path}")
      let parent ← archiveRealPath (path.parent.getD ".")
      if (parent / name).normalize != (← archiveRealPath path).normalize then
        IO.FS.removeDir fsPath
        return
    for entry in ← readEntries path do
      let name := entry.fileName
      unless name != "." && name != ".." && (FilePath.mk name).fileName == some name do
        throw (IO.userError s!"Invalid file name while cleaning {path}")
      removeTree (path / name) held
    try IO.FS.removeDir fsPath
    catch error =>
      unless Platform.isWindows && transient error do throw error
      -- A compiler or file watcher may hold an empty directory. Never leave
      -- sources, binaries, links, or files introduced during cleanup behind.
      let known ← held.get
      unless (← readEntries path).all (fun e => known.contains (path / e.fileName)) do throw error
      held.modify (path :: ·)
  else
    try IO.FS.removeFile fsPath
    catch error =>
      if !Platform.isWindows || kind != .file then throw error
      -- Git stores object files read-only on Windows, including in scratch clones.
      IO.Prim.setAccessRights fsPath 0o600
      IO.FS.removeFile fsPath

private def removeScratch (root : FilePath) (allowEmptyDirs : Bool) : IO Unit := do
  let held ← IO.mkRef []
  let attempt := do
    held.set []
    removeTree root held
    return (← held.get).isEmpty
  if Platform.isWindows then
    for delay in ([50, 150, 400, 1000] : List UInt32) do
      try
        if ← attempt then return
      catch error => unless transient error do throw error
      IO.sleep delay
  if ← attempt then return
  let msg := s!"Windows still holds empty staging directories under {root}"
  if allowEmptyDirs then IO.eprintln msg else throw (IO.userError msg)

/-- A cleanup failure should not hide the operation that originally failed. -/
def withTreeCleanup (root : FilePath) (action : IO α) (allowEmptyDirs := false) : IO α := do
  let result ← action.toBaseIO
  let removed ← (removeScratch root allowEmptyDirs).toBaseIO
  match result, removed with
  | .ok value, .ok () => return value
  | .error error, .error cleanup => throw (IO.userError s!"{error}\nCould not remove {root}: {cleanup}")
  | .error error, _ | _, .error error => throw error

/-- Use the same path and link rules for compiler workspaces and update staging. -/
def withArchiveTempDir (action : FilePath → IO α) : IO α := do
  let root ← IO.FS.createTempDir
  withTreeCleanup root (action root)

end PddCore.Archive
