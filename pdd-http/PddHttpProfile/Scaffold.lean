import Init

open System

namespace PddHttpProfile.Scaffold

private def usage := "usage: lake run init <destination>\nCreate an HTTP application in a new or empty directory."

/-- Both arguments have been resolved against the filesystem. Keep the Lake
    dependency portable when the app and the toolkit move together. -/
private def dependency (app pkg : FilePath) : String :=
  let parts := app.components
  let target := pkg.components
  let common := ((parts.zip target).takeWhile fun (a, b) => a == b).length
  if Platform.isWindows && (common == 0 || (parts.head? == some "" && common < 4)) then
    pkg.toString
  else
    String.intercalate "/" (List.replicate (parts.length - common) ".." ++ target.drop common)

/-- Read the complete template before creating any output files. -/
private partial def sources (dir : FilePath) : IO (List (FilePath × ByteArray)) := do
  let mut files := []
  for entry in ← dir.readDir do
    let name := entry.fileName
    if [".git", ".lake", "lake-manifest.json"].contains name ||
        name.endsWith ".olean" || name.contains ".olean." || name.endsWith ".ilean" then continue
    match (← entry.path.symlinkMetadata).type with
    | .dir =>
      for (path, data) in ← sources entry.path do
        files := (FilePath.mk name / path, data) :: files
    | .file => files := (FilePath.mk name, ← IO.FS.readBinFile entry.path) :: files
    | _ => throw <| IO.userError s!"unexpected template entry {entry.path}"
  return files

private def create (pkg dest : FilePath) : IO Unit := do
  let dest := FilePath.mk (dest.normalize.toString.dropEndWhile (· == FilePath.pathSeparator)).copy
  let some name := dest.fileName | throw <| IO.userError "expected a destination directory name"
  let parent := dest.parent.getD "."
  try
    unless (← dest.symlinkMetadata).type == .dir do
      throw <| IO.userError s!"destination is a file or link: {dest}"
    unless (← dest.readDir).isEmpty do
      throw <| IO.userError s!"destination must be a new or empty directory: {dest}"
  catch
    | .noFileOrDirectory .. => pure ()
    | e => throw e
  let template := pkg / "templates" / "http"
  let files ← sources template
  let toolchain ← IO.FS.readBinFile (pkg / "lean-toolchain")
  let some lakefile := (files.lookup (FilePath.mk "lakefile.lean")).bind String.fromUTF8?
    | throw <| IO.userError "missing or invalid template lakefile.lean"
  let original := "require pdd_http from \"../pdd/pdd-http\""
  unless lakefile.contains original do
    throw <| IO.userError "missing pdd_http dependency in template lakefile.lean"
  IO.FS.createDirAll parent
  let path := dependency ((← IO.FS.realPath parent) / name) pkg
  let lakefile := lakefile.replace original s!"require pdd_http from {path.quote}"
  let files := files.filter fun (p, _) => p != "lakefile.lean" && p != "lean-toolchain"
  IO.FS.createDirAll dest
  let output := (FilePath.mk "lakefile.lean", lakefile.toUTF8) :: (FilePath.mk "lean-toolchain", toolchain) :: files
  for (relative, data) in output do
    let path := dest / relative
    IO.FS.createDirAll (path.parent.getD dest)
    IO.FS.withFile path .writeNew fun handle => handle.write data
  IO.println s!"Created HTTP application in {dest}"
  IO.println "In the new directory, run lake update, lake run pdd.generate, then lake run pdd.check."

def run (pkg : FilePath) : List String → IO UInt32
  | ["--help"] | ["-h"] => IO.println usage *> pure 0
  | [dest] => do
    if dest.isEmpty || dest.startsWith "-" then IO.eprintln usage; return 2
    try
      create (← IO.FS.realPath pkg) dest
      return 0
    catch e =>
      IO.eprintln s!"pdd-http init: {e}"
      return 1
  | _ => IO.eprintln usage *> pure 2

end PddHttpProfile.Scaffold

def main : List String → IO UInt32
  | pkg :: args => PddHttpProfile.Scaffold.run pkg args
  | [] => PddHttpProfile.Scaffold.run "." []
