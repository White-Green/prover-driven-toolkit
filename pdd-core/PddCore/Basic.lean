import Std

namespace PddCore

abbrev GeneratedFile := Prod System.FilePath String

def nameFromDottedString (value : String) : Lean.Name :=
  value.splitOn "." |>.foldl (fun name component =>
    .str name component) .anonymous

structure ActionSpec where
  State : Type
  Action : Type
  Result : Action -> Type
  step :
    (action : Action) ->
    State ->
    Result action ->
    State ->
    Prop

structure VerifiedArtifact where
  rootModule : String
  buildTarget : String
  trustZeroFile : String

def duplicateStringsAux : List String -> List String -> List String -> List String
  | [], _, duplicates => duplicates
  | item :: rest, seen, duplicates =>
      if seen.contains item then
        let duplicates :=
          if duplicates.contains item then
            duplicates
          else
            duplicates ++ [item]
        duplicateStringsAux rest seen duplicates
      else
        duplicateStringsAux rest (seen ++ [item]) duplicates

def duplicateStrings (items : List String) : List String :=
  duplicateStringsAux items [] []

def checkNoDuplicateStrings (label : String) (items : List String) (emit : Bool) : IO Bool := do
  let duplicates := duplicateStrings items
  let mut ok := true
  for item in duplicates do
    if emit then
      IO.println s!"pdd configuration violation: {label} contains duplicate entry {item}"
    ok := false
  return ok

def normalizePath (path : System.FilePath) : String :=
  path.toString.replace "\\" "/"

/-- File identity is case-insensitive on the supported Windows host. Keep the
original spelling for Lean module names and diagnostics. -/
def pathIdentity (path : String) : String :=
  let normalized := normalizePath (System.FilePath.mk path)
  if System.Platform.isWindows then normalized.toLower else normalized

/-- Artifact locations are canonical paths relative to the project directory.
Reject ambiguous spellings before classifying ownership or touching the disk. -/
def projectRelativePath (path : System.FilePath) : Except String String := do
  let normalized := normalizePath path
  if path.isAbsolute || normalized.isEmpty then
    throw "artifact paths must be nonempty and project-relative"
  for component in normalized.splitOn "/" do
    if component.isEmpty || component == "." || component == ".." then
      throw "artifact paths must not contain empty, `.` or `..` components"
    if component.contains ':' || component.contains '\u0000' then
      throw "artifact paths must not contain drive or stream syntax"
    if System.Platform.isWindows &&
        (component.endsWith "." || component.endsWith " ") then
      throw "artifact paths must not contain Windows path aliases"
  pure normalized

/-- Resolve every existing component, including the output file itself. A
symlink or junction must not give a generated path another artifact's identity. -/
def validateProjectPath (path : System.FilePath) : IO Bool := do
  match projectRelativePath path with
  | .error message =>
      IO.println s!"pdd configuration violation: {path}: {message}"
      pure false
  | .ok normalized =>
      let mut current ← IO.FS.realPath "."
      for component in normalized.splitOn "/" do
        current := current / component
        try
          let metadata ← current.symlinkMetadata
          if metadata.type == .symlink then
            IO.println s!"pdd configuration violation: artifact path traverses a symbolic link: {path}"
            return false
          let resolved ← IO.FS.realPath current
          if pathIdentity resolved.toString != pathIdentity current.toString then
            IO.println s!"pdd configuration violation: artifact path has a different filesystem identity: {path}"
            return false
        catch error =>
          match error with
          | .noFileOrDirectory .. => pure ()
          | _ =>
              IO.println s!"pdd configuration violation: cannot resolve artifact path {path}: {error}"
              return false
      pure true

def normalizedGeneratedFilePaths (files : List (System.FilePath × String)) : List String :=
  files.map (fun (path, _) => pathIdentity (normalizePath path))

def validateGeneratedPaths (files : List GeneratedFile) : IO Bool := do
  let mut ok ← checkNoDuplicateStrings "generated file paths"
    (normalizedGeneratedFilePaths files) true
  for (path, _) in files do
    ok := (← validateProjectPath path) && ok
  pure ok

/-- Opening failures use the IO error channel; only failures after exclusive
creation are returned as data. The handle cannot escape this function, so it
is closed before its caller renames or removes the temporary file on Windows. -/
private def writeNewGeneratedFile
    (path : System.FilePath) (content : String) : IO (Except IO.Error Unit) := do
  let handle ← IO.FS.Handle.mk path .writeNew
  try
    handle.putStr content
    handle.flush
    pure (.ok ())
  catch error => pure (.error error)

/-- Replace the directory entry instead of truncating an existing inode, which
may also be a hard link to a reviewed specification. The exclusive temporary
file stays in the destination directory so rename does not cross filesystems. -/
private def replaceGeneratedFile (path : System.FilePath) (content : String) : IO Unit := do
  for _ in [:16] do
    let nonce ← IO.getRandomBytes 12
    let suffix := String.intercalate "-" (nonce.data.toList.map fun byte => toString byte.toNat)
    let temporary := path.parent.getD "." / s!".pdd-generated-{suffix}.tmp"
    let written ← try
      pure (some (← writeNewGeneratedFile temporary content))
    catch
      | .alreadyExists .. => pure none
      | error => throw error
    match written with
    | none => pure () -- This path belongs to someone else; never remove it.
    | some outcome =>
        try
          match outcome with
          | .ok () => IO.FS.rename temporary path
          | .error error => throw error
        finally
          try IO.FS.removeFile temporary catch
            | .noFileOrDirectory .. => pure ()
            | error => throw error
        return
  throw <| IO.userError s!"could not create an exclusive temporary artifact for {path}"

def writeGeneratedFiles (files : List (System.FilePath × String)) : IO Unit := do
  -- Validate the whole batch before the first write.
  if !(← validateGeneratedPaths files) then
    throw <| IO.userError "invalid generated artifact paths"
  for (path, content) in files do
    IO.FS.createDirAll (path.parent.getD ".")
    replaceGeneratedFile path content
    IO.println s!"generated {path}"

def initializeDirectories (directories : List System.FilePath) : IO Unit := do
  for directory in directories do
    IO.FS.createDirAll directory
  IO.println "pdd.init: artifact directories are ready"

def checkGeneratedFiles (files : List (System.FilePath × String)) : IO Bool := do
  let duplicateOk ← checkNoDuplicateStrings "generated file list"
    (normalizedGeneratedFilePaths files) true
  let mut ok := duplicateOk
  for (path, expected) in files do
    if (← path.pathExists) then
      let actual ← IO.FS.readFile path
      if actual == expected then
        IO.println s!"fresh {path}"
      else
        IO.println s!"stale {path}"
        ok := false
    else
      IO.println s!"missing {path}"
      ok := false
  return ok

def isLeanSourcePath (path : System.FilePath) : Bool :=
  let extension := path.extension.map fun ext =>
    if System.Platform.isWindows then ext.toLower else ext
  extension == some "lean"

def collectLeanFiles (root : System.FilePath) : IO (List String) := do
  let paths ← root.walkDir
  return paths.toList.filterMap fun path =>
    if isLeanSourcePath path then
      some (normalizePath path)
    else
      none

def lakeExecutable : IO String := do
  let configured ← IO.getEnv "LAKE"
  pure (configured.getD "lake")

/-- Lake reconstructs the import search paths from the resolved workspace.
    Repassing an outer `lake exe` environment duplicates every dependency
    and can lose the whole import path in a nested Windows process. -/
def lakeChildEnv : Array (String × Option String) :=
  #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)]

/-- Keep the child's diagnostics live during long builds and source checks. -/
private def runLakeStage (stage : String) (args : Array String) : IO Bool := do
  IO.eprintln s!"pdd.check: {stage}"
  (← IO.getStderr).flush
  let child ← IO.Process.spawn {
    cmd := ← lakeExecutable
    args
    stdin := .null
    env := lakeChildEnv }
  let code ← child.wait
  if code == 0 then return true
  IO.eprintln s!"pdd.check: {stage} failed with exit code {code}"
  return false

def runLakeBuild (buildTarget : String) : IO Bool :=
  runLakeStage s!"lake build {buildTarget}" #["build", buildTarget]

def runLeanTrustZero (trustZeroFile : String) : IO Bool := do
  let ok ← runLakeStage s!"lean --trust=0 source check {trustZeroFile}"
    #["run", "pdd_core/checkSource", trustZeroFile]
  if ok then IO.println "pdd.check: lean --trust=0 source check passed"
  return ok

end PddCore
