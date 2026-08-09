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

def normalizedGeneratedFilePaths (files : List (System.FilePath × String)) : List String :=
  files.map (fun (path, _) => normalizePath path)

def writeGeneratedFiles (files : List (System.FilePath × String)) : IO Unit := do
  for (path, content) in files do
    IO.FS.createDirAll (path.parent.getD ".")
    IO.FS.writeFile path content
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

def collectLeanFiles (root : System.FilePath) : IO (List String) := do
  let paths ← root.walkDir
  return paths.toList.filterMap fun path =>
    if path.extension == some "lean" then
      some (normalizePath path)
    else
      none

def lakeExecutable : IO String := do
  let configured ← IO.getEnv "LAKE"
  pure (configured.getD "lake")

def runLakeBuild (buildTarget : String) : IO Bool := do
  let lake ← lakeExecutable
  let output ← IO.Process.output {
    cmd := lake
    args := #["build", buildTarget]
  }
  if !output.stdout.isEmpty then
    IO.print output.stdout
  if !output.stderr.isEmpty then
    IO.eprint output.stderr
  if output.exitCode == 0 then
    return true
  else
    IO.println s!"pdd.check: lake build {buildTarget} failed with exit code {output.exitCode}"
    return false

def runLeanTrustZero (trustZeroFile : String) : IO Bool := do
  let lake ← lakeExecutable
  let output ← IO.Process.output {
    cmd := lake
    args := #["env", "lean", "--trust=0", trustZeroFile]
  }
  if !output.stdout.isEmpty then
    IO.print output.stdout
  if !output.stderr.isEmpty then
    IO.eprint output.stderr
  if output.exitCode == 0 then
    IO.println "pdd.check: lean --trust=0 source check passed"
    return true
  else
    IO.println s!"pdd.check: lean --trust=0 source check failed with exit code {output.exitCode}"
    return false

end PddCore
