import PddCore.Basic

/-!
Run from pdd-core with `lake env lean --run tests/GeneratedFileIdentity.lean`.
The fixture uses real filesystem hard links inside an automatically removed
temporary directory; no repository artifact is linked or overwritten.
-/

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw <| IO.userError message

private def expectContents (path : System.FilePath) (expected : String) : IO Unit := do
  expect ((← IO.FS.readFile path) == expected) s!"unexpected contents in {path}"

private def expectNoTemporaryArtifacts : IO Unit := do
  for entry in ← (System.FilePath.mk "Generated").readDir do
    expect (!entry.fileName.startsWith ".pdd-generated-")
      s!"temporary artifact was not removed: {entry.path}"

private def fixture : IO Unit := do
  IO.FS.createDirAll "Spec"
  IO.FS.createDirAll "Generated"
  let reviewed : System.FilePath := "Spec/Reviewed.lean"
  let generated : System.FilePath := "Generated/Binding.lean"
  let specification := "theorem reviewed : True := by trivial\n"
  IO.FS.writeFile reviewed specification
  IO.FS.hardLink reviewed generated
  -- The original in-place write changes both names and fails this check.
  PddCore.writeGeneratedFiles [(generated, "def generatedValue := 1\n")]
  expectContents reviewed specification
  expectContents generated "def generatedValue := 1\n"
  -- Confirm that generation detached the shared identity, not just its bytes.
  IO.FS.writeFile generated "independent generated inode\n"
  expectContents reviewed specification

  PddCore.writeGeneratedFiles [(generated, "updated output\n"),
    ("Generated/New.lean", "new output\n")]
  expectContents generated "updated output\n"
  expectContents "Generated/New.lean" "new output\n"
  expectNoTemporaryArtifacts

  -- A failed replacement must preserve the destination and clean up its temp.
  IO.FS.createDirAll "Generated/Blocked.lean"
  IO.FS.writeFile "Generated/Blocked.lean/keep.txt" "preserved\n"
  let rejected ← try
    PddCore.writeGeneratedFiles [("Generated/Blocked.lean", "must fail\n")]
    pure false
  catch _ => pure true
  expect rejected "renaming a generated file over a directory unexpectedly succeeded"
  expectContents "Generated/Blocked.lean/keep.txt" "preserved\n"
  expectContents reviewed specification
  expectNoTemporaryArtifacts

def main : IO Unit := do
  let previous ← IO.currentDir
  IO.FS.withTempDir fun directory => do
    try
      IO.Process.setCurrentDir directory
      fixture
    finally
      IO.Process.setCurrentDir previous
  IO.println "pdd-core generated-file identity regression passed"
