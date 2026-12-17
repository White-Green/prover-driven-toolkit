import Std

/-!
Run from pdd-core with `lake env lean --run tests/VerificationRootFreshness.lean`.
All mutable fixture sources and build products live in a temporary Lake package.
-/

private def fixtureDriver : String := "
import PddCore.Project

def main : IO Unit := do
  let check : PddCore.AssumptionCheck :=
    { generatedFile := \"Manifest.lean\"
      importModule := `FreshnessRoot
      rules := [{ declarations := [`freshnessWitness] }] }
  let target : PddCore.VerificationTarget :=
    { id := \"freshness\"
      artifact :=
        { rootModule := \"FreshnessRoot\"
          buildTarget := \"Unrelated\"
          trustZeroFile := \"FreshnessRoot.lean\" }
      assumptionCheck? := some check }
  unless ← target.run do
    throw (IO.userError \"baseline axiom-free verification failed\")
  IO.FS.writeFile \"FreshnessRoot.lean\"
    \"theorem freshnessWitness : True = True := propext Iff.rfl\\n\"
  unless ← PddCore.runLeanTrustZero \"FreshnessRoot.lean\" do
    throw (IO.userError \"updated source did not pass the kernel check\")
  -- A source-only trust-zero invocation leaves the old OLean untouched.
  unless ← check.audit do
    throw (IO.userError \"fixture did not retain an axiom-free stale OLean\")
  if ← target.run then
    throw (IO.userError \"unrelated build target allowed a stale axiom audit\")
  -- Distinguish an audit rejection from an unrelated build or source failure.
  if ← check.audit then
    throw (IO.userError \"verification failed without refreshing the audited OLean\")
  IO.println \"pdd-core verification-root freshness regression passed\"
"

private def runLake (directory : System.FilePath) (args : Array String) : IO Unit := do
  let output ← IO.Process.output { cmd := "lake", args, cwd := some directory }
  IO.print output.stdout
  IO.eprint output.stderr
  unless output.exitCode == 0 do
    throw (IO.userError s!"freshness fixture command failed: lake {args}")

def main : IO Unit := do
  let packageRoot ← IO.FS.realPath "."
  unless ← (packageRoot / "PddCore" / "Project.lean").pathExists do
    throw (IO.userError "run this regression from the pdd-core package directory")
  let toolchain ← IO.FS.readFile (packageRoot / "lean-toolchain")
  IO.FS.withTempDir fun directory => do
    IO.FS.writeFile (directory / "lean-toolchain") toolchain
    IO.FS.writeFile (directory / "lakefile.lean") <|
      "import Lake\nopen Lake DSL\npackage freshness_fixture where\n" ++
      "require pdd_core from " ++ packageRoot.toString.quote ++ "\n" ++
      "lean_lib FreshnessRoot where\nlean_lib Unrelated where\n"
    IO.FS.writeFile (directory / "FreshnessRoot.lean")
      "theorem freshnessWitness : True = True := rfl\n"
    IO.FS.writeFile (directory / "Unrelated.lean")
      "def unrelatedValue : Nat := 0\n"
    IO.FS.writeFile (directory / "Driver.lean") fixtureDriver
    runLake directory #["build", "PddCore.Project"]
    runLake directory #["env", "lean", "--run", "Driver.lean"]
