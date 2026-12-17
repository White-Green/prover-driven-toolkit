import PddCore.ReleasePreparation.Edition

namespace PddCore.Tests.StateEdition
open Lean System Archive StateHistory ReleasePreparation

/-- Import two concrete implementations of the same program at once. Editing
    an edition is retained as the starting point of the following release. -/
def check (root : FilePath) : IO Unit := do
  let put := fun p (s : String) => Commit.put root p s.toUTF8
  put "lean-toolchain" "leanprover/lean4:v4.31.0\n"
  put "state/A/State.lean" "namespace state.A\nabbrev SurfaceState := Nat\nend state.A\n"
  put "state/config.json" "{\"currentModule\":\"Demo.CurrentState\",\"currentNamespace\":\"Demo\",\"bindings\":[{\"module\":\"Demo.Driver\",\"name\":\"Demo.answer\",\"argument\":0}]}"
  put "Demo/Impl.lean" "namespace Demo\ndef value : Nat := 7\nend Demo\n"
  put "Demo/Driver.lean" "import Std\r\nimport Demo.Impl\r\nnamespace Demo\r\ndef answer := value\r\nend Demo\r\n"
  put "Demo/Main.lean" "import Demo.Driver\ndef main : IO Unit := IO.println Demo.answer\n"
  put "Demo/Gate.lean" "import Demo.Driver\nnamespace Demo\ndef verified := answer\nend Demo\n"
  put "Demo/TestHelper.lean" "import Demo.Driver\nnamespace Demo.Check\ndef observed := Demo.answer\nend Demo.Check\n"
  put "tests/Read.lean" "import Demo.TestHelper\nopen Demo.Check\nexample : observed = 11 := rfl\nexample : Demo.answer = 11 := rfl\n"
  let head ← capture root "A" none
  let entry : ReleasePreparation.Entry := ⟨"Demo.Driver", "Demo.answer"⟩
  let cfg : ReleasePreparation.Config := {
    specInputs := ["state"], relationModule := "ReleaseHistory.Relation", projectTool := none
    dependencies := [], parents := [], history := Json.mkObj [("roots", toJson [entry])]
    binding := ⟨entry, entry, entry, entry, entry, entry, [entry], none⟩
    edition := some ⟨["Demo"], [], [⟨"DemoExecutable", "Demo.Main", none⟩], ["Demo.Gate"], some ["tests.Read"]⟩ }
  let first := Edition.id "old" "a"
  let second := Edition.id "a" "b"
  let third := Edition.id "b" "c"
  discard <| Edition.materialize root cfg first head
  let firstPath := leanPath (first ++ ".Demo.Impl")
  let frozen ← IO.FS.readBinFile (root / firstPath)
  discard <| Edition.materialize root cfg second head (some first)
  let edit := leanPath (second ++ ".Demo.Impl")
  put edit ((← IO.FS.readFile (root / edit)).replace ":= 7" ":= 11")
  discard <| Edition.materialize root cfg third head (some second)
  ensure ((← IO.FS.readBinFile (root / firstPath)) == frozen) "new editions modified an earlier source"
  let expected := (← Edition.resolve cfg (some third)).binding.program
  ensure (expected.module == third ++ ".Demo.Driver" && expected.name == third ++ ".Demo.answer")
    "release registration is detached from edition"
  let compiler := (← findSysroot) / "bin" / (if Platform.isWindows then "lean.exe" else "lean")
  let compile := fun (mod : String) => do
    let path := leanPath mod
    let outFile := (root / path).withExtension "olean"
    let exe ← IO.Process.output {
      cmd := compiler.toString, args := #[path, "-o", outFile.toString]
      cwd := some root, env := #[("LEAN_PATH", some root.toString)] }
    ensure (exe.exitCode == 0) (exe.stdout ++ exe.stderr)
  for edition in [first, third] do
    for name in ["Demo.Impl", "Demo.Driver", "Demo.Main"] do compile (edition ++ "." ++ name)
  compile (third ++ ".Demo.Gate")
  compile (third ++ ".Demo.TestHelper")
  compile "ReleaseHistory.Current"
  compile "ReleaseHistory.Current.tests.Read"
  compile "ReleaseHistory.Current.DemoExecutable"
  put "Compare.lean" (s!"import {first}.Demo.Driver\nimport ReleaseHistory.Current.DemoExecutable\nimport ReleaseHistory.Current\n" ++
    s!"example : {first}.Demo.answer = 7 ∧ {third}.Demo.answer = 11 := ⟨rfl, rfl⟩\n" ++
    s!"example : {third}.Demo.verified = 11 := rfl\n" ++
    s!"example : main = {third}.Demo.Main.main := rfl\n")
  compile "Compare"
  let policy : ProjectSourcePolicy := {
    leanRoot := "Demo", artifactRoots := [⟨"Demo/Impl.lean", .llmImplementation⟩,
      ⟨"Demo/Gate.lean", .generated⟩, ⟨"Demo/TestHelper.lean", .reviewedComposition⟩,
      ⟨"Demo/Driver.lean", .reviewedComposition⟩, ⟨"Demo/Main.lean", .generated⟩]
    externalImports := [⟨.llmImplementation, [], []⟩] }
  let request : EditionSourceRequest := ⟨third, cfg.relationModule, ["Demo.Impl"], []⟩
  let checkSource := inDirectory root (policy.checkEditionSources request)
  ensure (← checkSource) "the edition did not preserve the template's source policy"
  let candidate := leanPath (third ++ ".Demo.Impl")
  let clean ← IO.FS.readFile (root / candidate)
  put candidate (clean ++ "\ntheorem forged : False := by sorry\n")
  ensure (!(← checkSource)) "an unused admitted proof was allowed in an edited source"
  put candidate ("import Demo.Impl\n" ++ clean)
  ensure (!(← checkSource)) "a candidate imported its mutable template implementation"

end PddCore.Tests.StateEdition
