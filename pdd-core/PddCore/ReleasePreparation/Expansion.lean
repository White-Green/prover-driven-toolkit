import PddCore.ReleasePreparation.Workspace

namespace PddCore.ReleasePreparation.Expansion
open Lean System Archive StateHistory

def generator := "PddHttpProfile.Include"
def runtime := "PddHttpProfile.IncludedRuntime"

private structure Edit where
  start : Nat
  stop : Nat
  source : String
  generatorImports? : Option (List String) := none
deriving FromJson

/-- Positions come from the command elaborator, in the normalized UTF-8
    input buffer used by Lean's parser. Offsets must be ordered, disjoint
    and confined to the module body. -/
private def applyEdits (path : String) (input : ByteArray) (start : Nat) (lines : String) :
    IO (String × List String) := do
  let mut cursor := start
  let mut out := ""
  let mut staged? : Option Bool := none
  let mut generatorImports := []
  let entries := (lines.splitOn "\n").filter (!·.trimAscii.isEmpty)
  ensure (!entries.isEmpty) s!"No include expansion was produced for {path}"
  let chunk := fun a b => do
    let some text := String.fromUTF8? (input.extract a b)
      | throw <| IO.userError s!"Invalid UTF-8 boundary in the expansion of {path}"
    return text
  for line in entries do
    let edit : Edit ← IO.ofExcept <| fromJson? (← readJson line.toUTF8)
    ensure (cursor <= edit.start && edit.start < edit.stop && edit.stop <= input.size &&
      !edit.source.trimAscii.isEmpty) s!"Invalid include expansion range in {path}"
    let command ← chunk edit.start edit.stop
    ensure (command.startsWith "PddHttp.include_openapi_spec")
      s!"Expansion in {path} does not refer to an OpenAPI command"
    -- A staged command explicitly imports its runtime dependencies. Ordinary
    -- commands rely on IncludedRuntime, so their import policies cannot mix.
    let names := (edit.generatorImports?.getD []).eraseDups
    let staged := !names.isEmpty
    ensure (staged?.all (· == staged)) s!"mixed staged and ordinary OpenAPI commands in {path}"
    staged? := some staged
    ensure (names.length ≤ 2) s!"expected only OpenAPI configuration and profile imports in {path}"
    for name in names do
      discard <| leanName name
      ensure (name != generator && name != runtime) s!"invalid OpenAPI generator import {name} in {path}"
    generatorImports := (generatorImports ++ names).eraseDups
    out := out ++ (← chunk cursor edit.start) ++ "\n" ++ edit.source ++ "\n"
    cursor := edit.stop
  return (out ++ (← chunk cursor input.size), generatorImports)

/-- Re-elaborate the reviewed source from the staged commit with its own
    dependencies. The temporary output belongs to one invocation. The
    edition receives ordinary Lean definitions and no filesystem reader. -/
def capture (root : FilePath) (path : String) (input : ByteArray) (start : Nat) :
    IO (String × List String) := withArchiveTempDir fun tmp => do
  let file ← checkedPath root path
  let moduleName ← leanName (leanModule path)
  let lake ← PddCore.lakeExecutable
  discard <| Archive.run lake #["--offline", "build", "+" ++ moduleName ++ ":deps"] root
  let raw ← IO.FS.readFile file
  ensure ((raw.replace "\r\n" "\n").toUTF8 == input) s!"Source changed during edition capture: {path}"
  let output ← checkedPath tmp "expansions.jsonl"
  let env := (← archiveChildEnv).push ("PDD_EXPANSIONS", some output.toString)
  let result ← IO.Process.output {
    cmd := lake, args := #["--offline", "env", "lean", "--trust=0", path]
    cwd := some root, env }
  ensure (result.exitCode == 0) s!"Failed to expand {path}:\n{result.stdout}{result.stderr}"
  let output ← checkedPath tmp "expansions.jsonl"
  ensure (← output.pathExists) s!"No include expansion was produced for {path}"
  applyEdits path input start (← IO.FS.readFile output)

end PddCore.ReleasePreparation.Expansion
