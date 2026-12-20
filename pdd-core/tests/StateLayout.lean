import PddCore.StateHistory
import PddCore.ReleasePreparation.Edition

open Lean System PddCore.Archive
open PddCore.ReleasePreparation (inDirectory withWorkspace)

private def spec (args : List String) : IO Unit := do
  ensure ((← PddCore.StateHistory.run args) == 0) s!"state command failed: {args}"

private def rejects (args : List String) (expected : String) : IO Unit := do
  match ← (spec args).toBaseIO with
  | .ok _ => throw (IO.userError s!"unexpected success: {args}")
  | .error e => ensure (e.toString.contains expected) s!"{args}: expected {expected}, got {e}"

/-- Exercise the command protocol without introducing a dependency on pdd-http. -/
private def expansion (repo : FilePath) : IO Unit := do
  let put := fun name (s : String) => Commit.put repo name s.toUTF8
  put "lean-toolchain" (← IO.FS.readFile "lean-toolchain")
  put "lakefile.toml" "name = \"expand_test\"\n[[lean_lib]]\nname = \"PddHttpProfile\"\n[[lean_lib]]\nname = \"Spec\"\n[[lean_lib]]\nname = \"ReleaseHistory\"\n"
  put "PddHttpProfile/Include.lean" r#"import Lean
open Lean Elab Command
syntax (name := includeSpec) "PddHttp.include_openapi_spec " ident : command
@[command_elab includeSpec] def emit : CommandElab := fun stx => do
  let some output ← IO.getEnv "PDD_EXPANSIONS" | return
  let value ← IO.FS.readFile "api/openapi.yaml"
  if value == "missing" then return
  let entry := Json.mkObj [("start", toJson stx.getPos?.get!.byteIdx),
    ("stop", toJson (if value == "invalid" then 0 else stx.getTailPos?.get!.byteIdx)),
    ("source", toJson ("def saved := " ++ value))]
  IO.FS.writeFile output (entry.compress ++ "\n")
"#
  put "PddHttpProfile/IncludedRuntime.lean" "import Std\n"
  put "api/openapi.yaml" "31"
  put "Spec/Spec.lean" "import PddHttpProfile.Include\r\n-- 日本語\r\nPddHttp.include_openapi_spec config\r\ndef preserved := 42\r\n"
  put "Spec/Main.lean" "import Spec.Spec\ndef main : IO Unit := pure ()\n"
  put "State/config.json" r#"{"currentModule":"State.Current","currentNamespace":"State","bindings":[{"module":"Spec.Spec","name":"saved","argument":0}]}"#
  put "State/archive/A/State.lean" "namespace State.archive.A\nabbrev SurfaceState := Nat\nend State.archive.A\n"
  let head ← PddCore.StateHistory.capture repo "State.archive.A" none
  let entry : PddCore.ReleasePreparation.Entry := ⟨"Spec.Spec", "saved"⟩
  let cfg : PddCore.ReleasePreparation.Config := {
    specInputs := ["State","Spec","api"], relationModule := "ReleaseHistory.Relation", projectTool := none
    dependencies := [], parents := [], history := Json.mkObj [("roots", toJson [entry])]
    binding := ⟨entry, entry, entry, entry, entry, entry, [entry], none⟩
    edition := some ⟨["Spec"], [], [⟨"Demo", "Spec.Main", none⟩], ["Spec.Spec"], none⟩ }
  let freeze := fun id => PddCore.ReleasePreparation.Edition.materialize repo cfg id head
  let lake ← PddCore.lakeExecutable
  discard <| PddCore.Archive.run lake #["--offline","update"] repo
  discard <| freeze "ReleaseHistory.Frozen"
  let path := "ReleaseHistory/Frozen/Spec/Spec.lean"
  let source ← IO.FS.readFile (repo / path)
  ensure (source.contains "import PddHttpProfile.IncludedRuntime" && !source.contains "include_openapi_spec" &&
    source.contains "def saved := 31" && source.contains "日本語" && source.contains "def preserved := 42")
    "did not freeze the command at its UTF-8 source range"
  for replacement in ["missing", "invalid"] do
    put "api/openapi.yaml" replacement
    ensure (!(← (freeze ("ReleaseHistory." ++ replacement)).toBaseIO).isOk)
      s!"accepted {replacement} expansion"
  IO.FS.removeFile (repo / "api/openapi.yaml")
  IO.FS.removeFile (repo / "PddHttpProfile/Include.lean")
  discard <| PddCore.Archive.run lake #["--offline", "build", "+ReleaseHistory.Frozen.Spec.Spec"] repo

private def suite (repo core : FilePath) : IO Unit := do
  let git := fun args => Commit.git repo args
  let write := fun name (s : String) => Commit.put repo name s.toUTF8
  discard <| git #["init", "-b", "main"]
  write "lean-toolchain" (← IO.FS.readFile (core / "lean-toolchain"))
  write ".gitattributes" "State/** text eol=lf\n"
  write "lakefile.lean" ("import Lake\nopen Lake DSL\npackage test_project\n" ++
    "require pdd_core from " ++ core.toString.quote ++ "\n" ++
    "lean_lib State where\n  globs := #[.submodules `State]\n" ++
    "lean_lib Spec where\n  globs := #[.submodules `Spec]\n")
  let originalConfig := r#"{"currentModule":"State.Current","currentNamespace":"State","aliases":["Book","BookshelfState"],
    "bindings":[{"module":"Spec.Spec","name":"Spec.initial","argument":0},
                {"module":"Spec.Spec","name":"Spec.config","projection":"Spec.Settings.state"}]}"#
  write "State/config.json" originalConfig
  write "Spec/Spec.lean" "import State.Current\nnamespace Spec\n
structure Settings where
  label : String
  state : Type
  invariant : state → Prop
def config : Settings := ⟨\"test\", State.BookshelfState, State.invariant⟩
def wrong : Settings := ⟨\"test\", Nat, fun _ => True⟩
def weakened : Settings := ⟨\"test\", State.BookshelfState, fun _ => True⟩
def ignores (_ : Settings) : Type := State.BookshelfState
def ignoresInvariant (_ : Settings) : State.BookshelfState → Prop := State.invariant
def initial (s : State.BookshelfState) : Prop := s.books = []
end Spec\n"
  let a := "structure Book where\n  title : String\nstructure BookshelfState where\n  books : List Book\n" ++
    "abbrev SurfaceState := BookshelfState\nabbrev DurableSurfaceState := SurfaceState\ndef durableSurfaceState (s : SurfaceState) := s\n"
  let changed := a.replace "title : String" "title : String\n  author : Option String"
  let b := changed ++ "def invariant (s : SurfaceState) : Prop := s.books.length ≤ 1024\n"
  write "State/State.lean" a
  discard <| PddCore.Archive.run (← PddCore.lakeExecutable) #["--offline", "update"] repo
  spec ["next", "--node", "A"]
  spec ["seal"]
  let original ← IO.FS.readFile "State/archive/A/State.lean"
  discard <| git #["add", "State"]
  let commit := fun name => git #["-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-m", name]
  discard <| commit "Initial state"
  write "State/State.lean" b
  rejects ["check", "--base", "HEAD"] "differs from"
  rejects ["next"] "differs from"
  write "State/State.lean" a
  spec ["next", "--node", "B"]
  let binding := r#",{"module":"Spec.Spec","name":"Spec.config","invariant":"Spec.Settings.invariant"}"#
  let config := (originalConfig.replace "\"BookshelfState\"]" "\"BookshelfState\",\"invariant\"]").replace
    "]}" (binding ++ "]}")
  write "State/config.json" config
  write "State/State.lean" b
  let stub ← IO.FS.readFile "State/FromParent.lean"
  write "State/FromParent.lean" (stub.replace "State.archive.A.SurfaceState" "SurfaceState" |>.replace "exact ?_" "exact True")
  rejects ["seal"] "must define the migration relation"
  let migration := stub.replace "exact ?_" "exact after.books = before.books.map (fun b => ⟨b.title, none⟩)"
  write "State/FromParent.lean" migration
  spec ["next", "--node", "B"]
  ensure ((← IO.FS.readFile "State/FromParent.lean") == migration) "resume replaced a migration"
  discard <| PddCore.Archive.run (← PddCore.lakeExecutable) #["--offline", "build", "+State.FromParent"] repo
  spec ["seal"]
  spec ["check", "--base", "HEAD"]
  let nodes ← PddCore.StateHistory.readChain "."
  ensure (nodes.map (·.invariant?) == [none, some "State.archive.B.invariant"])
    "invariant pin must start with the state version that introduced it"
  write "State/config.json" (config.replace ",\"invariant\"]" "]")
  rejects ["check"] "include invariant in the current state aliases"
  write "State/config.json" (config.replace binding "")
  rejects ["check"] "register an invariant binding"
  write "State/config.json" (config.replace "\"projection\":" "\"invariant\":\"Spec.Settings.invariant\",\"projection\":")
  rejects ["check"] "cannot specify both projection and invariant"
  for extra in ["\"argument\":0,", "\"parameters\":[],", "\"target\":\"durable\","] do
    write "State/config.json" (config.replace "\"projection\"" (extra ++ "\"projection\""))
    rejects ["check"] "A state projection cannot specify"
  for (input, replacement, expected) in [
      ("Spec.config", "Spec.weakened", "must select the current state invariant"),
      ("Spec.Settings.invariant", "Spec.ignoresInvariant", "direct predicate field"),
      ("Spec.Settings.invariant", "Spec.Settings.label", "direct predicate field"),
      ("Spec.config", "Spec.wrong", "must select the current surface state"),
      ("Spec.Settings.state", "Spec.ignores", "direct Type-valued field"),
      ("Spec.Settings.state", "Spec.Settings.label", "direct Type-valued field"),
      ("Spec.config", "Spec.initial", "cannot be applied")] do
    write "State/config.json" (config.replace input replacement)
    rejects ["check"] expected
  write "State/config.json" config
  ensure ((← IO.FS.readFile "State/archive/A/State.lean") == original) "old state was rewritten"
  write "State/archive/A/State.lean" (original ++ "-- edit\n")
  rejects ["check"] "state inputs differ"
  write "State/archive/A/State.lean" original
  IO.FS.createDir "State/archive/Other"
  rejects ["check"] "orphan state archive"
  IO.FS.removeDir "State/archive/Other"
  -- Simulate a competing branch whose committed head is not an ancestor
  -- of B. A valid seal on B alone must not bypass the merge-base check.
  let head ← IO.FS.readFile "State/head.json"
  write "State/head.json" (head.replace "State.archive.B" "State.archive.Other")
  discard <| git #["add", "State/head.json"]
  discard <| commit "Competing head"
  write "State/head.json" head
  rejects ["check", "--base", "HEAD"] "does not descend"
  spec ["next", "--node", "C"]
  let next ← IO.FS.readFile "State/FromParent.lean"
  ensure (next.contains "State.archive.B.SurfaceState" && next.contains "?_") "expected a fresh direct-parent migration"
  rejects ["check"] "unsealed state draft"
  write "State/config.json" originalConfig
  write "State/State.lean" changed
  write "State/FromParent.lean" (next.replace "exact ?_" "exact True")
  rejects ["seal"] "cannot drop the parent state invariant"

def main : IO Unit := do
  let core ← IO.FS.realPath "."
  withWorkspace core expansion
  IO.println "verified frozen command expansion without the original external input"
  withWorkspace core fun repo => inDirectory repo (suite repo core)
  IO.println "verified editable state layout, typed migrations and linear history"
