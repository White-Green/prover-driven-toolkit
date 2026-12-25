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
  let stage := stx[1].getId
  let extra := if stage == `stagedMetadata then
      [("generatorImports", toJson ["Spec.Config", "Spec.Profile"])]
    else if stage == `blankMetadata then [("generatorImports", Json.arr #[])]
    else []
  let name := if stage == `blankMetadata then "second" else "saved"
  let entry := Json.mkObj (extra ++ [("start", toJson stx.getPos?.get!.byteIdx),
    ("stop", toJson (if value == "invalid" then 0 else stx.getTailPos?.get!.byteIdx)),
    ("source", toJson ("def " ++ name ++ " := " ++ value))])
  IO.FS.withFile output .append fun h => h.putStrLn entry.compress
"#
  put "PddHttpProfile/IncludedRuntime.lean" "import Std\n"
  put "api/openapi.yaml" "31"
  put "Spec/Spec.lean" ("import PddHttpProfile.Include\r\n-- 日本語\r\nPddHttp.include_openapi_spec config\r\n" ++
    "PddHttp.include_openapi_spec blankMetadata\r\ndef preserved := 42\r\n")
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
    source.contains "def saved := 31" && source.contains "def second := 31" &&
    source.contains "日本語" && source.contains "def preserved := 42")
    "did not freeze the command at its UTF-8 source range"
  for replacement in ["missing", "invalid"] do
    put "api/openapi.yaml" replacement
    ensure (!(← (freeze ("ReleaseHistory." ++ replacement)).toBaseIO).isOk)
      s!"accepted {replacement} expansion"
  put "api/openapi.yaml" "37"
  put "Spec/Profile.lean" "def profileOnly := 0\n"
  put "Spec/Config.lean" "import Spec.Profile\ndef configOnly := 0\n"
  put "Spec/ProfileData.lean" "def runtimeData := 5\n"
  let header := "import Spec.Config -- 構成\r\nimport PddHttpProfile.Include\r\n"
  let command := "PddHttp.include_openapi_spec stagedMetadata\r\n"
  let staged := header ++ "import Spec.ProfileData\r\nimport Spec.Profile\r\n" ++ command
  for (name, input, expected) in [
      ("MissingDirect", header ++ command, "missing direct OpenAPI generator import Spec.Profile"),
      ("Mixed", staged ++ "PddHttp.include_openapi_spec config\n", "mixed staged and ordinary")] do
    put "Spec/Spec.lean" input
    match ← (freeze ("ReleaseHistory." ++ name)).toBaseIO with
    | .ok _ => throw <| IO.userError s!"accepted {name} expansion"
    | .error e => ensure (e.toString.contains expected) s!"{name}: expected {expected}, got {e}"
  put "Spec/Spec.lean" (staged ++ "def preserved := runtimeData + 1\r\n")
  discard <| freeze "ReleaseHistory.Staged"
  let dir := repo / "ReleaseHistory/Staged/Spec"
  let source ← IO.FS.readFile (dir / "Spec.lean")
  ensure (!source.contains "PddHttpProfile" && !source.contains "include_openapi_spec" &&
    source.contains "構成" && source.contains "def saved := 37" &&
    source.contains "import ReleaseHistory.Staged.Spec.ProfileData" &&
    !(← (dir / "Config.lean").pathExists) && !(← (dir / "Profile.lean").pathExists))
    "staged generator imports were copied or a runtime import was lost"
  IO.FS.removeFile (repo / "api/openapi.yaml")
  IO.FS.removeFile (repo / "PddHttpProfile/Include.lean")
  discard <| PddCore.Archive.run lake #["--offline", "build",
    "+ReleaseHistory.Frozen.Spec.Spec", "+ReleaseHistory.Staged.Spec.Spec"] repo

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

/-- Adopt a two-node history without changing its head, paths or pin. -/
private def adoption (repo core : FilePath) : IO Unit := do
  let write := fun name (s : String) => Commit.put repo name s.toUTF8
  write "lean-toolchain" (← IO.FS.readFile (core / "lean-toolchain"))
  let cfg := r#"{"currentModule":"state.Current","currentNamespace":"state","bindings":[{"module":"App.Api","name":"App.claim","argument":0}]}"#
  write "state/config.json" (cfg.replace "state.Current" "State.Current")
  rejects ["next"] "use state.Current"
  write "state/config.json" cfg
  write "state/A/State.lean" "namespace state.A\nabbrev SurfaceState := Nat\nend state.A\n"
  let a ← PddCore.StateHistory.capture repo "A" none
  let oldType := "import Std\n\nnamespace state.B\n\nabbrev SurfaceState := Nat\n\nend state.B\n"
  let oldRelation := "import state.A.State\nimport state.B.State\n\nnamespace state.B\n\n" ++
    "def migrate (s : state.A.SurfaceState) (t : SurfaceState) := s = t\n\nend state.B\n"
  write "state/B/State.lean" oldType
  write "state/B/FromParent.lean" oldRelation
  let b ← PddCore.StateHistory.capture repo "B" (some a.head)
  for node in [a,b] do
    Commit.put repo (PddCore.StateHistory.manifestPath node.node) (jsonBytes (toJson node))
  Commit.put repo "state/head.json" (jsonBytes (toJson b.head))
  let edit := "import Std\nabbrev SurfaceState := Nat\n"
  write "state/State.lean" (edit.replace "\n" "\r\n")
  write "state/FromParent.lean" ("import state.A.State\nimport state.State\n" ++
    "def migrate (s : state.A.SurfaceState) (t : SurfaceState) := s = t\n")
  let chain ← PddCore.StateHistory.readChain repo
  PddCore.StateHistory.Editable.checkLayout "state" (← PddCore.StateHistory.readConfig repo) chain
  write "state/State.lean" (edit ++ "-- unsealed changes\n")
  rejects ["next"] "differs from"
  write "state/State.lean" edit
  spec ["next", "--node", "C"]
  let migration ← IO.FS.readFile "state/FromParent.lean"
  ensure (migration.contains "import state.B.State" && migration.contains "state.B.SurfaceState" &&
    migration.contains "exact ?_") "draft did not reference the immediate pre-archive parent"
  ensure ((← PddCore.StateHistory.readHead repo) == b.head &&
    (← IO.FS.readFile "state/B/State.lean") == oldType &&
    (← IO.FS.readFile "state/B/FromParent.lean") == oldRelation)
    "adoption rewrote a legacy state"

def main : IO Unit := do
  let core ← IO.FS.realPath "."
  withWorkspace core expansion
  IO.println "verified frozen command expansion without the original external input"
  withWorkspace core fun repo => inDirectory repo (adoption repo core)
  withWorkspace core fun repo => inDirectory repo (suite repo core)
  IO.println "verified editable state layout, typed migrations and linear history"
