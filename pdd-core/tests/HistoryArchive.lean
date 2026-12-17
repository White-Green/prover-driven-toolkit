import PddCore.Archive.Common

/-! End-to-end history tests run through the same Lake entry points as application projects. -/

open Lean System PddCore.Archive

private def write (dir : FilePath) (relative content : String) : IO Unit := do
  let p := dir / relative
  IO.FS.createDirAll p.parent.get!
  IO.FS.writeFile p content

private def lake (dir : FilePath) (args : Array String) : IO String :=
  run "lake" (#["--offline"] ++ args) (some dir)

private def archive (dir : FilePath) (args : Array String) : IO Unit := do
  discard <| lake dir (#["run", "pdd_core/releaseArchive"] ++ args)

private def freezeHistory (dir : FilePath) (policyFile : String) (extra : Array String := #[]) :
    IO (String × String) := do
  let output ← lake dir (#["run", "pdd_core/releaseArchive", "freeze", "history", "--policy", policyFile] ++ extra)
  let [revision, pin] := output.trimAscii.toString.splitOn " "
    | throw <| IO.userError s!"Unexpected freeze output: {output}"
  let path := dir / "history" / revision / "release.json"
  ensure ((← fileDigest path) == pin) "Reported hash differs from the saved manifest"
  let manifest ← loadJson path
  ensure ((← field manifest "version") == toJson 3 && (manifest.getObjVal? "release").isOk == false)
    "Unexpected proof history manifest"
  let stamp ← asString (← field manifest "archivedAt")
  let compact := String.ofList (stamp.toList.filter Char.isDigit)
  ensure (stamp.endsWith "Z" && compact.length == 14 && revision == s!"v{compact}Z-{pin.take 16}")
    "History directory name differs from its recorded UTC time and SHA-256"
  return (revision, pin)

private def rejects (fragment : String) (act : IO Unit) : IO Unit := do
  let result ← act.toBaseIO
  match result with
  | .ok () => throw <| IO.userError s!"Accepted history that should fail: {fragment}"
  | .error e => ensure (e.toString.contains fragment) s!"Expected '{fragment}', got {e}"

private def entry (owner name : String) : Json :=
  Json.mkObj [("module", toJson owner), ("name", toJson name)]

private def policy (modules : List String) (root : Json) (extra : List (String × Json)) : Json :=
  Json.mkObj ([("modules", toJson modules), ("roots", .arr #[root])] ++ extra)

private def writePolicy (dir : FilePath) (name : String) (j : Json) : IO Unit :=
  IO.FS.writeBinFile (dir / name) (jsonBytes j)

private partial def copySource (src dest : FilePath) : IO Unit := do
  if ← src.isDir then
    IO.FS.createDirAll dest
    for entry in ← src.readDir do
      copySource entry.path (dest / entry.fileName)
  else
    IO.FS.createDirAll dest.parent.get!
    IO.FS.writeBinFile dest (← IO.FS.readBinFile src)

private def setup (dir core : FilePath) : IO String := do
  -- A nested Lake build must not try to replace the executable running the
  -- outer suite. Windows locks that executable until its process exits.
  for f in ["PddCore", "lakefile.lean", "lean-toolchain"] do
    copySource (core / f) (dir / "toolkit" / f)
  let config := "name = \"history_app\"\n[[require]]\nname = \"pdd_core\"\npath = \"toolkit\"\n" ++
    "[[require]]\nname = \"pdd_persist\"\npath = \"vocabulary\"\n" ++
    "[[lean_lib]]\nname = \"First\"\n[[lean_lib]]\nname = \"Second\"\n[[lean_lib]]\nname = \"RuleBook\"\n"
  write dir "lakefile.toml" config
  write dir "lean-toolchain" (← IO.FS.readFile (core / "lean-toolchain"))
  write dir "vocabulary/lakefile.toml" "name = \"pdd_persist\"\n[[lean_lib]]\nname = \"PddPersist\"\n"
  discard <| lake dir #["update"]
  return config

private def checkOptions (dir : FilePath) (config : String) : IO Unit := do
  let configured := config.replace "name = \"First\"" ("name = \"First\"\n" ++
    "leanOptions = { maxRecDepth = 2048 }\nweakLeanArgs = [\"-DmaxRecDepth=1\"]\nmoreLeanArgs = [\"-DautoImplicit=false\"]")
  write dir "lakefile.toml" configured
  let claim := entry "First.Options" "First.zeroLe"
  let source := claim.mergeObj (Json.mkObj [("sourceModule", "Init.Prelude"), ("source", "Nat.zero_le")])
  writePolicy dir "options.json" <| policy ["First.Options"] claim [
    ("statements", .arr #[claim]), ("statementSources", .arr #[source])]
  let declaration := "def First.zeroLe : Prop := ∀ n : Nat, 0 ≤ n\n"
  write dir "First/Options.lean" (declaration ++ "def First.copy (x : α) := x\n")
  rejects "Unknown identifier" (discard <| freezeHistory dir "options.json")
  write dir "First/Options.lean" declaration
  let (revision, pin) ← freezeHistory dir "options.json"
  let folder := "history/" ++ revision
  let path := dir / folder / "release.json"
  let settings ← field (← loadJson path) "leanOptions"
  ensure (settings == Json.mkObj [("First.Options", Json.mkObj [
    ("maxRecDepth", toJson 2048), ("autoImplicit", toJson false)])]) "Wrong historical compiler options"
  let verify := #["verify", revision, folder, pin]
  write dir "lakefile.toml" (configured.replace "2048" "512")
  rejects "Current Lean options differ" (archive dir (verify.push "--linked"))
  archive dir verify
  write dir "lakefile.toml" (configured.replace "-DautoImplicit=false" "--trust=1")
  rejects "Unsupported Lean compiler argument" (discard <| freezeHistory dir "options.json")
  write dir "lakefile.toml" config

private def checkChain (dir : FilePath) (config : String) : IO Unit := do
  let vocab := "vocabulary/PddPersist/History.lean"
  -- The captured commands must use the parser's normalized byte offsets. The
  -- client calls an exported alias. Neither the unused variable nor its local
  -- instance should force the discarded type into the saved source.
  let vocabulary := String.intercalate "\r\n" [
    "structure Vocabulary.Unused where value : Nat",
    "variable (ignored : Vocabulary.Unused)",
    "instance : Inhabited Vocabulary.Unused := ⟨⟨0⟩⟩",
    "def Vocabulary.unused := true",
    "partial def Vocabulary.stuck (n : Nat) : Nat := Vocabulary.stuck n",
    "def Vocabulary.advance (n : Nat) := n + 1",
    "namespace Facade", "export Vocabulary (advance unused)", "end Facade", ""]
  write dir vocab vocabulary
  write dir "First/Spec.lean" "namespace First\ndef accepts (n : Nat) := 0 < n\nend First\n"
  let impl := "import PddPersist.History\ndef First.advance := Facade.advance\n"
  write dir "First/Impl.lean" (impl ++ "def First.extra := Vocabulary.stuck 0\n")
  writePolicy dir "partial.json" <| policy ["First.Impl"] (entry "First.Impl" "First.advance")
    [("foundationModules", toJson ["PddPersist.History"])]
  rejects "unsafe, partial or axiom declaration 'Vocabulary.stuck'"
    (discard <| freezeHistory dir "partial.json")
  write dir "First/Impl.lean" impl
  write dir "First/Driver.lean" "import First.Impl\nnamespace First\ndef drive (n : Nat) := advance n\nend First\n"
  write dir "First/Proof.lean" ("import First.Driver\nimport First.Spec\n" ++
    "theorem First.valid (n : Nat) : First.accepts (First.drive n) := Nat.zero_lt_succ n\n")
  write dir "First/Main.lean" "def main : IO Unit := pure ()\n"
  write dir "Second/Proof.lean" ("import First.Proof\n" ++
    "theorem Second.valid (n : Nat) : First.accepts (First.drive (n+1)) := First.valid (n+1)\n")
  write dir "RuleBook.lean" "def RuleBook.positive (n : Nat) : Prop := 0 < n\n"
  let claim := entry "First.Spec" "First.accepts"
  let source := claim.mergeObj (Json.mkObj [("sourceModule", "RuleBook"), ("source", "RuleBook.positive")])
  writePolicy dir "first.json" <| policy ["First.Spec", "First.Impl", "First.Driver", "First.Proof"]
    (entry "First.Proof" "First.valid") [("foundationModules", toJson ["PddPersist.History"]),
      ("statements", .arr #[claim]), ("statementSources", .arr #[source])]
  writePolicy dir "second.json" <| policy ["Second.Proof"] (entry "Second.Proof" "Second.valid")
    [("historicalModules", toJson ["First.Proof", "First.Spec", "First.Driver"])]
  let (first, firstPin) ← freezeHistory dir "first.json"
  let firstDir := "history/" ++ first
  let path := dir / firstDir / "release.json"
  let manifest ← loadJson path
  ensure ((manifest.getObjVal? "leanOptions").isOk == false) "Unexpected compiler options in history"
  let names := (← fields (← field manifest "files")).map Prod.fst
  let slice := "interfaces/PddPersist/History.lean"
  ensure (names.mergeSort == ["First/Spec.lean", "First/Impl.lean", "First/Driver.lean", "First/Proof.lean", slice].mergeSort)
    "Unexpected history source inventory"
  let saved ← IO.FS.readFile (dir / firstDir / slice)
  ensure (saved.contains "Vocabulary.advance" && saved.contains "export Vocabulary (advance)" &&
    !saved.contains "unused" && !saved.contains "Unused" && !saved.contains "stuck")
    "Saved vocabulary must include only the used API"
  ensure (!(← fields (← field manifest "publicTerms")).isEmpty) "Missing checked semantics"
  let verify := #["verify", first, firstDir, firstPin]
  IO.FS.removeFile (dir / "RuleBook.lean")
  write dir vocab vocabulary
  archive dir (verify.push "--linked")
  rejects "Unpinned historical modules" (discard <| freezeHistory dir "second.json")
  let (second, _) ← freezeHistory dir "second.json" #["--parent", firstDir]
  let child ← loadJson (dir / "history" / second / "release.json")
  ensure ((← field child "parents") == Json.mkObj [(firstDir, .str firstPin)]) "Missing parent identity"
  write dir "First/Spec.lean" "def First.accepts (_ : Nat) := False\n"
  archive dir verify
  rejects "Current import differs" (archive dir (verify.push "--linked"))
  write dir "lakefile.toml" (config.replace "name = \"First\"" s!"name = \"First\"\nsrcDir = \"{firstDir}\"")
  discard <| lake dir #["build", "Second.Proof"]
  archive dir (verify.push "--linked")
  write dir vocab "def Vocabulary.replacement := false\n"
  archive dir verify
  -- Force an incompatible live build, then remove this API altogether.
  -- A normal shipping Lake build can use the frozen module from the
  -- dependency's original package, alongside a versioned replacement.
  discard <| lake dir #["build", "PddPersist.History"]
  IO.FS.removeFile (dir / vocab)
  archive dir verify
  write dir "vocabulary/PddPersist/Current.lean" "def Vocabulary.Current.advance (n : Nat) := n + 2\n"
  write dir "vocabulary/lakefile.toml" ("name = \"pdd_persist\"\n[[lean_lib]]\nname = \"PddPersist\"\n" ++
    "[[lean_lib]]\nname = \"ArchivedHistory\"\nroots = [\"PddPersist.History\"]\n" ++
    "srcDir = \"../" ++ firstDir ++ "/interfaces\"\n")
  write dir "Second/Coexist.lean" ("import Second.Proof\nimport PddPersist.Current\n" ++
    "example : First.drive 1 = 2 := rfl\nexample : Vocabulary.Current.advance 1 = 3 := rfl\n")
  discard <| lake dir #["build", "Second.Coexist"]
  archive dir (verify.push "--linked")
  write dir (firstDir ++ "/" ++ slice) "def Vocabulary.advance (n : Nat) := n + 2\n"
  rejects "Invalid release input" (archive dir verify)
  write dir (firstDir ++ "/" ++ slice) saved
  write dir (firstDir ++ "/First/Impl.lean") "def other := 1\n"
  rejects "Invalid release input" (archive dir verify)

def main : IO Unit := do
  let core ← IO.FS.realPath "."
  IO.FS.withTempDir fun dir => do
    let config ← setup dir core
    checkOptions dir config
    checkChain dir config
  IO.println "pdd-core Lean history archive tests passed"
