import PddPersist.Migrate
import PddEvolution.OneShot
import PddCore.ReleasePreparation.References

namespace PddPersist.ConfigTest
open Lean PddCore.Archive

private def pin (release archivedAt : String) (c : Char) : ReleasePin :=
  ⟨release, String.ofList (List.replicate 64 c), archivedAt⟩

private def windows : IO Unit := do
  let first := pin "first" "2024-02-29T11:59:59Z" 'a'
  let boundary := pin "boundary" "2024-02-29T12:00:00Z" 'b'
  let latest := pin "latest" "2024-03-31T12:00:00Z" 'c'
  let atTime := latest.archivedAt
  let history := [first, boundary, latest]
  let policy : Compatibility := { data := [⟨.months 1, .read⟩], concurrent := .previous 1 }
  let support ← IO.ofExcept <| policy.resolve atTime history
  ensure (support.data == [⟨boundary, .read⟩, ⟨latest, .read⟩] && support.concurrent == [latest])
    "Clipped month or concurrent support window is incorrect"
  ensure (support.history == history) "A support window truncated the release ancestry"
  ensure ((← IO.ofExcept <| fromJson? (α := Support) (toJson support)) == support)
    "Support serialization changed pins"
  ensure ((← IO.ofExcept <| fromJson? (α := Compatibility) (toJson policy)) == policy)
    "Policy serialization changed windows"
  let since : Compatibility := { concurrent := .since boundary.release }
  let selected ← IO.ofExcept <| since.resolve atTime history
  ensure (selected.data == history.map (⟨·, .read⟩) && selected.concurrent == [boundary, latest])
    "Inclusive release support is incorrect"
  let http : Compatibility := { data := [⟨.previous 1, .readWritePreserving⟩] }
  let selected ← IO.ofExcept <| http.resolve atTime history
  ensure (selected.data == [⟨latest, .readWritePreserving⟩] &&
      selected.concurrent == [latest] && selected.history == history)
    "HTTP support extends beyond the previous release or truncates the history"
  let cli : Compatibility := { data := [⟨.all, .readWrite⟩], concurrent := .previous 0 }
  let selected ← IO.ofExcept <| cli.resolve atTime history
  ensure (selected.concurrent.isEmpty && selected.data == history.map (⟨·, .readWrite⟩))
    "CLI read/write support requires concurrent service or omits archives"
  let custom : Compatibility := {
    data := [⟨.previous 1, .writePreserving⟩, ⟨.release first.release, .unsupported⟩]
    fallback := .read }
  let selected ← IO.ofExcept <| custom.resolve atTime history
  ensure (selected.data == [⟨boundary, .read⟩, ⟨latest, .writePreserving⟩])
    "Exact release, fallback or preservation mode ignored"
  ensure ((← IO.ofExcept <| { custom with data := custom.data.reverse }.resolve atTime history) == selected)
    "Disjoint rules depend on configuration order"
  for data in [[⟨.since "unknown", .read⟩], [⟨.release "unknown", .unsupported⟩],
      [⟨.previous 2, .read⟩, ⟨.release boundary.release, .unsupported⟩],
      [⟨.all, .readWrite⟩, ⟨.months 1, .readWrite⟩]] do
    ensure ({ since with data }.resolve atTime history).toOption.isNone
      "Unknown or overlapping compatibility rule was accepted"
  for invalid in [[latest, boundary], [first, first], [first, { latest with sha256 := first.sha256 }],
      [{ latest with sha256 := "bad" }], [{ latest with archivedAt := "2023-02-29T00:00:00Z" }],
      [{ latest with archivedAt := "2024-03-31T12:00:01Z" }]] do
    ensure (policy.resolve atTime invalid).toOption.isNone "Invalid release ancestry accepted"

open PddCore.StateHistory PddCore.ReleasePreparation in
private def fixture (root : System.FilePath) : IO Unit := do
  let put := fun name (text : String) => Commit.put root name text.toUTF8
  put "lean-toolchain" (← IO.FS.readFile "lean-toolchain")
  put "state/A/State.lean" "abbrev state.A.SurfaceState := Nat\n"
  put "state/B/State.lean" "abbrev state.B.SurfaceState := Nat\n"
  put "state/B/FromParent.lean" ("import state.A.State\nimport state.B.State\n" ++
    "def state.B.migrate (n : state.A.SurfaceState) (m : state.B.SurfaceState) := m = n + 1\n")
  let a ← capture root "A" none
  let b ← capture root "B" (some a.head)
  for node in [a,b] do Commit.put root (manifestPath node.node) (jsonBytes (toJson node))
  Commit.put root "state/head.json" (jsonBytes (toJson b.head))
  let old := "ReleaseHistory.E_old.App"
  let edition := "ReleaseHistory.E_current"
  let current := edition ++ ".App"
  let facade := current ++ ".Archives"
  let entry := fun m n => { module := m, name := m ++ "." ++ n : Entry }
  let oldEntry := entry old
  let refs : CurrentRef := { driver := entry current "driver", observe := entry current "observe" }
  let modules := ["state.A.State", old]
  Commit.put root (leanPath old) (← IO.FS.readBinFile "tests/MigrateOld.lean")
  Commit.put root (leanPath current) (← IO.FS.readBinFile "tests/MigrateCurrent.lean")
  let files ← modules.mapM fun m => do
    let path := leanPath m
    return (path, toJson (digest (← IO.FS.readBinFile (root / path))))
  let archive := fun (stamp epoch : String) (arity : Nat) (parents : List Update.Revision) => do
    let info := Json.mkObj [("parents", toJson parents), ("state", toJson a.head),
      ("shippedDriver", toJson (oldEntry "driver")), ("shippedEpoch", toJson (oldEntry epoch)),
      ("shippedEpochParameters", toJson arity), ("shippedStorage", toJson (oldEntry "storage")),
      ("binding", Json.mkObj [("target", toJson (oldEntry "observe"))])]
    let policy := Json.mkObj [("modules", toJson modules),
      ("roots", toJson (["driver", epoch, "storage", "observe"].map oldEntry))]
    let manifest := Json.mkObj [("kind", .str "lean-history"), ("version", toJson 3),
      ("provenance", info), ("policy", policy), ("files", Json.mkObj files),
      ("parents", Json.mkObj (parents.map fun p => ("releases/" ++ p.release, toJson p.sha256))),
      ("archivedAt", .str stamp)]
    let bytes := jsonBytes manifest
    let sha256 := digest bytes
    let release ← Release.manifestRevision manifest sha256
    let directory := root / "releases" / release
    IO.FS.createDirAll directory
    IO.FS.writeBinFile (directory / "release.json") bytes
    for (path, _) in files do Commit.put directory path (← IO.FS.readBinFile (root / path))
    return { release, sha256 : Update.Revision }
  let first ← archive "2024-01-01T12:00:00Z" "oldFor" 1 []
  let rev ← archive "2024-03-31T12:00:00Z" "old" 0 [first]
  let directory := root / "releases" / rev.release
  let (_, generated) ← archiveReferences root facade [a,b] rev
  put (leanPath facade) generated
  let lock := Json.mkObj [("archive", toJson rev), ("historyPins", ← historyPins root rev),
    ("edition", toJson edition), ("state", toJson b.head), ("archiveRefs", toJson facade),
    ("currentRefs", toJson refs)]
  let file := root / "release.lock"
  IO.FS.writeBinFile file (jsonBytes lock)
  let path := (← IO.getEnv "LEAN_PATH").getD ""
  let env := #[("LEAN_PATH", some (root.toString ++ System.SearchPath.separator.toString ++ path))]
  for name in modules ++ ["state.B.State", "state.B.FromParent", facade, current] do
    let input := System.FilePath.mk (leanPath name)
    let compiled ← IO.Process.output {
      cmd := "lean", cwd := some root, env
      args := #["--trust=0", input.toString, "-o", (input.withExtension "olean").toString] }
    ensure (compiled.exitCode == 0) s!"Compiling {name} failed\n{compiled.stdout}\n{compiled.stderr}"
  let source ← IO.FS.readFile "tests/Migrate.lean"
  IO.FS.writeFile (root / "Migrate.lean") source
  let checked ← IO.Process.output { cmd := "lean", args := #["--run", "Migrate.lean", "17"],
                                    cwd := some root, env }
  ensure (checked.exitCode == 0 && checked.stdout.contains "migrated 18")
    s!"Checked migration failed\n{checked.stdout}\n{checked.stderr}"
  IO.FS.writeBinFile file <| jsonBytes (lock.setObjVal! "historyPins" (Json.mkObj []))
  ensure (← (PddCore.ReleasePreparation.verifiedHistory root).toBaseIO).toOption.isNone
    "Tampered release.lock accepted"
  IO.FS.writeBinFile file (jsonBytes lock)
  IO.FS.writeFile (directory / "release.json") "{}"
  ensure (← (PddCore.ReleasePreparation.verifiedHistory root).toBaseIO).toOption.isNone
    "Tampered predecessor accepted"

def run : IO Unit := do
  windows
  IO.FS.withTempDir fixture

end PddPersist.ConfigTest
