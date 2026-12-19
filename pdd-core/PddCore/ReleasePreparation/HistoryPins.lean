import PddCore.Archive.UpdatePlan

namespace PddCore.ReleasePreparation
open Lean System Archive

private abbrev Pin := String × Update.Revision

private def parentsOf (m : Json) : IO (List Update.Revision) := do
  let parents ← (← fields (← field m "parents")).mapM fun (path, value) => do
    let ["releases", release] := path.splitOn "/"
      | throw <| IO.userError s!"Unexpected archive parent path: {path}"
    return { release, sha256 := ← asString value : Update.Revision }
  if let .ok info := m.getObjVal? "provenance" then
    let pins : List Update.Revision ← IO.ofExcept <| info.getObjValAs? _ "parents"
    ensure (pins.length == parents.length && parents.all pins.contains)
      "Archived parent pins disagree with the release provenance"
    return pins
  return parents

/-- Follow manifest edges only. Each timestamp must come from the pinned
    manifest of that release, including the oldest ancestor. -/
private partial def collectPins (root : FilePath) (rev : Update.Revision) (before : Option String)
    (active : List String) (pins : List Pin) : IO (List Pin) := do
  checkSha rev.sha256
  ensure (!rev.release.contains '.' && !active.contains rev.release) "Invalid or cyclic release history"
  discard <| leanName (rev.release.replace "-" "_")
  if let some (date, saved) := pins.find? (fun p => p.2.release == rev.release) then
    ensure (saved == rev && before.all (date <= ·)) s!"Conflicting release history for {rev.release}"
    return pins
  -- This part is also used from the Lean elaborator. Source inventories are
  -- independently verified by the native archive verifier during preparation.
  let path := root / "releases" / rev.release / "release.json"
  let bytes ← IO.FS.readBinFile (← ioPath path)
  ensure (digest bytes == rev.sha256) s!"Invalid release manifest pin: {rev.release}"
  let m ← readJson bytes
  let some date := (m.getObjValAs? String "archivedAt").toOption.filter (!·.trimAscii.isEmpty)
    | throw <| IO.userError s!"Cannot determine compatibility for {rev.release}: missing archivedAt in {path}. Recover the original dated archive and verify its provenance before preparing a release."
  ensure (Release.isHistory m && (← Release.manifestRevision m rev.sha256) == rev.release)
    s!"Unexpected archive identity for {rev.release}"
  ensure (before.all (date <= ·)) s!"Release is newer than its successor: {rev.release}"
  let mut acc := pins
  for parent in ← parentsOf m do
    acc ← collectPins root parent (some date) (rev.release :: active) acc
  return (date, rev) :: acc

/-- Pin the entire history at the time the predecessor was captured, never
    at the time of verification. Preserve ancestry order for same-second ties. -/
def historyPins (root : FilePath) (latest : Update.Revision) : IO Json := do
  let pins ← collectPins root latest none [] []
  let (asOf, _) :: _ := pins | throw <| IO.userError "Missing archived predecessor"
  let ordered := pins.reverse.mergeSort (fun a b => a.1 <= b.1)
  let history := ordered.map fun (date, rev) => (toJson rev).setObjVal! "archivedAt" (toJson date)
  return Json.mkObj [("asOf", toJson asOf), ("history", toJson history)]

/-- Reconstruct the exact pins consumed by compatibility and deployment proofs.
    The release PR verifier separately anchors the newest pin to its Git base. -/
def verifiedHistory (root : FilePath) : IO Json := do
  let lock ← loadJson (root / "release.lock")
  let latest ← IO.ofExcept <| lock.getObjValAs? Update.Revision "archive"
  let expected ← historyPins root latest
  ensure ((← field lock "historyPins") == expected) "release.lock historyPins disagree with verified archive ancestry"
  return expected

end PddCore.ReleasePreparation
