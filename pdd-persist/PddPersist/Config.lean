import Lean.Data.Json
import Std.Time

namespace PddPersist

/-- A reusable permission describes an effect vocabulary, not a live connection.
    Two adapters cannot exchange their operations just by using the same name. -/
structure Driver where
  name : String
  Op : Type → Type

/-- These policies apply to archived releases. The current release is implicit. -/
inductive VersionSupport where
  | all
  | previous (count : Nat)
  | months (count : Nat)
  | since (release : String)
  | release (id : String)
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

/-- Data guarantees apply to the contents of one previous release. Preserving
    means that the old reader must also understand the new writer's output. -/
inductive DataMode where
  | unsupported
  | readWritePreserving
  | writePreserving
  | read
  | readWrite
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

structure DataRule where
  versions : VersionSupport
  mode : DataMode
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

structure Compatibility where
  data : List DataRule := [⟨.all, .read⟩]
  fallback : DataMode := .unsupported
  concurrent : VersionSupport := .previous 1
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

structure Config where
  state : Type
  /-- The reviewed predicate on this edition's surface state. -/
  invariant : state → Prop
  drivers : List Driver := []
  compatibility : Compatibility := {}

/-- `history` is supplied by the verified archive chain, oldest first.
    This is the immutable manifest digest, not just its short display suffix. -/
structure ReleasePin where
  release : String
  sha256 : String
  archivedAt : String
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

structure DataSupport where
  pin : ReleasePin
  mode : DataMode
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

/-- Keep the full ancestry even when direct read or coexistence support expires. -/
structure Support where
  asOf : String
  history : List ReleasePin
  data : List DataSupport
  concurrent : List ReleasePin
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

private def utc (stamp : String) : Except String (Std.Time.DateTime .GMT) := do
  let format := Std.Time.Formats.leanDateTime24HourNoNanos
  let invalid := s!"Expected a UTC release timestamp YYYY-MM-DDTHH:mm:ssZ, got {stamp}"
  let .ok date := format.parse (stamp.dropEnd 1).toString | throw invalid
  unless stamp.length == 20 && format.format date ++ "Z" == stamp do throw invalid
  return date

private def select (policy : VersionSupport) (atTime : Std.Time.DateTime .GMT)
    (versions : List (ReleasePin × Std.Time.Timestamp)) : Except String (List ReleasePin) := do
  let pins := versions.map Prod.fst
  match policy with
  | .all => return pins
  | .previous n => return pins.drop (pins.length - n)
  | .months n =>
    -- Calendar subtraction clips the day to the last day of the target month.
    let cutoff := (atTime.subMonthsClip (.ofNat n)).toTimestamp
    return (versions.dropWhile fun v => decide (v.2 < cutoff)).map Prod.fst
  | .since id =>
    let selected := pins.dropWhile (·.release != id)
    if selected.isEmpty then throw s!"Unknown compatibility baseline {id}"
    return selected
  | .release id =>
    let some pin := pins.find? (·.release == id)
      | throw s!"Unknown compatibility release {id}"
    return [pin]

/-- The order of rules never resolves a conflict. A fallback classifies the
    remaining pins without requiring an overlapping catch-all selector. -/
private def selectData (policy : Compatibility) (atTime : Std.Time.DateTime .GMT)
    (versions : List (ReleasePin × Std.Time.Timestamp)) : Except String (List DataSupport) := do
  let mut selected : Std.HashMap String DataMode := {}
  for rule in policy.data do
    for pin in ← select rule.versions atTime versions do
      if selected.contains pin.release then
        throw s!"Overlapping compatibility rules for {pin.release}"
      selected := selected.insert pin.release rule.mode
  return versions.filterMap fun (pin, _) =>
    match selected.getD pin.release policy.fallback with
    | .unsupported => none
    | mode => some ⟨pin, mode⟩

/-- Resolve once at release preparation, then recheck with the very same UTC
    instant and lineage. Manifest verification belongs to the release loader.
    Parent order breaks ties between two archives made in the same second. -/
def Compatibility.resolve (policy : Compatibility) (asOf : String)
    (history : List ReleasePin) : Except String Support := do
  let now ← utc asOf
  let mut previous := none
  let mut ids : Std.HashSet String := {}
  let mut digests : Std.HashSet String := {}
  let mut versions := []
  for pin in history do
    if pin.release.isEmpty || ids.contains pin.release || digests.contains pin.sha256 then
      throw s!"Missing or repeated release identity {pin.release}"
    unless pin.sha256.length == 64 && pin.sha256.toList.all (fun c => c.isHexDigit && !c.isUpper) do
      throw s!"Invalid release digest for {pin.release}"
    let stamp := (← utc pin.archivedAt).toTimestamp
    if now.toTimestamp < stamp then throw s!"Future release {pin.release}"
    if let some prev := previous then
      if stamp < prev then throw s!"Out-of-order release {pin.release}"
    previous := some stamp
    ids := ids.insert pin.release
    digests := digests.insert pin.sha256
    versions := (pin, stamp) :: versions
  let ordered := versions.reverse
  return { asOf, history, data := ← selectData policy now ordered,
           concurrent := ← select policy.concurrent now ordered }

/-- Both inputs must come from release preparation, independently of the lock
    being checked. Never re-evaluate a historical support window against today. -/
def Compatibility.checked (policy : Compatibility) (asOf : String)
    (history : List ReleasePin) (support : Support) : Prop :=
  policy.resolve asOf history = .ok support

end PddPersist
