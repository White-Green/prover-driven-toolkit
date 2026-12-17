import PddCore.Archive.UnicodePathData
import Std.Data.HashMap

namespace PddCore.Archive

private structure UnicodeTables where
  combiningClass : Std.HashMap Nat Nat := {}
  decomposition : Std.HashMap Nat (List Nat) := {}
  composition : Std.HashMap (Nat × Nat) Nat := {}
  folding : Std.HashMap Nat (List Nat) := {}
  deriving Inhabited

private def tables : UnicodeTables := Id.run do
  let mut result : UnicodeTables := {}
  for line in UnicodeData.records.splitOn "\n" do
    match line.splitOn " " with
    | ["c", cp, n] => result := { result with combiningClass := result.combiningClass.insert cp.toNat! n.toNat! }
    | "d" :: cp :: seq => result := { result with decomposition := result.decomposition.insert cp.toNat! (seq.map String.toNat!) }
    | ["p", a, b, cp] => result := { result with composition := result.composition.insert (a.toNat!, b.toNat!) cp.toNat! }
    | "f" :: cp :: seq => result := { result with folding := result.folding.insert cp.toNat! (seq.map String.toNat!) }
    | [""] => pure ()
    | _ => panic! "Invalid Unicode path table"
  return result

-- Hangul syllables use the algorithmic mappings from Unicode §3.12.
private partial def decompose (cp : Nat) : List Nat :=
  if 0xAC00 ≤ cp && cp < 0xAC00 + 11172 then
    let i := cp - 0xAC00
    let lv := [0x1100 + i / 588, 0x1161 + i % 588 / 28]
    if i % 28 == 0 then lv else lv ++ [0x11A7 + i % 28]
  else match tables.decomposition[cp]? with
    | some seq => seq.flatMap decompose
    | none => [cp]

private def compose? (a b : Nat) : Option Nat :=
  if 0x1100 ≤ a && a < 0x1100 + 19 && 0x1161 ≤ b && b < 0x1161 + 21 then
    some (0xAC00 + (a - 0x1100) * 588 + (b - 0x1161) * 28)
  else if 0xAC00 ≤ a && a < 0xAC00 + 11172 && (a - 0xAC00) % 28 == 0 &&
      0x11A7 < b && b < 0x11A7 + 28 then
    some (a + b - 0x11A7)
  else tables.composition[(a, b)]?

private def combiningClass (cp : Nat) : Nat := tables.combiningClass.getD cp 0

private def ordered (text : String) : Array Nat := Id.run do
  let mut out := #[]
  let mut marks : List (Nat × Nat) := []
  let flush := fun (out : Array Nat) (marks : List (Nat × Nat)) =>
    (marks.reverse.mergeSort (fun a b => a.2 ≤ b.2)).foldl (fun acc mark => acc.push mark.1) out
  for c in text.toList do
    for cp in decompose c.toNat do
      let cc := combiningClass cp
      if cc == 0 then
        out := (flush out marks).push cp
        marks := []
      else marks := (cp, cc) :: marks
  return flush out marks

private def nfc (text : String) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut starter : Option Nat := none
  let mut previousClass := 0
  for cp in ordered text do
    let cc := combiningClass cp
    if let some i := starter then
      if previousClass == 0 || previousClass < cc then
        if let some joined := compose? out[i]! cp then
          out := out.set! i joined
          continue
    if cc == 0 then starter := some out.size
    out := out.push cp
    previousClass := cc
  return out

/-- Portable archive member identity: NFC followed by Unicode default full case folding. -/
def pathFold (s : String) : String := Id.run do
  if s.toList.all (·.toNat < 128) then return s.toLower
  let mut out := ""
  for cp in nfc s do
    match tables.folding[cp]? with
    | some seq => for n in seq do out := out.push (Char.ofNat n)
    | none => out := out.push (Char.ofNat cp)
  return out

end PddCore.Archive
