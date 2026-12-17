import PddEvolution.Handoff
import PddEvolution.Adapters.ReplicatedConfig
import PddEvolution.Adapters.Distribution
import PddEvolution.Project

namespace PddEvolution.AdapterTest

namespace Cloud
open ReplicatedConfig

def old : Request Nat := ⟨some 1, 50⟩
def before : State Bool Nat := ⟨⟨1,10⟩, fun _ => ⟨1,10⟩, []⟩
def pending : State Bool Nat := {before with pending := [old]}
def upgrade : Request Nat := ⟨some 1, 80⟩
def both : State Bool Nat := {pending with pending := [upgrade,old]}
def changed : State Bool Nat := {pending with current := ⟨2,80⟩}

/-- One transcript includes a lost reply, the newer request taking effect,
    a stale read, and the delivery of the old intent after cutover. -/
example :
    Perform (.submit old) before .unknown [.submitted old .unknown] pending ∧
    Perform (.submit old) before .unknown [.submitted old .unknown] before ∧
    Perform (.submit upgrade) pending .accepted [.submitted upgrade .accepted] both ∧
    External both [.delivered upgrade true] .preserve changed ∧
    Perform (.read true) changed ⟨1,10⟩ [.read true ⟨1,10⟩] changed ∧
    External changed [.delivered old false] .preserve {changed with pending := []} := by
  exact ⟨.enqueued .., .dropped .., .enqueued ..,
         .deliver both [] [old] upgrade rfl, .read .., .deliver changed [] [] old rfl⟩

/-- Applying an unconditional overwrite at that same cut changes the value. -/
example : (apply ⟨none,50⟩ changed.current).2.value = 50 := rfl

end Cloud

namespace DeviceOwnership
open Distribution

abbrev World := State Bool Unit Nat
abbrev managed (site : Bool) := site = true

def available : World := {empty with published := fun r => r == 7}
def cached : World := {available with installed := fun _ r => r == 7}

-- The same installed revision can be activated by the user at the private
-- device and by the operator only at the managed site.
example : handler managed (.command (.install false 7)) available =
    (false, [.command (.install false 7) false], available) := rfl
example : handler managed (.command (.activate false 7)) cached =
    (false, [.command (.activate false 7) false], cached) := rfl
example : handler managed (.command (.withdraw false 7)) cached =
    (false, [.command (.withdraw false 7) false], cached) := rfl
example : (handler managed (.command (.activate true 7)) cached).2.2.selected true = some 7 := rfl
example : ∃ s : World, External (fun site => site = false) cached [.command (.activate false 7) true] .preserve s ∧
    s.selected false = some 7 := ⟨_, .activate rfl rfl, rfl⟩

end DeviceOwnership

namespace UpgradeWorker
open Journal

/-- V2 encodes the same progress position ten higher. Both understand a
    pending V1 operation and reject the same negative acknowledgements. -/
def resume : Resume Bool Nat Nat Bool :=
  fun _ cursor amount success => if success then some (cursor + amount) else none

def transfer : Transfer resume false true where
  translate cursor := some (cursor + 10)
  resumes := by
    intro old new translated request reply
    cases translated
    cases reply <;> simp [resume, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def fresh : Journal Bool Nat Nat := {revision := false, checkpoint := 0}
def waiting : Journal Bool Nat Nat := {fresh with nextKey := 1, pending := some ⟨0,3⟩}
def moved : Journal Bool Nat Nat := {waiting with epoch := 1, revision := true, checkpoint := 10}

example : submit 0 3 fresh = some waiting := rfl
example : handoff transfer 0 waiting = some moved := rfl
example : confirm resume 0 0 true moved = none := rfl
example : submit 1 9 moved = none := rfl
example : confirm resume 1 0 true moved = some {moved with checkpoint := 13, pending := none} := rfl
example : (confirm resume 1 0 true moved).bind (confirm resume 1 0 true) = none := rfl

end UpgradeWorker

namespace Concurrent
inductive Op : Type → Type where
  | increment : Op Nat

def host : Platform Op Nat Nat where
  initial s := s = 0
  perform op s result events t := match op with
    | .increment => result = s+1 ∧ events = [result] ∧ t = result
  application _ _ _ := False
  environment _ _ _ _ := False

def controller : Controller Op Nat Unit where
  initial := 0
  tick mark := if mark = 0 then .perform .increment id else .stop ()

abbrev fleet : Fleet Bool Op := ⟨fun _ => Nat, fun _ => Unit, fun _ => controller⟩
def starts : Fleet.State fleet Nat := ⟨0, fun _ => .running 0⟩
def noRestart : Nat → List Nat → Nat → Bool → Bool := fun _ _ _ _ => false

/-- Two overlapping updates see each other's writes. Scheduling the second
    leaves the first continuation at its original result. -/
example : ∃ mid final,
    Fleet.Step fleet host noRestart starts (.worker true [1]) mid ∧
    Fleet.Step fleet host noRestart mid (.worker false [2]) final ∧ final.world = 2 ∧
    final.workers true = .running 1 ∧ final.workers false = .running 2 := by
  let one : Instruction.Step host (controller.tick 0) 0 [1] ⟨1, .running 1⟩ :=
    Instruction.Step.perform (host := host) (op := Op.increment) (next := id)
      (w := 0) (response := 1) (w' := 1) (events := [1]) ⟨rfl,rfl,rfl⟩
  let two : Instruction.Step host (controller.tick 0) 1 [2] ⟨2, .running 2⟩ :=
    Instruction.Step.perform (host := host) (op := Op.increment) (next := id)
      (w := 1) (response := 2) (w' := 2) (events := [2]) ⟨rfl,rfl,rfl⟩
  exact ⟨_, _, .worker starts true rfl one, .worker _ false rfl two, rfl, rfl, rfl⟩

end Concurrent
end PddEvolution.AdapterTest
