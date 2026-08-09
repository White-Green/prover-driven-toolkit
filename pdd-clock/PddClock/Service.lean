import PddCore.Runtime
import PddClock.Model

namespace PddClock.Service

inductive Effect : Type -> Type where
  | unixSeconds : Effect Nat

abbrev M := PddCore.EffectProgram Effect

def unixSeconds : M Nat :=
  PddCore.EffectProgram.perform .unixSeconds

structure State where
  lastUnixSeconds : Option Nat := none
deriving DecidableEq, Repr

def initialState : State := {}

inductive Event where
  | unixSeconds (raw observed : Nat)
deriving DecidableEq, Repr

def normalizeReading (previous : Option Nat) (raw : Nat) : Nat :=
  match previous with
  | none => raw
  | some last => max last raw

inductive OperationStep :
    {result : Type} ->
    Effect result ->
    State ->
    result ->
    State ->
    List Event ->
    Prop where
  | unixSeconds
      (before : State)
      (raw observed : Nat)
      (normalized : observed = normalizeReading before.lastUnixSeconds raw) :
      OperationStep .unixSeconds before observed
        { lastUnixSeconds := some observed }
        [.unixSeconds raw observed]

def effectSemantics : PddCore.EffectSemantics Effect where
  State := State
  Event := Event
  step := OperationStep

theorem normalizeReading_not_before
    (previous : Option Nat)
    (raw : Nat) :
    ∀ last, previous = some last -> last <= normalizeReading previous raw := by
  intro last previousEq
  subst previous
  exact Nat.le_max_left _ _

end PddClock.Service
