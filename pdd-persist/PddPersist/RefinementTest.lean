import PddPersist.Refinement
import PddPersist.DeploymentTest
import PddPersist.RollingTest
import PddPersist.MaintenanceTest
import PddPersist.StoreRelocationTest
import PddPersist.ConfigTest

namespace PddPersist.RefinementTest

inductive CounterAction where
  | read
  | add (amount : Nat)

def CounterResult : CounterAction -> Type
  | .read => Nat
  | .add _ => PUnit

def CounterStep
    (action : CounterAction)
    (before : Nat)
    (result : CounterResult action)
    (after : Nat)
    : Prop :=
  match action with
  | .read => result = before ∧ after = before
  | .add amount => result = PUnit.unit ∧ after = before + amount

def counterSpec : PddCore.ActionSpec where
  State := Nat
  Action := CounterAction
  Result := CounterResult
  step := CounterStep

def counterContext (id : PddCore.InvocationId) : PddCore.InvocationMeta :=
  { id := id
    actor := 0
    release := 0 }

def completedCounterRead
    (id : PddCore.InvocationId)
    (value : Nat)
    : PddCore.CompletedInvocation (StoreEffect counterSpec) :=
  { invocation :=
      { context := counterContext id
        resultType := Nat
        program := .pure value }
    result := value }

example :
    CompletionMatches
      (completedCounterRead 1 7)
      (completedCounterRead 1 7) := by
  exact ⟨rfl, HEq.rfl⟩

/-- A compiler cannot substitute a different value of the same result type. -/
example :
    ¬ CompletionMatches
      (completedCounterRead 1 8)
      (completedCounterRead 1 7) := by
  intro agreement
  have valueEquality : (8 : Nat) = 7 := eq_of_heq agreement.2
  simp at valueEquality

/-- A result from another invocation cannot be swapped into this position. -/
example :
    ¬ CompletionMatches
      (completedCounterRead 2 7)
      (completedCounterRead 1 7) := by
  intro agreement
  have idEquality : (2 : Nat) = 1 :=
    congrArg PddCore.InvocationMeta.id agreement.1
  simp at idEquality

/-- Extra or missing externally visible completions are rejected. -/
example :
    ¬ CompletionListsMatch
      [completedCounterRead 1 7]
      ([] : List (PddCore.CompletedInvocation (StoreEffect counterSpec))) := by
  simp [CompletionListsMatch]

end PddPersist.RefinementTest

def main : IO Unit := do
  PddPersist.ConfigTest.run
  IO.println "pdd-persist refinement tests passed"
