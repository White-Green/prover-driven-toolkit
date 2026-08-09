import PddCore.Effect
import PddCore.Program

namespace PddCore

/--
The adapter-independent result of an application invocation. Releases are
opaque capabilities that an outer adapter may expose as cookies, headers, CLI
output, or another transport-specific representation.
-/
structure ApplicationResult (Response Release : Type) where
  response : Response
  releases : List Release := []

/--
Relational semantics for one closed effect vocabulary. Package interpreters
provide the executable implementation; proofs reason about this relation.
-/
structure EffectSemantics (Op : Type -> Type) where
  State : Type
  Event : Type
  step :
    {result : Type} ->
    Op result ->
    State ->
    result ->
    State ->
    List Event ->
    Prop

/-- The complete ordered execution of a reified effect program. -/
inductive EffectProgramRuns
    {Op : Type -> Type}
    (semantics : EffectSemantics Op)
    : {result : Type} ->
      EffectProgram Op result ->
      semantics.State ->
      result ->
      semantics.State ->
      List semantics.Event ->
      Prop where
  | pure
      (value : result)
      (state : semantics.State) :
      EffectProgramRuns semantics (.pure value) state value state []
  | call
      (operation : Op observed)
      (next : observed -> EffectProgram Op result)
      (before middle after : semantics.State)
      (observedValue : observed)
      (resultValue : result)
      (operationEvents continuationEvents : List semantics.Event)
      (operationRuns :
        semantics.step operation before observedValue middle operationEvents)
      (continuationRuns :
        EffectProgramRuns semantics (next observedValue) middle resultValue after
          continuationEvents) :
      EffectProgramRuns semantics (.call operation next) before resultValue after
        (operationEvents ++ continuationEvents)

/-- Lift closed-effect semantics into Core's generic program contract model. -/
def effectExecutionModel
    (semantics : EffectSemantics Op)
    : ExecutionModel (EffectProgram Op) where
  State := semantics.State
  Trace := List semantics.Event
  runs := EffectProgramRuns semantics

/--
One reified program observationally refines another when every implementation
execution has a specification execution with the same returned value and the
same selected state and trace observations. Unobserved effects may differ.
-/
def EffectProgramObservationallyRefines
    (semantics : EffectSemantics Op)
    (observeState : semantics.State -> ObservedState)
    (observeTrace : List semantics.Event -> ObservedTrace)
    (implementation specification : EffectProgram Op result) : Prop :=
  forall before value implementationAfter implementationTrace,
    EffectProgramRuns semantics implementation before value
        implementationAfter implementationTrace ->
    exists specificationAfter specificationTrace,
      EffectProgramRuns semantics specification before value
          specificationAfter specificationTrace
      /\ observeState implementationAfter = observeState specificationAfter
      /\ observeTrace implementationTrace = observeTrace specificationTrace

theorem effectProgramObservationallyRefines_self
    (semantics : EffectSemantics Op)
    (observeState : semantics.State -> ObservedState)
    (observeTrace : List semantics.Event -> ObservedTrace)
    (program : EffectProgram Op result) :
    EffectProgramObservationallyRefines semantics observeState observeTrace
      program program := by
  intro before value after events runs
  exact ⟨after, events, runs, rfl, rfl⟩

/--
Events from a sum retain which package owns the primitive operation. This
prevents an application from weakening one component's semantics while
combining several effect vocabularies.
-/
inductive SumEffectEvent
    (left : EffectSemantics Left)
    (right : EffectSemantics Right) where
  | left (event : left.Event)
  | right (event : right.Event)

inductive SumEffectStep
    (left : EffectSemantics Left)
    (right : EffectSemantics Right) :
    {result : Type} ->
    EffectSum Left Right result ->
    left.State × right.State ->
    result ->
    left.State × right.State ->
    List (SumEffectEvent left right) ->
    Prop where
  | left
      (operation : Left result)
      (leftBefore leftAfter : left.State)
      (rightState : right.State)
      (observed : result)
      (events : List left.Event)
      (valid :
        left.step operation leftBefore observed leftAfter events) :
      SumEffectStep left right
        (.left operation)
        (leftBefore, rightState)
        observed
        (leftAfter, rightState)
        (events.map SumEffectEvent.left)
  | right
      (operation : Right result)
      (leftState : left.State)
      (rightBefore rightAfter : right.State)
      (observed : result)
      (events : List right.Event)
      (valid :
        right.step operation rightBefore observed rightAfter events) :
      SumEffectStep left right
        (.right operation)
        (leftState, rightBefore)
        observed
        (leftState, rightAfter)
        (events.map SumEffectEvent.right)

def EffectSemantics.sum
    (left : EffectSemantics Left)
    (right : EffectSemantics Right)
    : EffectSemantics (EffectSum Left Right) where
  State := left.State × right.State
  Event := SumEffectEvent left right
  step := SumEffectStep left right

end PddCore
