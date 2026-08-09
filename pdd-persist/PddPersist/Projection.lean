import PddPersist.Total

namespace PddPersist

def storeLeftEvent?
    (spec : PddCore.ActionSpec)
    (right : PddCore.EffectSemantics Right)
    (event : PddCore.SumEffectEvent (effectSemantics spec) right) :
    Option (LogicalEvent spec) :=
  match event with
  | .left persistenceEvent => some persistenceEvent
  | .right _ => none

theorem storeLeftEvent_filter_left
    (spec : PddCore.ActionSpec)
    (right : PddCore.EffectSemantics Right)
    (events : List (LogicalEvent spec)) :
    (events.map PddCore.SumEffectEvent.left).filterMap
        (storeLeftEvent? spec right) = events := by
  induction events with
  | nil => rfl
  | cons event rest inductionHypothesis =>
      change event ::
          (rest.map PddCore.SumEffectEvent.left).filterMap
            (storeLeftEvent? spec right) =
        event :: rest
      exact congrArg (List.cons event) inductionHypothesis

theorem storeLeftEvent_filter_right
    (spec : PddCore.ActionSpec)
    (right : PddCore.EffectSemantics Right)
    (events : List right.Event) :
    (events.map PddCore.SumEffectEvent.right).filterMap
        (storeLeftEvent? spec right) = [] := by
  induction events with
  | nil => rfl
  | cons event rest inductionHypothesis =>
      change
        (rest.map PddCore.SumEffectEvent.right).filterMap
            (storeLeftEvent? spec right) = []
      exact inductionHypothesis

/-- Standard Core transition projection for a left-hand persistence effect. -/
def storeLeftTransitionProjection
    (spec : PddCore.ActionSpec)
    (right : PddCore.EffectSemantics Right) :
    PddCore.TransitionProjection spec
      ((effectSemantics spec).sum right).toProtocolSemantics where
  projectState := fun state => state.1
  projectEvent := storeLeftEvent? spec right

theorem storeLeftTransitionProjection_sound
    (spec : PddCore.ActionSpec)
    (right : PddCore.EffectSemantics Right) :
    (storeLeftTransitionProjection spec right).Sound := by
  intro context result operation before observed after events valid
  change PddCore.SumEffectStep (effectSemantics spec) right
    operation before observed after events at valid
  cases valid with
  | left persistenceOperation leftBefore leftAfter rightState
      persistenceObserved persistenceEvents persistenceValid =>
      change StoreEffectStep spec persistenceOperation
        leftBefore _ leftAfter persistenceEvents
        at persistenceValid
      change PddCore.TransitionTraceRuns spec leftBefore
        ((persistenceEvents.map PddCore.SumEffectEvent.left).filterMap
          (storeLeftEvent? spec right)) leftAfter
      rw [storeLeftEvent_filter_left]
      cases persistenceValid with
      | execute action actionBefore actionAfter actionResult actionValid =>
          exact PddCore.TransitionTraceRuns.cons
            { action := action
              result := actionResult
              before := leftBefore
              after := leftAfter }
            [] leftAfter actionValid
            (PddCore.TransitionTraceRuns.nil leftAfter)
  | right rightOperation leftState rightBefore rightAfter rightObserved
      rightEvents rightValid =>
      change PddCore.TransitionTraceRuns spec leftState
        ((rightEvents.map PddCore.SumEffectEvent.right).filterMap
          (storeLeftEvent? spec right)) leftState
      rw [storeLeftEvent_filter_right]
      exact PddCore.TransitionTraceRuns.nil (spec := spec) leftState

theorem protocolConcurrentRunsStoreLeftTransitionSatisfiesSpec
    (spec : PddCore.ActionSpec)
    (right : PddCore.EffectSemantics Right)
    {history : PddCore.ProtocolHistory
      ((effectSemantics spec).sum right).toProtocolSemantics}
    (runs : PddCore.ProtocolConcurrentRuns
      ((effectSemantics spec).sum right).toProtocolSemantics history) :
    ((storeLeftTransitionProjection spec right).projectHistory history).SatisfiesSpec :=
  PddCore.protocolConcurrentRunsTransitionProjectionSatisfiesSpec
    (storeLeftTransitionProjection spec right)
    (storeLeftTransitionProjection_sound spec right) runs

end PddPersist
