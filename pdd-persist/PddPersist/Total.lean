import PddPersist.History

namespace PddPersist

def ActionSpecTotal (spec : PddCore.ActionSpec) : Prop :=
  ∀ action before,
    ∃ result after, spec.step action before result after

def ActionSpecPreservesInvariant
    (spec : PddCore.ActionSpec)
    (invariant : spec.State -> Prop) : Prop :=
  ∀ action before result after,
    spec.step action before result after ->
    invariant before ->
    invariant after

def LogicalEventEnvelope.RespectsSpec
    (envelope : LogicalEventEnvelope spec) : Prop :=
  match envelope.payload with
  | .invoked => True
  | .returned => True
  | .effect event =>
      spec.step event.action event.before event.result event.after

def SchedulerEventsRespectSpec
    (state : PddCore.ProtocolSchedulerState (logicalProtocolSemantics spec)) : Prop :=
  ∀ envelope,
    envelope ∈ state.events ->
    PddPersist.LogicalEventEnvelope.RespectsSpec envelope

def LogicalHistoryEventsRespectSpec
    (history : LogicalHistory spec) : Prop :=
  ∀ envelope,
    envelope ∈ history.events ->
    PddPersist.LogicalEventEnvelope.RespectsSpec envelope

def logicalEffects
    (events : List (LogicalEventEnvelope spec)) :
    List (LogicalEvent spec) :=
  events.filterMap fun envelope =>
    match envelope.payload with
    | .effect event => some event
    | .invoked
    | .returned => none

/-- Persistence reuses Core's adapter-independent transition trace. -/
abbrev ActionTraceRuns (spec : PddCore.ActionSpec) :=
  PddCore.TransitionTraceRuns spec

def LogicalHistorySatisfiesSpec
    (history : LogicalHistory spec) : Prop :=
  LogicalHistoryEventsRespectSpec history
  ∧ ActionTraceRuns spec history.initial
      (logicalEffects history.events) history.final

theorem schedulerStepPreservesEventSpecification
    (step : PddCore.ProtocolSchedulerStep
      (logicalProtocolSemantics spec) before after)
    (beforeValid : SchedulerEventsRespectSpec before) :
    SchedulerEventsRespectSpec after := by
  cases step with
  | start =>
      intro envelope member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact beforeValid _ member
      · simp [PddPersist.LogicalEventEnvelope.RespectsSpec]
  | perform _ _ _ operation _ _ _ _ _ _ _ _ _ valid =>
      change StoreEffectStep spec operation _ _ _ _ at valid
      cases valid with
      | execute =>
          intro envelope member
          simp only [PddCore.wrapProtocolEvents, List.mem_append,
            List.mem_singleton] at member
          rcases member with member | rfl
          · exact beforeValid _ member
          · assumption
  | finish =>
      intro envelope member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact beforeValid _ member
      · simp [PddPersist.LogicalEventEnvelope.RespectsSpec]

theorem schedulerStepsPreserveEventSpecification
    (steps : PddCore.ProtocolSchedulerSteps
      (logicalProtocolSemantics spec) before after)
    (beforeValid : SchedulerEventsRespectSpec before) :
    SchedulerEventsRespectSpec after := by
  induction steps with
  | refl => exact beforeValid
  | tail step rest inductionHypothesis =>
      exact inductionHypothesis
        (schedulerStepPreservesEventSpecification step beforeValid)

theorem schedulerStepPreservesStoreInvariant
    (preserves : ActionSpecPreservesInvariant spec invariant)
    (step : PddCore.ProtocolSchedulerStep
      (logicalProtocolSemantics spec) before after)
    (beforeInvariant : invariant before.state) :
    invariant after.state := by
  cases step with
  | start => exact beforeInvariant
  | perform _ _ _ operation _ _ _ _ _ _ _ _ _ valid =>
      change StoreEffectStep spec operation _ _ _ _ at valid
      cases valid with
      | execute =>
          exact preserves _ _ _ _ (by assumption) beforeInvariant
  | finish => exact beforeInvariant

theorem schedulerStepsPreserveStoreInvariant
    (preserves : ActionSpecPreservesInvariant spec invariant)
    (steps : PddCore.ProtocolSchedulerSteps
      (logicalProtocolSemantics spec) before after)
    (beforeInvariant : invariant before.state) :
    invariant after.state := by
  induction steps with
  | refl => exact beforeInvariant
  | tail step rest inductionHypothesis =>
      exact inductionHypothesis
        (schedulerStepPreservesStoreInvariant preserves step beforeInvariant)

theorem schedulerStepPreservesActionTrace
    (step : PddCore.ProtocolSchedulerStep
      (logicalProtocolSemantics spec) before after)
    (beforeTrace :
      ActionTraceRuns spec initial
        (logicalEffects before.events) before.state) :
    ActionTraceRuns spec initial
      (logicalEffects after.events) after.state := by
  cases step with
  | start => simpa [logicalEffects] using beforeTrace
  | perform _ _ _ operation _ _ _ _ _ _ _ _ _ valid =>
      change StoreEffectStep spec operation _ _ _ _ at valid
      cases valid with
      | execute =>
          simpa [logicalEffects, PddCore.wrapProtocolEvents] using
            beforeTrace.snoc (by assumption)
  | finish => simpa [logicalEffects] using beforeTrace

theorem schedulerStepsPreserveActionTrace
    (steps : PddCore.ProtocolSchedulerSteps
      (logicalProtocolSemantics spec) before after)
    (beforeTrace :
      ActionTraceRuns spec initial
        (logicalEffects before.events) before.state) :
    ActionTraceRuns spec initial
      (logicalEffects after.events) after.state := by
  induction steps with
  | refl => exact beforeTrace
  | tail step rest inductionHypothesis =>
      exact inductionHypothesis
        (schedulerStepPreservesActionTrace step beforeTrace)

theorem logicalProtocolSemanticsTotal
    (total : ActionSpecTotal spec) :
    PddCore.ProtocolSemanticsTotal (logicalProtocolSemantics spec) := by
  intro _ _ operation before
  cases operation with
  | execute action =>
      rcases total action before with ⟨result, after, valid⟩
      exact
        ⟨result, after,
          [{ action := action
             result := result
             before := before
             after := after }],
          StoreEffectStep.execute action before after result valid⟩

theorem concurrentRunsExists
    (total : ActionSpecTotal spec)
    (invocations : List (PddCore.Invocation (StoreEffect spec)))
    (initial : spec.State)
    (uniqueIds :
      (invocations.map fun invocation => invocation.context.id).Nodup) :
    ∃ history : LogicalHistory spec,
      history.invocations = invocations
      ∧ history.initial = initial
      ∧ PddCore.ProtocolConcurrentRuns
        (logicalProtocolSemantics spec) history := by
  exact PddCore.protocolConcurrentRunsExists
    (logicalProtocolSemanticsTotal total) invocations initial uniqueIds

theorem concurrentRunsEventsRespectSpec
    (runs : PddCore.ProtocolConcurrentRuns
      (logicalProtocolSemantics spec) history) :
    LogicalHistoryEventsRespectSpec history := by
  rcases runs with ⟨_, terminal, steps, _, _, _, eventsEq, _⟩
  have initialValid :
      SchedulerEventsRespectSpec
        (PddCore.initialProtocolSchedulerState
          (logicalProtocolSemantics spec)
          history.invocations history.initial) := by
    intro envelope member
    simp [PddCore.initialProtocolSchedulerState] at member
  have terminalValid :=
    schedulerStepsPreserveEventSpecification steps initialValid
  intro envelope member
  apply terminalValid envelope
  simpa [eventsEq] using member

theorem concurrentRunsActionTrace
    (history : LogicalHistory spec)
    (runs : PddCore.ProtocolConcurrentRuns
      (logicalProtocolSemantics spec) history) :
    ActionTraceRuns spec history.initial
      (logicalEffects history.events) history.final := by
  rcases runs with ⟨_, terminal, steps, _, _, stateEq, eventsEq, _⟩
  have initialTrace :
      ActionTraceRuns spec history.initial
        (logicalEffects
          (PddCore.initialProtocolSchedulerState
            (logicalProtocolSemantics spec)
            history.invocations history.initial).events)
        (PddCore.initialProtocolSchedulerState
          (logicalProtocolSemantics spec)
          history.invocations history.initial).state := by
    simpa [PddCore.initialProtocolSchedulerState,
      logicalEffects] using
      (PddCore.TransitionTraceRuns.nil history.initial)
  have terminalTrace :=
    schedulerStepsPreserveActionTrace steps initialTrace
  simpa [stateEq, eventsEq] using terminalTrace

theorem concurrentRunsSatisfySpec
    (history : LogicalHistory spec)
    (runs : PddCore.ProtocolConcurrentRuns
      (logicalProtocolSemantics spec) history) :
    LogicalHistorySatisfiesSpec history :=
  ⟨concurrentRunsEventsRespectSpec runs,
    concurrentRunsActionTrace history runs⟩

theorem concurrentRunsPreserveInvariant
    (preserves : ActionSpecPreservesInvariant spec invariant)
    (history : LogicalHistory spec)
    (runs : PddCore.ProtocolConcurrentRuns
      (logicalProtocolSemantics spec) history)
    (initialInvariant : invariant history.initial) :
    invariant history.final := by
  rcases runs with ⟨_, terminal, steps, _, _, stateEq, _, _⟩
  have terminalInvariant :=
    schedulerStepsPreserveStoreInvariant preserves steps
      (by simpa [PddCore.initialProtocolSchedulerState] using initialInvariant)
  simpa [stateEq] using terminalInvariant

end PddPersist
