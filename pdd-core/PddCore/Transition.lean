import PddCore.Basic
import PddCore.Protocol

namespace PddCore

/-- One abstract, state-threaded transition in an application protocol. -/
structure TransitionEvent (spec : ActionSpec) where
  action : spec.Action
  result : spec.Result action
  before : spec.State
  after : spec.State

/-- Invocation and scheduler-order metadata retained by an abstract transition. -/
structure TransitionEventEnvelope (spec : ActionSpec) where
  id : EventId
  invocation : InvocationMeta
  event : TransitionEvent spec

/-- A valid sequential explanation of a list of abstract transitions. -/
inductive TransitionTraceRuns (spec : ActionSpec) :
    spec.State -> List (TransitionEvent spec) -> spec.State -> Prop where
  | nil (state : spec.State) :
      TransitionTraceRuns spec state [] state
  | cons
      (event : TransitionEvent spec)
      (rest : List (TransitionEvent spec))
      (final : spec.State)
      (valid : spec.step event.action event.before event.result event.after)
      (tail : TransitionTraceRuns spec event.after rest final) :
      TransitionTraceRuns spec event.before (event :: rest) final

theorem TransitionTraceRuns.append
    (first : TransitionTraceRuns spec initial firstEvents middle)
    (second : TransitionTraceRuns spec middle secondEvents final) :
    TransitionTraceRuns spec initial (firstEvents ++ secondEvents) final := by
  induction first with
  | nil => simpa using second
  | cons event rest middle valid tail inductionHypothesis =>
      exact .cons event (rest ++ secondEvents) final valid
        (inductionHypothesis second)

theorem TransitionTraceRuns.snoc
    (runs : TransitionTraceRuns spec initial events before)
    (valid : spec.step action before result after) :
    TransitionTraceRuns spec initial
      (events ++
        [{ action := action
           result := result
           before := before
           after := after }])
      after := by
  induction runs with
  | nil state =>
      exact .cons
        { action := action
          result := result
          before := state
          after := after }
        [] after valid (.nil after)
  | cons event rest final headValid tail inductionHypothesis =>
      exact .cons event
        (rest ++
          [{ action := action
             result := result
             before := final
             after := after }])
        after headValid (inductionHypothesis valid)

def TransitionEvent.RespectsSpec
    (event : TransitionEvent spec) : Prop :=
  spec.step event.action event.before event.result event.after

theorem TransitionTraceRuns.event_respects_spec
    (runs : TransitionTraceRuns spec initial events final)
    (event : TransitionEvent spec)
    (member : event ∈ events) : event.RespectsSpec := by
  induction runs with
  | nil => simp at member
  | cons head rest final valid tail inductionHypothesis =>
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact valid
      · exact inductionHypothesis member

/-- Adapter-independent history used by application protocol properties. -/
structure TransitionHistory (spec : ActionSpec) where
  initial : spec.State
  final : spec.State
  events : List (TransitionEventEnvelope spec)

def TransitionHistory.transitions
    (history : TransitionHistory spec) : List (TransitionEvent spec) :=
  history.events.map TransitionEventEnvelope.event

def TransitionHistory.SatisfiesSpec
    (history : TransitionHistory spec) : Prop :=
  TransitionTraceRuns spec history.initial history.transitions history.final

theorem TransitionHistory.event_respects_spec
    (history : TransitionHistory spec)
    (valid : history.SatisfiesSpec)
    (envelope : TransitionEventEnvelope spec)
    (member : envelope ∈ history.events) :
    envelope.event.RespectsSpec := by
  apply valid.event_respects_spec envelope.event
  exact List.mem_map_of_mem member

/-- A global safety property over any number of application interactions. -/
abbrev HistoryProperty (spec : ActionSpec) := TransitionHistory spec -> Prop

def TransitionEventEnvelope.Precedes
    (first second : TransitionEventEnvelope spec) : Prop :=
  first.id < second.id

def TransitionEventEnvelope.SameInvocation
    (first second : TransitionEventEnvelope spec) : Prop :=
  first.invocation.id = second.invocation.id

def TransitionEventEnvelope.ReturnedBeforeInvoked
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    (history : ProtocolHistory semantics)
    (first second : TransitionEventEnvelope spec) : Prop :=
  ProtocolInvocationReturnedBeforeInvoked history
    first.invocation.id second.invocation.id

/--
A deterministic projection from a closed effect protocol to an abstract
application transition system. One invocation may produce any number of host
events, so this does not identify an invocation with a transaction.
-/
structure TransitionProjection
    (spec : ActionSpec)
    {HostOp : Type -> Type}
    (host : ProtocolSemantics HostOp) where
  projectState : host.State -> spec.State
  projectEvent : host.Event -> Option (TransitionEvent spec)

def TransitionProjection.Sound
    {spec : ActionSpec}
    {HostOp : Type -> Type}
    {host : ProtocolSemantics HostOp}
    (projection : TransitionProjection spec host) : Prop :=
    forall (context : InvocationMeta) {result : Type}
      (operation : HostOp result)
      (before : host.State)
      (observed : result)
      (after : host.State)
      (events : List host.Event),
      host.step context operation before observed after events ->
      TransitionTraceRuns spec (projection.projectState before)
        (events.filterMap projection.projectEvent)
        (projection.projectState after)

def TransitionProjection.projectHistoryEvents
    (projection : TransitionProjection spec host) :
    List (ProtocolEventEnvelope host) -> List (TransitionEventEnvelope spec)
  | [] => []
  | envelope :: rest =>
      match envelope.payload with
      | .effect event =>
          match projection.projectEvent event with
          | some transition =>
              { id := envelope.id
                invocation := envelope.invocation
                event := transition } :: projection.projectHistoryEvents rest
          | none => projection.projectHistoryEvents rest
      | .invoked
      | .returned => projection.projectHistoryEvents rest

def TransitionProjection.projectTransitions
    (projection : TransitionProjection spec host)
    (events : List (ProtocolEventEnvelope host)) :
    List (TransitionEvent spec) :=
  (projection.projectHistoryEvents events).map TransitionEventEnvelope.event

def TransitionProjection.projectHistory
    (projection : TransitionProjection spec host)
    (history : ProtocolHistory host) : TransitionHistory spec :=
  { initial := projection.projectState history.initial
    final := projection.projectState history.final
    events := projection.projectHistoryEvents history.events }

theorem TransitionProjection.projectWrappedEvents
    (projection : TransitionProjection spec host)
    (context : InvocationMeta)
    (firstId : EventId)
    (events : List host.Event) :
    projection.projectTransitions
        (wrapProtocolEvents host context firstId events) =
      events.filterMap projection.projectEvent := by
  induction events generalizing firstId with
  | nil => simp [wrapProtocolEvents, projectTransitions, projectHistoryEvents]
  | cons event rest inductionHypothesis =>
      cases projected : projection.projectEvent event with
      | none =>
          simp only [wrapProtocolEvents, projectTransitions,
            projectHistoryEvents, projected, List.filterMap_cons]
          exact inductionHypothesis (firstId + 1)
      | some transition =>
          simp only [wrapProtocolEvents, projectTransitions,
            projectHistoryEvents, projected, List.map_cons,
            List.filterMap_cons]
          exact congrArg (List.cons transition)
            (inductionHypothesis (firstId + 1))

theorem TransitionProjection.projectHistoryEvents_append
    (projection : TransitionProjection spec host)
    (first second : List (ProtocolEventEnvelope host)) :
    projection.projectHistoryEvents (first ++ second) =
      projection.projectHistoryEvents first ++
        projection.projectHistoryEvents second := by
  induction first with
  | nil => rfl
  | cons envelope rest inductionHypothesis =>
      rcases envelope with ⟨id, context, payload⟩
      cases payload with
      | invoked =>
          simpa [TransitionProjection.projectHistoryEvents] using
            inductionHypothesis
      | returned =>
          simpa [TransitionProjection.projectHistoryEvents] using
            inductionHypothesis
      | effect event =>
          cases projected : projection.projectEvent event with
          | none =>
              simpa [TransitionProjection.projectHistoryEvents, projected] using
                inductionHypothesis
          | some transition =>
              simpa [TransitionProjection.projectHistoryEvents, projected] using
                congrArg (List.cons
                  { id := id, invocation := context, event := transition })
                  inductionHypothesis

theorem TransitionProjection.projectTransitions_append
    (projection : TransitionProjection spec host)
    (first second : List (ProtocolEventEnvelope host)) :
    projection.projectTransitions (first ++ second) =
      projection.projectTransitions first ++ projection.projectTransitions second := by
  simp [TransitionProjection.projectTransitions,
    projection.projectHistoryEvents_append, List.map_append]

theorem protocolSchedulerStepPreservesTransitionProjection
    (projection : TransitionProjection spec host)
    (sound : projection.Sound)
    (step : ProtocolSchedulerStep host before after)
    (beforeTrace :
      TransitionTraceRuns spec initial
        (projection.projectTransitions before.events)
        (projection.projectState before.state)) :
    TransitionTraceRuns spec initial
      (projection.projectTransitions after.events)
      (projection.projectState after.state) := by
  cases step with
  | start =>
      rw [projection.projectTransitions_append]
      simpa [TransitionProjection.projectTransitions,
        TransitionProjection.projectHistoryEvents] using beforeTrace
  | perform _ _ context operation _ observed operationBefore operationAfter
      operationEvents _ firstId _ _ valid =>
      have operationTrace :=
        sound context operation operationBefore observed
          operationAfter operationEvents valid
      rw [projection.projectTransitions_append,
        projection.projectWrappedEvents]
      exact beforeTrace.append operationTrace
  | finish =>
      rw [projection.projectTransitions_append]
      simpa [TransitionProjection.projectTransitions,
        TransitionProjection.projectHistoryEvents] using beforeTrace

theorem protocolSchedulerStepsPreserveTransitionProjection
    (projection : TransitionProjection spec host)
    (sound : projection.Sound)
    (steps : ProtocolSchedulerSteps host before after)
    (beforeTrace :
      TransitionTraceRuns spec initial
        (projection.projectTransitions before.events)
        (projection.projectState before.state)) :
    TransitionTraceRuns spec initial
      (projection.projectTransitions after.events)
      (projection.projectState after.state) := by
  induction steps with
  | refl => exact beforeTrace
  | tail step rest inductionHypothesis =>
      exact inductionHypothesis
        (protocolSchedulerStepPreservesTransitionProjection
          projection sound step beforeTrace)

theorem protocolConcurrentRunsTransitionProjectionSatisfiesSpec
    (projection : TransitionProjection spec host)
    (sound : projection.Sound)
    {history : ProtocolHistory host}
    (runs : ProtocolConcurrentRuns host history) :
    (projection.projectHistory history).SatisfiesSpec := by
  rcases runs with ⟨_, terminal, steps, _, _, stateEq, eventsEq, _⟩
  have initialTrace :
      TransitionTraceRuns spec
        (projection.projectState history.initial)
        (projection.projectTransitions
          (initialProtocolSchedulerState host history.invocations
            history.initial).events)
        (projection.projectState
          (initialProtocolSchedulerState host history.invocations
            history.initial).state) := by
    simpa [initialProtocolSchedulerState,
      TransitionProjection.projectTransitions,
      TransitionProjection.projectHistoryEvents] using
      (TransitionTraceRuns.nil (projection.projectState history.initial))
  have terminalTrace :=
    protocolSchedulerStepsPreserveTransitionProjection projection sound steps initialTrace
  simpa [TransitionHistory.SatisfiesSpec, TransitionHistory.transitions,
    TransitionProjection.projectHistory, TransitionProjection.projectTransitions,
    stateEq, eventsEq] using terminalTrace

end PddCore
