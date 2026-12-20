import PddCore.Application

namespace PddCore

abbrev InvocationId := Nat
abbrev ActorId := Nat
abbrev EventId := Nat
abbrev ReleaseVersion := Nat

/-- Adapter-independent classification used by concurrent protocol histories. -/
inductive InvocationRole where
  | application
  | migrator
  | maintenance
deriving DecidableEq, Repr

/-- Identity shared by an interface invocation and all of its effect events. -/
structure InvocationMeta where
  id : InvocationId
  actor : ActorId
  release : ReleaseVersion
  role : InvocationRole := .application
  parent : Option InvocationId := none
deriving Repr

/-- A reified invocation whose effect vocabulary may contain any adapters. -/
structure Invocation (Op : Type -> Type) where
  context : InvocationMeta
  resultType : Type
  program : EffectProgram Op resultType

structure CompletedInvocation (Op : Type -> Type) where
  invocation : Invocation Op
  result : invocation.resultType

/--
Concurrent semantics for an effect vocabulary. The invocation context is
available to effects such as locks whose meaning depends on the current actor.
-/
structure ProtocolSemantics (Op : Type -> Type) where
  State : Type
  Event : Type
  step :
    {result : Type} ->
    InvocationMeta ->
    Op result ->
    State ->
    result ->
    State ->
    List Event ->
    Prop

/-- An adapter fixes all observable outcomes of each submitted operation.
    A lost acknowledgement and a restart are separate scheduler transitions. -/
structure StoreProtocol (Op : Type → Type) where
  ops : ProtocolSemantics Op
  failed : InvocationMeta → {α : Type} → Op α → ops.State → ops.State → List ops.Event → Prop
  recover : ActorId → ops.State → ops.State → Prop

/-- Lift ordinary sequential effect semantics into concurrent protocols. -/
abbrev EffectSemantics.toProtocolSemantics
    (semantics : EffectSemantics Op) : ProtocolSemantics Op where
  State := semantics.State
  Event := semantics.Event
  step := fun _ operation before observed after events =>
    semantics.step operation before observed after events

inductive ProtocolHistoryEvent
    (semantics : ProtocolSemantics Op) where
  | invoked
  | effect (event : semantics.Event)
  | returned

structure ProtocolEventEnvelope
    (semantics : ProtocolSemantics Op) where
  id : EventId
  invocation : InvocationMeta
  payload : ProtocolHistoryEvent semantics

def wrapProtocolEvents
    (semantics : ProtocolSemantics Op)
    (context : InvocationMeta)
    : EventId -> List semantics.Event -> List (ProtocolEventEnvelope semantics)
  | _, [] => []
  | id, event :: rest =>
      { id := id
        invocation := context
        payload := .effect event } ::
      wrapProtocolEvents semantics context (id + 1) rest

structure ProtocolSchedulerState
    (semantics : ProtocolSemantics Op) where
  state : semantics.State
  waiting : List (Invocation Op) := []
  pending : List (Invocation Op)
  completed : List (CompletedInvocation Op) := []
  nextEventId : EventId := 0
  events : List (ProtocolEventEnvelope semantics) := []

/--
One scheduler step starts an invocation, executes one primitive effect, or
returns one completed invocation. Effects from all adapters share this order.
-/
inductive ProtocolSchedulerStep
    (semantics : ProtocolSemantics Op) :
    ProtocolSchedulerState semantics ->
    ProtocolSchedulerState semantics ->
    Prop where
  | start
      (beforeInvocations afterInvocations pending : List (Invocation Op))
      (invocation : Invocation Op)
      (state : semantics.State)
      (completed : List (CompletedInvocation Op))
      (nextEventId : EventId)
      (events : List (ProtocolEventEnvelope semantics)) :
      ProtocolSchedulerStep semantics
        { state := state
          waiting := beforeInvocations ++ [invocation] ++ afterInvocations
          pending := pending
          completed := completed
          nextEventId := nextEventId
          events := events }
        { state := state
          waiting := beforeInvocations ++ afterInvocations
          pending := invocation :: pending
          completed := completed
          nextEventId := nextEventId + 1
          events :=
            events ++
              [{ id := nextEventId
                 invocation := invocation.context
                 payload := .invoked }] }
  | perform
      (beforeInvocations afterInvocations : List (Invocation Op))
      (context : InvocationMeta)
      (operation : Op result)
      (next : result -> EffectProgram Op alpha)
      (observed : result)
      (before after : semantics.State)
      (operationEvents : List semantics.Event)
      (completed : List (CompletedInvocation Op))
      (nextEventId : EventId)
      (events : List (ProtocolEventEnvelope semantics))
      (waiting : List (Invocation Op))
      (valid :
        semantics.step context operation before observed after operationEvents) :
      ProtocolSchedulerStep semantics
        { state := before
          waiting := waiting
          pending :=
            beforeInvocations ++
              [{ context := context
                 resultType := alpha
                 program := .call operation next }] ++
              afterInvocations
          completed := completed
          nextEventId := nextEventId
          events := events }
        { state := after
          waiting := waiting
          pending :=
            beforeInvocations ++
              [{ context := context
                 resultType := alpha
                 program := next observed }] ++
              afterInvocations
          completed := completed
          nextEventId := nextEventId + operationEvents.length
          events :=
            events ++
              wrapProtocolEvents semantics context nextEventId operationEvents }
  | finish
      (beforeInvocations afterInvocations : List (Invocation Op))
      (context : InvocationMeta)
      (value : alpha)
      (state : semantics.State)
      (completed : List (CompletedInvocation Op))
      (nextEventId : EventId)
      (events : List (ProtocolEventEnvelope semantics))
      (waiting : List (Invocation Op)) :
      ProtocolSchedulerStep semantics
        { state := state
          waiting := waiting
          pending :=
            beforeInvocations ++
              [{ context := context
                 resultType := alpha
                 program := .pure value }] ++
              afterInvocations
          completed := completed
          nextEventId := nextEventId
          events := events }
        { state := state
          waiting := waiting
          pending := beforeInvocations ++ afterInvocations
          completed :=
            completed ++
              [{ invocation :=
                   { context := context
                     resultType := alpha
                     program := .pure value }
                 result := value }]
          nextEventId := nextEventId + 1
          events :=
            events ++
              [{ id := nextEventId
                 invocation := context
                 payload := .returned }] }

inductive ProtocolSchedulerSteps
    (semantics : ProtocolSemantics Op) :
    ProtocolSchedulerState semantics ->
    ProtocolSchedulerState semantics ->
    Prop where
  | refl (state : ProtocolSchedulerState semantics) :
      ProtocolSchedulerSteps semantics state state
  | tail
      (first : ProtocolSchedulerStep semantics before middle)
      (rest : ProtocolSchedulerSteps semantics middle after) :
      ProtocolSchedulerSteps semantics before after

theorem ProtocolSchedulerSteps.trans
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    {before middle after : ProtocolSchedulerState (Op := Op) semantics}
    (first : ProtocolSchedulerSteps semantics before middle)
    (second : ProtocolSchedulerSteps semantics middle after) :
    ProtocolSchedulerSteps semantics before after := by
  induction first with
  | refl => exact second
  | tail step rest inductionHypothesis =>
      exact .tail step (inductionHypothesis second)

structure ProtocolHistory
    (semantics : ProtocolSemantics Op) where
  invocations : List (Invocation Op)
  initial : semantics.State
  final : semantics.State
  events : List (ProtocolEventEnvelope semantics)
  completed : List (CompletedInvocation Op)

def initialProtocolSchedulerState
    {Op : Type -> Type}
    (semantics : ProtocolSemantics Op)
    (invocations : List (Invocation Op))
    (initial : semantics.State) :
    ProtocolSchedulerState (Op := Op) semantics :=
  { state := initial
    waiting := invocations
    pending := [] }

/-- A single scheduler interleaving for every effect used by all invocations. -/
def ProtocolConcurrentRuns
    {Op : Type -> Type}
    (semantics : ProtocolSemantics Op)
    (history : ProtocolHistory (Op := Op) semantics) : Prop :=
  (history.invocations.map fun invocation => invocation.context.id).Nodup
  ∧
    ∃ terminal : ProtocolSchedulerState (Op := Op) semantics,
      ProtocolSchedulerSteps (Op := Op) semantics
        (initialProtocolSchedulerState semantics history.invocations
          history.initial)
        terminal
      ∧ terminal.waiting = []
      ∧ terminal.pending = []
      ∧ terminal.state = history.final
      ∧ terminal.events = history.events
      ∧ terminal.completed = history.completed

def ProtocolSemanticsTotal
    {Op : Type -> Type}
    (semantics : ProtocolSemantics Op) : Prop :=
  ∀ (context : InvocationMeta) {result : Type}
    (operation : Op result) (before : semantics.State),
    ∃ observed after events,
      semantics.step context operation before observed after events

theorem finishProtocolInvocation
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    {alpha : Type}
    (total : ProtocolSemanticsTotal semantics)
    (context : InvocationMeta)
    (program : EffectProgram Op alpha)
    (before : semantics.State)
    (waiting : List (Invocation Op))
    (completed : List (CompletedInvocation Op))
    (nextEventId : EventId)
    (events : List (ProtocolEventEnvelope semantics)) :
    ∃ terminal : ProtocolSchedulerState (Op := Op) semantics,
      ProtocolSchedulerSteps (Op := Op) semantics
        (show ProtocolSchedulerState (Op := Op) semantics from
          { state := before
            waiting := waiting
            pending :=
              [{ context := context
                 resultType := alpha
                 program := program }]
            completed := completed
            nextEventId := nextEventId
            events := events })
        terminal
      ∧ terminal.waiting = waiting
      ∧ terminal.pending = [] := by
  induction program generalizing before completed nextEventId events with
  | pure value =>
      let terminal : ProtocolSchedulerState (Op := Op) semantics :=
        { state := before
          waiting := waiting
          pending := []
          completed :=
            completed ++
              [{ invocation :=
                   { context := context
                     resultType := alpha
                     program := .pure value }
                 result := value }]
          nextEventId := nextEventId + 1
          events :=
            events ++
              [{ id := nextEventId
                 invocation := context
                 payload := .returned }] }
      refine ⟨terminal, ?_, rfl, rfl⟩
      exact .tail
        (.finish [] [] context value before completed nextEventId events waiting)
        (.refl terminal)
  | call operation next inductionHypothesis =>
      rcases total context operation before with
        ⟨observed, middle, operationEvents, valid⟩
      rcases inductionHypothesis observed middle completed
          (nextEventId + operationEvents.length)
          (events ++
            wrapProtocolEvents semantics context nextEventId operationEvents) with
        ⟨terminal, tailSteps, waitingEq, pendingEq⟩
      refine ⟨terminal, ?_, waitingEq, pendingEq⟩
      exact .tail
        (.perform [] [] context operation next observed before middle
          operationEvents completed nextEventId events waiting valid)
        tailSteps

theorem protocolSchedulerCompletionExists
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    (total : ProtocolSemanticsTotal semantics)
    (invocations : List (Invocation Op))
    (initial : semantics.State)
    (completed : List (CompletedInvocation Op) := [])
    (nextEventId : EventId := 0)
    (events : List (ProtocolEventEnvelope semantics) := []) :
    ∃ terminal : ProtocolSchedulerState (Op := Op) semantics,
      ProtocolSchedulerSteps (Op := Op) semantics
        (show ProtocolSchedulerState (Op := Op) semantics from
          { state := initial
            waiting := invocations
            pending := []
            completed := completed
            nextEventId := nextEventId
            events := events })
        terminal
      ∧ terminal.waiting = []
      ∧ terminal.pending = [] := by
  induction invocations generalizing initial completed nextEventId events with
  | nil =>
      let terminal : ProtocolSchedulerState (Op := Op) semantics :=
        { state := initial
          waiting := []
          pending := []
          completed := completed
          nextEventId := nextEventId
          events := events }
      exact ⟨terminal, .refl terminal, rfl, rfl⟩
  | cons invocation rest inductionHypothesis =>
      let started : ProtocolSchedulerState (Op := Op) semantics :=
        { state := initial
          waiting := rest
          pending := [invocation]
          completed := completed
          nextEventId := nextEventId + 1
          events :=
            events ++
              [{ id := nextEventId
                 invocation := invocation.context
                 payload := .invoked }] }
      have startStep :
          ProtocolSchedulerStep (Op := Op) semantics
            { state := initial
              waiting := invocation :: rest
              pending := []
              completed := completed
              nextEventId := nextEventId
              events := events }
            started := by
        simpa [started] using
          (ProtocolSchedulerStep.start [] rest [] invocation initial completed
            nextEventId events)
      rcases finishProtocolInvocation total invocation.context
          invocation.program initial rest completed (nextEventId + 1)
          (events ++
            [{ id := nextEventId
               invocation := invocation.context
               payload := .invoked }]) with
        ⟨afterInvocation, invocationSteps, waitingEq, pendingEq⟩
      rcases inductionHypothesis afterInvocation.state
          afterInvocation.completed afterInvocation.nextEventId
          afterInvocation.events with
        ⟨terminal, restSteps, terminalWaiting, terminalPending⟩
      have normalizedAfter :
          afterInvocation =
            { state := afterInvocation.state
              waiting := rest
              pending := []
              completed := afterInvocation.completed
              nextEventId := afterInvocation.nextEventId
              events := afterInvocation.events } := by
        cases afterInvocation
        simp_all
      have restSteps' :
          ProtocolSchedulerSteps (Op := Op) semantics afterInvocation terminal := by
        rw [normalizedAfter]
        simpa using restSteps
      refine ⟨terminal, ?_, terminalWaiting, terminalPending⟩
      exact
        (ProtocolSchedulerSteps.tail startStep invocationSteps).trans restSteps'

theorem protocolConcurrentRunsExists
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    (total : ProtocolSemanticsTotal semantics)
    (invocations : List (Invocation Op))
    (initial : semantics.State)
    (uniqueIds :
      (invocations.map fun invocation => invocation.context.id).Nodup) :
    ∃ history : ProtocolHistory (Op := Op) semantics,
      history.invocations = invocations
      ∧ history.initial = initial
      ∧ @ProtocolConcurrentRuns Op semantics history := by
  rcases protocolSchedulerCompletionExists total invocations initial with
    ⟨terminal, steps, waitingEq, pendingEq⟩
  let history : ProtocolHistory (Op := Op) semantics :=
    { invocations := invocations
      initial := initial
      final := terminal.state
      events := terminal.events
      completed := terminal.completed }
  refine ⟨history, rfl, rfl, uniqueIds, terminal, ?_⟩
  exact ⟨steps, waitingEq, pendingEq, rfl, rfl, rfl⟩

/-- A possibly non-quiescent prefix, used by crash and cancellation models. -/
structure ProtocolExecutionPrefix
    (semantics : ProtocolSemantics Op) where
  invocations : List (Invocation Op)
  initial : semantics.State
  terminal : ProtocolSchedulerState (Op := Op) semantics

def ProtocolConcurrentPrefix
    {Op : Type -> Type}
    (semantics : ProtocolSemantics Op)
    (executionPrefix : ProtocolExecutionPrefix (Op := Op) semantics) : Prop :=
  (executionPrefix.invocations.map fun invocation => invocation.context.id).Nodup
  ∧ ProtocolSchedulerSteps semantics
      { state := executionPrefix.initial
        waiting := executionPrefix.invocations
        pending := [] }
      executionPrefix.terminal

def ProtocolEventBelongsTo
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    (history : ProtocolHistory (Op := Op) semantics)
    (event : EventId)
    (invocation : InvocationId) : Prop :=
  ∃ envelope, envelope ∈ history.events
    ∧ envelope.id = event
    ∧ envelope.invocation.id = invocation

def ProtocolEventIsEffect
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    (history : ProtocolHistory (Op := Op) semantics)
    (event : EventId)
    (invocation : InvocationId) : Prop :=
  ∃ envelope effect,
    envelope ∈ history.events
    ∧ envelope.id = event
    ∧ envelope.invocation.id = invocation
    ∧ envelope.payload = .effect effect

def ProtocolInvocationReturnedBeforeInvoked
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    (history : ProtocolHistory (Op := Op) semantics)
    (first second : InvocationId) : Prop :=
  ∃ returned invoked,
    returned ∈ history.events
    ∧ invoked ∈ history.events
    ∧ returned.invocation.id = first
    ∧ invoked.invocation.id = second
    ∧ returned.payload = .returned
    ∧ invoked.payload = .invoked
    ∧ returned.id < invoked.id

def ProtocolProgramOrder
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    (history : ProtocolHistory (Op := Op) semantics)
    (first second : EventId) : Prop :=
  ∃ firstEvent secondEvent,
    firstEvent ∈ history.events
    ∧ secondEvent ∈ history.events
    ∧ firstEvent.id = first
    ∧ secondEvent.id = second
    ∧ firstEvent.invocation.id = secondEvent.invocation.id
    ∧ first < second

def ProtocolHistory.effectEvents
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    (history : ProtocolHistory (Op := Op) semantics) :
    List (InvocationMeta × semantics.Event) :=
  history.events.filterMap fun envelope =>
    match envelope.payload with
    | .effect event => some (envelope.invocation, event)
    | .invoked
    | .returned => none

/-- An event is justified by one valid primitive step of the shared semantics. -/
def ProtocolEventAllowed
    {Op : Type -> Type}
    (semantics : ProtocolSemantics Op)
    (event : semantics.Event) : Prop :=
  ∃ (context : InvocationMeta)
    (result : Type)
    (operation : Op result)
    (before : semantics.State)
    (observed : result)
    (after : semantics.State)
    (events : List semantics.Event),
    semantics.step context operation before observed after events
    ∧ event ∈ events

def ProtocolEventEnvelope.Allowed
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    (envelope : ProtocolEventEnvelope semantics) : Prop :=
  match envelope.payload with
  | .invoked => True
  | .returned => True
  | .effect event => ProtocolEventAllowed semantics event

def ProtocolHistoryEventsAllowed
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    (history : ProtocolHistory (Op := Op) semantics) : Prop :=
  ∀ envelope,
    envelope ∈ history.events -> envelope.Allowed

theorem mem_wrapProtocolEvents
    {Op : Type -> Type}
    (semantics : ProtocolSemantics Op)
    (context : InvocationMeta)
    (firstId : EventId)
    (events : List semantics.Event)
    (envelope : ProtocolEventEnvelope semantics)
    (member : envelope ∈ wrapProtocolEvents semantics context firstId events) :
    ∃ event,
      event ∈ events
      ∧ envelope.invocation = context
      ∧ envelope.payload = .effect event := by
  induction events generalizing firstId with
  | nil => simp [wrapProtocolEvents] at member
  | cons head tail inductionHypothesis =>
      simp only [wrapProtocolEvents, List.mem_cons] at member
      rcases member with rfl | member
      · exact ⟨head, by simp, rfl, rfl⟩
      · rcases inductionHypothesis (firstId := firstId + 1) member with
          ⟨event, eventMember, contextEq, payloadEq⟩
        exact ⟨event, by simp [eventMember], contextEq, payloadEq⟩

theorem protocolSchedulerStepPreservesAllowedEvents
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    {before after : ProtocolSchedulerState (Op := Op) semantics}
    (step : ProtocolSchedulerStep semantics before after)
    (beforeAllowed :
      ∀ envelope, envelope ∈ before.events -> envelope.Allowed) :
    ∀ envelope, envelope ∈ after.events -> envelope.Allowed := by
  cases step with
  | start =>
      intro envelope member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact beforeAllowed _ member
      · simp [ProtocolEventEnvelope.Allowed]
  | perform _ _ context operation _ observed operationBefore operationAfter
      operationEvents _ firstId _ _ valid =>
      intro envelope member
      simp only [List.mem_append] at member
      rcases member with member | member
      · exact beforeAllowed _ member
      · rcases mem_wrapProtocolEvents semantics context firstId operationEvents
            envelope member with
          ⟨event, eventMember, _, payloadEq⟩
        unfold ProtocolEventEnvelope.Allowed
        rw [payloadEq]
        exact
          ⟨context, _, operation, operationBefore, observed, operationAfter,
            operationEvents, valid, eventMember⟩
  | finish =>
      intro envelope member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact beforeAllowed _ member
      · simp [ProtocolEventEnvelope.Allowed]

theorem protocolSchedulerStepsPreserveAllowedEvents
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    {before after : ProtocolSchedulerState (Op := Op) semantics}
    (steps : ProtocolSchedulerSteps semantics before after)
    (beforeAllowed :
      ∀ envelope, envelope ∈ before.events -> envelope.Allowed) :
    ∀ envelope, envelope ∈ after.events -> envelope.Allowed := by
  induction steps with
  | refl => exact beforeAllowed
  | tail step rest inductionHypothesis =>
      exact inductionHypothesis
        (protocolSchedulerStepPreservesAllowedEvents step beforeAllowed)

theorem protocolConcurrentRunsEventsAllowed
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    {history : ProtocolHistory (Op := Op) semantics}
    (runs : ProtocolConcurrentRuns semantics history) :
    ProtocolHistoryEventsAllowed history := by
  rcases runs with ⟨_, terminal, steps, _, _, _, eventsEq, _⟩
  have initialAllowed :
      ∀ envelope,
        envelope ∈
          (initialProtocolSchedulerState semantics history.invocations
            history.initial).events ->
        envelope.Allowed := by
    intro envelope member
    simp [initialProtocolSchedulerState] at member
  have terminalAllowed :=
    protocolSchedulerStepsPreserveAllowedEvents steps initialAllowed
  intro envelope member
  apply terminalAllowed envelope
  simpa [eventsEq] using member

end PddCore
