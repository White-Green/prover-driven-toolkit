import PddPersist.Refinement
import PddPersist.Total

namespace PddPersist

abbrev ProcessEpochId := Nat

inductive BootKind where
  | fresh
  | restart
deriving DecidableEq, Repr

inductive TerminationKind where
  | stopped
  | crashed
deriving DecidableEq, Repr

/--
A logical execution prefix may end with pending invocations. This is the state
at which a process can crash; unlike `LogicalHistory`, it need not be terminal.
-/
structure LogicalExecutionPrefix (spec : PddCore.ActionSpec) where
  invocations : List (PddCore.Invocation (StoreEffect spec))
  initial : spec.State
  terminal :
    PddCore.ProtocolSchedulerState (logicalProtocolSemantics spec)

def LogicalExecutionPrefix.Runs
    (executionPrefix : LogicalExecutionPrefix spec)
    : Prop :=
  (executionPrefix.invocations.map fun invocation => invocation.context.id).Nodup
  ∧ PddCore.ProtocolSchedulerSteps (logicalProtocolSemantics spec)
      (PddCore.initialProtocolSchedulerState
        (logicalProtocolSemantics spec)
        executionPrefix.invocations executionPrefix.initial)
      executionPrefix.terminal

def LogicalExecutionPrefix.finalState
    (executionPrefix : LogicalExecutionPrefix spec)
    : spec.State :=
  executionPrefix.terminal.state

def LogicalExecutionPrefix.completed
    (executionPrefix : LogicalExecutionPrefix spec)
    : List (PddCore.CompletedInvocation (StoreEffect spec)) :=
  executionPrefix.terminal.completed

def LogicalExecutionPrefix.Quiescent
    (executionPrefix : LogicalExecutionPrefix spec)
    : Prop :=
  executionPrefix.terminal.waiting = []
  ∧ executionPrefix.terminal.pending = []

/--
The human-owned durable projection excludes volatile values such as open
connections, locks, caches, and a wall clock. Equality of this projection is
the fixed meaning of recovery; applications cannot replace it with a weaker
history relation.
-/
structure DurabilitySpec (State : Type) where
  DurableView : Type
  project : State -> DurableView
  fresh : State -> Prop

/--
Logical action semantics must be inhabited for every action and state, and
every allowed action transition must preserve the reviewed state invariant.
Keeping this certificate independent of a concrete backend lets every
persistence adapter reuse the same application-level obligations.
-/
structure ActionSpecInvariantCertificate
    (spec : PddCore.ActionSpec)
    (invariant : spec.State -> Prop) : Prop where
  total : ActionSpecTotal spec
  preserves : ActionSpecPreservesInvariant spec invariant

/--
The reviewed invariant survives both normal logical actions and process
boundaries. The recovery clause is deliberately stated over the reviewed
durable projection: volatile state may differ after restart, but such a
difference must not invalidate the application state.
-/
structure LogicalDurabilityInvariantCertificate
    (spec : PddCore.ActionSpec)
    (durability : DurabilitySpec spec.State)
    (invariant : spec.State -> Prop) : Prop where
  actions : ActionSpecInvariantCertificate spec invariant
  freshInvariant :
    ∀ state, durability.fresh state -> invariant state
  recoveryInvariant :
    ∀ before after,
      durability.project before = durability.project after ->
      invariant before -> invariant after

structure LogicalEpoch (spec : PddCore.ActionSpec) where
  id : ProcessEpochId
  boot : BootKind
  execution : LogicalExecutionPrefix spec
  termination : TerminationKind

def LogicalEpoch.Allowed
    (epoch : LogicalEpoch spec)
    : Prop :=
  epoch.execution.Runs
  ∧
    match epoch.termination with
    | .stopped => epoch.execution.Quiescent
    | .crashed => True

def LogicalRecoveryCompatible
    (durability : DurabilitySpec spec.State)
    (before after : LogicalEpoch spec)
    : Prop :=
  durability.project before.execution.finalState =
    durability.project after.execution.initial

def LogicalLifecycleTailAllowed
    (durability : DurabilitySpec spec.State)
    : LogicalEpoch spec -> List (LogicalEpoch spec) -> Prop
  | _, [] => True
  | previous, next :: rest =>
      next.id = previous.id + 1
      ∧ next.boot = .restart
      ∧ next.Allowed
      ∧ LogicalRecoveryCompatible durability previous next
      ∧ LogicalLifecycleTailAllowed durability next rest

/--
A legal lifecycle starts from a reviewed fresh logical state. Every later
epoch is a restart whose initial durable projection equals the state at the
previous stop or crash. Effects completed before a crash are therefore kept;
an invocation that had not returned may also be present if its logical effect
already occurred.
-/
def LogicalLifecycleAllowed
    (durability : DurabilitySpec spec.State)
    : List (LogicalEpoch spec) -> Prop
  | [] => False
  | first :: rest =>
      first.boot = .fresh
      ∧ durability.fresh first.execution.initial
      ∧ first.Allowed
      ∧ LogicalLifecycleTailAllowed durability first rest

def LogicalEpoch.InvariantHolds
    (invariant : spec.State -> Prop)
    (epoch : LogicalEpoch spec) : Prop :=
  invariant epoch.execution.initial
  ∧ invariant epoch.execution.finalState

def LogicalLifecycleInvariantsHold
    (invariant : spec.State -> Prop) :
    List (LogicalEpoch spec) -> Prop
  | [] => True
  | epoch :: rest =>
      epoch.InvariantHolds invariant
      ∧ LogicalLifecycleInvariantsHold invariant rest

theorem LogicalEpoch.invariantHolds
    (certificate :
      LogicalDurabilityInvariantCertificate spec durability invariant)
    (epoch : LogicalEpoch spec)
    (allowed : epoch.Allowed)
    (initialInvariant : invariant epoch.execution.initial) :
    epoch.InvariantHolds invariant := by
  exact
    ⟨initialInvariant,
      by
        have finalInvariant :=
          schedulerStepsPreserveStoreInvariant
            certificate.actions.preserves allowed.1.2 initialInvariant
        simpa [LogicalExecutionPrefix.finalState,
          PddCore.initialProtocolSchedulerState] using
          finalInvariant⟩

theorem logicalLifecycleTailPreservesInvariant
    (certificate :
      LogicalDurabilityInvariantCertificate spec durability invariant)
    (previous : LogicalEpoch spec)
    (rest : List (LogicalEpoch spec))
    (previousFinalInvariant : invariant previous.execution.finalState)
    (allowed : LogicalLifecycleTailAllowed durability previous rest) :
    LogicalLifecycleInvariantsHold invariant rest := by
  induction rest generalizing previous with
  | nil =>
      exact True.intro
  | cons next rest inductionHypothesis =>
      rcases allowed with
        ⟨_, _, nextAllowed, recovery, tailAllowed⟩
      have nextInitialInvariant :=
        certificate.recoveryInvariant
          previous.execution.finalState next.execution.initial
          recovery previousFinalInvariant
      have nextInvariant :=
        next.invariantHolds certificate nextAllowed nextInitialInvariant
      exact
        ⟨nextInvariant,
          inductionHypothesis next nextInvariant.2 tailAllowed⟩

theorem logicalLifecyclePreservesInvariant
    (certificate :
      LogicalDurabilityInvariantCertificate spec durability invariant)
    (lifecycle : List (LogicalEpoch spec))
    (allowed : LogicalLifecycleAllowed durability lifecycle) :
    LogicalLifecycleInvariantsHold invariant lifecycle := by
  cases lifecycle with
  | nil =>
      simp [LogicalLifecycleAllowed] at allowed
  | cons first rest =>
      rcases allowed with
        ⟨_, fresh, firstAllowed, tailAllowed⟩
      have firstInitialInvariant := certificate.freshInvariant _ fresh
      have firstInvariant :=
        first.invariantHolds certificate firstAllowed firstInitialInvariant
      exact
        ⟨firstInvariant,
          logicalLifecycleTailPreservesInvariant certificate first rest
            firstInvariant.2 tailAllowed⟩

/--
A backend-owned prefix model exposes enough fixed observations to compare a
physical crash prefix with a logical crash prefix.
-/
structure PrefixBackend
    (Op : Type -> Type)
    (PhysicalState : Type) where
  History : Type 1
  invocations : History -> List (PddCore.Invocation Op)
  initial : History -> PhysicalState
  final : History -> PhysicalState
  completions : History -> List (PddCore.CompletedInvocation Op)
  invocationRealTime : History -> PddCore.InvocationId ->
    PddCore.InvocationId -> Prop
  runs : History -> Prop
  quiescent : History -> Prop

def operationPrefixBackend
    (semantics : PddCore.ProtocolSemantics Op)
    : PrefixBackend Op semantics.State where
  History := PddCore.ProtocolExecutionPrefix semantics
  invocations := PddCore.ProtocolExecutionPrefix.invocations
  initial := PddCore.ProtocolExecutionPrefix.initial
  final := fun history => history.terminal.state
  completions := fun history => history.terminal.completed
  invocationRealTime := fun history first second =>
    ∃ returned invoked,
      returned ∈ history.terminal.events
      ∧ invoked ∈ history.terminal.events
      ∧ returned.invocation.id = first
      ∧ invoked.invocation.id = second
      ∧ returned.payload = .returned
      ∧ invoked.payload = .invoked
      ∧ returned.id < invoked.id
  runs := PddCore.ProtocolConcurrentPrefix semantics
  quiescent := fun history =>
    history.terminal.waiting = []
    ∧ history.terminal.pending = []

/--
This model is supplied by a persistence backend package, not by application
code. Its recovery relation must preserve the backend's durable projection.
-/
structure PhysicalDurabilitySpec
    (prefixBackend : PrefixBackend Op PhysicalState) where
  DurableView : Type
  project : PhysicalState -> DurableView
  fresh : PhysicalState -> Prop
  recovers : PhysicalState -> PhysicalState -> Prop
  recoveryPreserves :
    ∀ before after,
      recovers before after ->
      project before = project after

structure PhysicalEpoch
    (prefixBackend : PrefixBackend Op PhysicalState) where
  id : ProcessEpochId
  boot : BootKind
  execution : prefixBackend.History
  termination : TerminationKind

def PhysicalEpoch.Allowed
    (prefixBackend : PrefixBackend Op PhysicalState)
    (epoch : PhysicalEpoch prefixBackend)
    : Prop :=
  prefixBackend.runs epoch.execution
  ∧
    match epoch.termination with
    | .stopped => prefixBackend.quiescent epoch.execution
    | .crashed => True

def PhysicalLifecycleTailAllowed
    (prefixBackend : PrefixBackend Op PhysicalState)
    (durability : PhysicalDurabilitySpec prefixBackend)
    : PhysicalEpoch prefixBackend -> List (PhysicalEpoch prefixBackend) -> Prop
  | _, [] => True
  | previous, next :: rest =>
      next.id = previous.id + 1
      ∧ next.boot = .restart
      ∧ next.Allowed prefixBackend
      ∧ durability.recovers
          (prefixBackend.final previous.execution)
          (prefixBackend.initial next.execution)
      ∧ PhysicalLifecycleTailAllowed prefixBackend durability next rest

def PhysicalLifecycleAllowed
    (prefixBackend : PrefixBackend Op PhysicalState)
    (durability : PhysicalDurabilitySpec prefixBackend)
    : List (PhysicalEpoch prefixBackend) -> Prop
  | [] => False
  | first :: rest =>
      first.boot = .fresh
      ∧ durability.fresh (prefixBackend.initial first.execution)
      ∧ first.Allowed prefixBackend
      ∧ PhysicalLifecycleTailAllowed prefixBackend durability first rest

def PrefixCompletionsAgree
    (prefixBackend : PrefixBackend Op PhysicalState)
    (concrete : prefixBackend.History)
    (logical : LogicalExecutionPrefix spec)
    : Prop :=
  CompletionListsMatch
    (prefixBackend.completions concrete)
    logical.completed

def PrefixRealTimeAgrees
    (prefixBackend : PrefixBackend Op PhysicalState)
    (concrete : prefixBackend.History)
    (logical : LogicalExecutionPrefix spec)
    : Prop :=
  ∀ first second,
    prefixBackend.invocationRealTime concrete first second ->
    ∃ returned invoked,
      returned ∈ logical.terminal.events
      ∧ invoked ∈ logical.terminal.events
      ∧ returned.invocation.id = first
      ∧ invoked.invocation.id = second
      ∧ returned.payload = .returned
      ∧ invoked.payload = .invoked
      ∧ returned.id < invoked.id

def EpochRefines
    (backend : Backend Op)
    (prefixBackend : PrefixBackend Op backend.PhysicalState)
    (compiler : Compiler spec Op)
    (representation : Representation spec backend)
    (concrete : PhysicalEpoch prefixBackend)
    (logical : LogicalEpoch spec)
    : Prop :=
  concrete.id = logical.id
  ∧ concrete.boot = logical.boot
  ∧ concrete.termination = logical.termination
  ∧ prefixBackend.invocations concrete.execution =
      compiler.compileInvocations logical.execution.invocations
  ∧ representation.relates
      (prefixBackend.initial concrete.execution)
      logical.execution.initial
  ∧ representation.relates
      (prefixBackend.final concrete.execution)
      logical.execution.finalState
  ∧ PrefixCompletionsAgree prefixBackend concrete.execution logical.execution
  ∧ PrefixRealTimeAgrees prefixBackend concrete.execution logical.execution

def LifecycleListsRefine
    (backend : Backend Op)
    (prefixBackend : PrefixBackend Op backend.PhysicalState)
    (compiler : Compiler spec Op)
    (representation : Representation spec backend) :
    List (PhysicalEpoch prefixBackend) ->
    List (LogicalEpoch spec) ->
    Prop
  | [], [] => True
  | concrete :: concreteRest, logical :: logicalRest =>
      EpochRefines backend prefixBackend compiler representation concrete logical
      ∧ LifecycleListsRefine backend prefixBackend compiler representation
          concreteRest logicalRest
  | _, _ => False

def AllPhysicalLifecyclesRefine
    (backend : Backend Op)
    (prefixBackend : PrefixBackend Op backend.PhysicalState)
    (physicalDurability : PhysicalDurabilitySpec prefixBackend)
    (compiler : Compiler spec Op)
    (representation : Representation spec backend)
    (logicalDurability : DurabilitySpec spec.State)
    : Prop :=
  ∀ concrete,
    PhysicalLifecycleAllowed prefixBackend physicalDurability concrete ->
    ∃ logical,
      LogicalLifecycleAllowed logicalDurability logical
      ∧ LifecycleListsRefine backend prefixBackend compiler representation
          concrete logical

structure DurabilityCertificate
    (backend : Backend Op)
    (prefixBackend : PrefixBackend Op backend.PhysicalState)
    (physicalDurability : PhysicalDurabilitySpec prefixBackend)
    (compiler : Compiler spec Op)
    (representation : Representation spec backend)
    (logicalDurability : DurabilitySpec spec.State) : Prop where
  lifecycleRefinement :
    AllPhysicalLifecyclesRefine backend prefixBackend physicalDurability
      compiler representation logicalDurability

theorem all_physical_lifecycles_refine
    (certificate :
      DurabilityCertificate backend prefixBackend physicalDurability compiler
        representation logicalDurability) :
    AllPhysicalLifecyclesRefine backend prefixBackend physicalDurability
      compiler representation logicalDurability :=
  certificate.lifecycleRefinement

def physicalLifecycleSignature
    (history : List (PhysicalEpoch prefixBackend))
    : List (ProcessEpochId × BootKind × TerminationKind) :=
  history.map fun epoch => (epoch.id, epoch.boot, epoch.termination)

/--
A native runtime recorder must account for actual process boundaries. As with
ordinary runtime observations, this model belongs at the trusted adapter
boundary rather than in an untrusted application implementation.
-/
structure RuntimeLifecycleObservationModel
    (prefixBackend : PrefixBackend Op PhysicalState)
    (durability : PhysicalDurabilitySpec prefixBackend) where
  Observation : Type
  history : Observation -> List (PhysicalEpoch prefixBackend)
  observedSignature :
    Observation -> List (ProcessEpochId × BootKind × TerminationKind)
  signatureRecorded :
    ∀ observation,
      observedSignature observation =
        physicalLifecycleSignature (history observation)
  refines :
    ∀ observation,
      PhysicalLifecycleAllowed prefixBackend durability (history observation)

end PddPersist
