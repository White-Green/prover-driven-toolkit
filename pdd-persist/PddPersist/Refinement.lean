import PddPersist.Backend

namespace PddPersist

structure Representation
    (spec : PddCore.ActionSpec)
    (backend : Backend Op) where
  relates : backend.PhysicalState -> spec.State -> Prop

structure InitialStates
    (spec : PddCore.ActionSpec)
    (backend : Backend Op) where
  logical : spec.State -> Prop
  physical : backend.PhysicalState -> Prop

structure Invariants
    (spec : PddCore.ActionSpec)
    (backend : Backend Op) where
  logical : spec.State -> Prop := fun _ => True
  physical : backend.PhysicalState -> Prop := fun _ => True

/--
Concrete and logical completions represent the same externally visible return.
`HEq` compares dependent result values after the invocation result types have
been refined by the compiler.
-/
def CompletionMatches
    (concrete : PddCore.CompletedInvocation Op)
    (logical : PddCore.CompletedInvocation (StoreEffect spec))
    : Prop :=
  concrete.invocation.context = logical.invocation.context
  ∧ HEq concrete.result logical.result

def CompletionListsMatch :
    List (PddCore.CompletedInvocation Op) ->
    List (PddCore.CompletedInvocation (StoreEffect spec)) ->
    Prop
  | [], [] => True
  | concrete :: concreteRest, logical :: logicalRest =>
      CompletionMatches concrete logical
      ∧ CompletionListsMatch concreteRest logicalRest
  | _, _ => False

/--
Completion order and values are externally observable. Internal backend events
are deliberately absent: extra reads, transactions, caches, and other
representation-preserving work may stutter at the logical level.
-/
def CompletionsAgree
    (backend : Backend Op)
    (concrete : backend.History)
    (logical : LogicalHistory spec)
    : Prop :=
  CompletionListsMatch
    (backend.completions concrete)
    logical.completed

def InvocationRealTimeAgrees
    (backend : Backend Op)
    (concrete : backend.History)
    (logical : LogicalHistory spec)
    : Prop :=
  ∀ first second,
    backend.invocationRealTime concrete first second ->
    PddCore.ProtocolInvocationReturnedBeforeInvoked logical first second

/--
The fixed observable projection from a backend history to a logical history.
Applications prove this predicate; they cannot replace it with a weaker
user-defined history relation.
-/
def ObservableHistoryRefines
    (backend : Backend Op)
    (concrete : backend.History)
    (logical : LogicalHistory spec)
    : Prop :=
  CompletionsAgree backend concrete logical
  ∧ InvocationRealTimeAgrees backend concrete logical

def InitialStatesNonempty
    (initial : InitialStates spec backend)
    : Prop :=
  (∃ logical, initial.logical logical)
  ∧ (∃ physical, initial.physical physical)

def InitialRepresented
    (initial : InitialStates spec backend)
    (representation : Representation spec backend)
    : Prop :=
  ∀ physical,
    initial.physical physical ->
    ∃ logical,
      initial.logical logical
      ∧ representation.relates physical logical

def RepresentationUnambiguous
    (representation : Representation spec backend)
    : Prop :=
  ∀ physical left right,
    representation.relates physical left ->
    representation.relates physical right ->
    left = right

def ReachablePhysical
    (backend : Backend Op)
    (compiler : Compiler spec Op)
    (initial : InitialStates spec backend)
    (physical : backend.PhysicalState)
    : Prop :=
  ∃ invocations before history,
    initial.physical before
    ∧ CompiledConcurrentRuns backend compiler invocations
        before physical history

def ReachableCoverage
    (backend : Backend Op)
    (compiler : Compiler spec Op)
    (initial : InitialStates spec backend)
    (representation : Representation spec backend)
    : Prop :=
  ∀ physical,
    ReachablePhysical backend compiler initial physical ->
    ∃ logical, representation.relates physical logical

def CompiledExecutionsExist
    (backend : Backend Op)
    (compiler : Compiler spec Op)
    (representation : Representation spec backend)
    (invariants : Invariants spec backend)
    : Prop :=
  ∀ invocations physicalBefore,
    (invocations.map fun invocation => invocation.context.id).Nodup ->
    (∃ logicalBefore,
      representation.relates physicalBefore logicalBefore) ->
    invariants.physical physicalBefore ->
    ∃ physicalAfter concreteHistory,
      CompiledConcurrentRuns backend compiler invocations
        physicalBefore physicalAfter concreteHistory

def OneInvocationRefines
    (backend : Backend Op)
    (compiler : Compiler spec Op)
    (representation : Representation spec backend)
    : Prop :=
  ∀ invocation logicalBefore physicalBefore physicalAfter concreteHistory,
    representation.relates physicalBefore logicalBefore ->
    CompiledConcurrentRuns backend compiler [invocation]
      physicalBefore physicalAfter concreteHistory ->
    ∃ logicalHistory,
      logicalHistory.invocations = [invocation]
      ∧ logicalHistory.initial = logicalBefore
      ∧ PddCore.ProtocolConcurrentRuns
        (logicalProtocolSemantics spec) logicalHistory
      ∧ representation.relates physicalAfter logicalHistory.final
      ∧ ObservableHistoryRefines backend concreteHistory logicalHistory

def LogicalInvariantPreserved
    (invariants : Invariants spec backend)
    : Prop :=
  ∀ history,
    PddCore.ProtocolConcurrentRuns
      (logicalProtocolSemantics spec) history ->
    invariants.logical history.initial ->
    invariants.logical history.final

def PhysicalInvariantPreserved
    (backend : Backend Op)
    (compiler : Compiler spec Op)
    (invariants : Invariants spec backend)
    : Prop :=
  ∀ invocations before after history,
    invariants.physical before ->
    CompiledConcurrentRuns backend compiler invocations before after history ->
    invariants.physical after

def InitialInvariantsHold
    (initial : InitialStates spec backend)
    (invariants : Invariants spec backend)
    : Prop :=
  (∀ logical, initial.logical logical -> invariants.logical logical)
  ∧
  (∀ physical, initial.physical physical -> invariants.physical physical)

/--
The end-to-end statement starts from a reviewed physical initial-state predicate.
`representation.relates` is produced in the conclusion; callers cannot assume it.
-/
def AllConcreteExecutionsRefine
    (backend : Backend Op)
    (compiler : Compiler spec Op)
    (initial : InitialStates spec backend)
    (representation : Representation spec backend)
    (allowedLogicalHistory : PersistenceHistoryProperty spec)
    : Prop :=
  ∀ invocations physicalBefore physicalAfter concreteHistory,
    initial.physical physicalBefore ->
    CompiledConcurrentRuns backend compiler invocations
      physicalBefore physicalAfter concreteHistory ->
    ∃ logicalHistory,
      logicalHistory.invocations = invocations
      ∧ initial.logical logicalHistory.initial
      ∧ representation.relates physicalBefore logicalHistory.initial
      ∧ PddCore.ProtocolConcurrentRuns
        (logicalProtocolSemantics spec) logicalHistory
      ∧ allowedLogicalHistory logicalHistory
      ∧ representation.relates physicalAfter logicalHistory.final
      ∧ ObservableHistoryRefines backend concreteHistory logicalHistory

structure RefinementCertificate
    (backend : Backend Op)
    (compiler : Compiler spec Op)
    (initial : InitialStates spec backend)
    (representation : Representation spec backend)
    (invariants : Invariants spec backend)
    (allowedLogicalHistory : PersistenceHistoryProperty spec) where
  initialStatesNonempty :
    InitialStatesNonempty initial
  initialRepresented :
    InitialRepresented initial representation
  initialInvariantsHold :
    InitialInvariantsHold initial invariants
  representationUnambiguous :
    RepresentationUnambiguous representation
  reachableCoverage :
    ReachableCoverage backend compiler initial representation
  compiledExecutionsExist :
    CompiledExecutionsExist backend compiler representation invariants
  operationRefinement :
    OneInvocationRefines backend compiler representation
  logicalInvariantPreserved :
    LogicalInvariantPreserved invariants
  physicalInvariantPreserved :
    PhysicalInvariantPreserved backend compiler invariants
  globalHistoryRefinement :
    AllConcreteExecutionsRefine backend compiler initial representation
      allowedLogicalHistory

/--
A safety-only refinement certificate for fallible concrete backends. It rules
out an incorrect successful execution without claiming that every invocation
must succeed. Connection, codec, capacity, and availability failures remain in
the interpreter's explicit failure channel.
-/
structure SuccessfulRefinementCertificate
    (backend : Backend Op)
    (compiler : Compiler spec Op)
    (initial : InitialStates spec backend)
    (representation : Representation spec backend)
    (allowedLogicalHistory : PersistenceHistoryProperty spec) where
  initialStatesNonempty :
    InitialStatesNonempty initial
  initialRepresented :
    InitialRepresented initial representation
  representationUnambiguous :
    RepresentationUnambiguous representation
  successfulExecutionsRefine :
    AllConcreteExecutionsRefine backend compiler initial representation
      allowedLogicalHistory

theorem all_successful_concrete_executions_refine
    (certificate :
      SuccessfulRefinementCertificate backend compiler initial representation
        allowedLogicalHistory) :
    AllConcreteExecutionsRefine backend compiler initial representation
      allowedLogicalHistory :=
  certificate.successfulExecutionsRefine

theorem all_concrete_executions_refine
    (certificate :
      RefinementCertificate backend compiler initial representation invariants
        allowedLogicalHistory) :
    AllConcreteExecutionsRefine backend compiler initial representation
      allowedLogicalHistory :=
  certificate.globalHistoryRefinement

end PddPersist
