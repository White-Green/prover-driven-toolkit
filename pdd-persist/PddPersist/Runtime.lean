import PddCore.Runtime
import PddPersist.Refinement

namespace PddPersist

/--
A proof-only account of one backend execution. The concrete history is an
existential witness in `Prop`; executable interpreters neither return nor
retain it.
-/
def BackendExecutionWitness
    (backend : Backend Op)
    (invocations : List (PddCore.Invocation Op))
    (before after : backend.PhysicalState)
    (observedCompletions : List (PddCore.CompletedInvocation Op)) : Prop :=
  ∃ history,
    backend.concurrentRuns invocations before after history
    ∧ observedCompletions = backend.completions history

/--
The externally relevant logical explanation of a native execution. Internal
backend events remain hidden; only logical state, completion values/order, and
real-time constraints are exposed.
-/
def RuntimeExecutionRefines
    (backend : Backend Op)
    (compiler : Compiler spec Op)
    (initial : InitialStates spec backend)
    (representation : Representation spec.State backend.PhysicalState)
    (allowedLogicalHistory : PersistenceHistoryProperty spec)
    (logicalInvocations : List (PddCore.Invocation (StoreEffect spec)))
    (before after : backend.PhysicalState)
    (observedCompletions : List (PddCore.CompletedInvocation Op)) : Prop :=
  ∃ concreteHistory logicalHistory,
    backend.concurrentRuns
      (compiler.compileInvocations logicalInvocations)
      before after concreteHistory
    ∧ observedCompletions = backend.completions concreteHistory
    ∧ logicalHistory.invocations = logicalInvocations
    ∧ initial.logical logicalHistory.initial
    ∧ representation logicalHistory.initial before
    ∧ PddCore.ProtocolConcurrentRuns
      (logicalProtocolSemantics spec) logicalHistory
    ∧ allowedLogicalHistory logicalHistory
    ∧ representation logicalHistory.final after
    ∧ ObservableHistoryRefines backend concreteHistory logicalHistory

theorem runtime_execution_refines
    (certificate :
      RefinementCertificate backend compiler initial representation invariants
        allowedLogicalHistory)
    (initialPhysical : initial.physical before)
    (execution :
      BackendExecutionWitness backend
        (compiler.compileInvocations logicalInvocations)
        before after observedCompletions) :
    RuntimeExecutionRefines backend compiler initial representation
      allowedLogicalHistory logicalInvocations before after
      observedCompletions := by
  rcases execution with ⟨history, concreteRuns, completions⟩
  rcases certificate.globalHistoryRefinement
      logicalInvocations before after history initialPhysical concreteRuns with
    ⟨logicalHistory, invocations, logicalInitial, representedBefore,
      logicalRuns, allowed, representedAfter, observable⟩
  exact
    ⟨history, logicalHistory, concreteRuns, completions, invocations,
      logicalInitial, representedBefore, logicalRuns, allowed,
      representedAfter, observable⟩

/--
Execute logical store operations through the same type-preserving compiler used
by the refinement certificate.  A backend failure stops the compiled program
before the logical continuation is entered.
-/
def Compiler.fallibleHandler
    (compiler : Compiler spec Op)
    (handler : PddCore.FallibleEffectHandler Op Failure) :
    PddCore.FallibleEffectHandler (StoreEffect spec) Failure where
  run operation :=
    PddCore.runEffectFallible handler (compiler.compileOperation operation)

end PddPersist
