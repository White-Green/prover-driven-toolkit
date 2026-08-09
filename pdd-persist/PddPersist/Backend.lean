import PddCore.Protocol
import PddPersist.History

namespace PddPersist

/--
A persistence backend supplies a global execution relation for its physical
effect vocabulary. The history and scheduler themselves are owned by Core.
-/
structure Backend (Op : Type -> Type) where
  PhysicalState : Type
  History : Type 1
  concurrentRuns :
    List (PddCore.Invocation Op) ->
    PhysicalState ->
    PhysicalState ->
    History ->
    Prop
  completions :
    History -> List (PddCore.CompletedInvocation Op)
  invocationRealTime :
    History -> PddCore.InvocationId -> PddCore.InvocationId -> Prop

def Backend.ofProtocolSemantics
    (semantics : PddCore.ProtocolSemantics Op) : Backend Op where
  PhysicalState := semantics.State
  History := PddCore.ProtocolHistory semantics
  concurrentRuns := fun invocations before after history =>
    history.invocations = invocations
    ∧ history.initial = before
    ∧ history.final = after
    ∧ PddCore.ProtocolConcurrentRuns semantics history
  completions := fun history => history.completed
  invocationRealTime := PddCore.ProtocolInvocationReturnedBeforeInvoked

/-- A type-preserving compiler from logical store operations to backend effects. -/
structure Compiler
    (spec : PddCore.ActionSpec)
    (Op : Type -> Type) where
  compileOperation :
    {result : Type} ->
    StoreEffect spec result ->
    PddCore.EffectProgram Op result

def Compiler.compileProgram
    (compiler : Compiler spec Op)
    (program : StoreM spec alpha) : PddCore.EffectProgram Op alpha :=
  PddCore.EffectProgram.interpret compiler.compileOperation program

def Compiler.compileInvocation
    (compiler : Compiler spec Op)
    (invocation : PddCore.Invocation (StoreEffect spec)) :
    PddCore.Invocation Op :=
  { context := invocation.context
    resultType := invocation.resultType
    program := compiler.compileProgram invocation.program }

def Compiler.compileInvocations
    (compiler : Compiler spec Op)
    (invocations : List (PddCore.Invocation (StoreEffect spec))) :
    List (PddCore.Invocation Op) :=
  invocations.map compiler.compileInvocation

def CompiledConcurrentRuns
    (backend : Backend Op)
    (compiler : Compiler spec Op)
    (invocations : List (PddCore.Invocation (StoreEffect spec)))
    (before after : backend.PhysicalState)
    (history : backend.History) : Prop :=
  backend.concurrentRuns
    (compiler.compileInvocations invocations)
    before after history

end PddPersist
