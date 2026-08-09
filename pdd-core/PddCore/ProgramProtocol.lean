import PddCore.Protocol

namespace PddCore

/-- A typed request whose executable program is fixed by a reviewed Program. -/
structure ProgramInvocation
    {Op : Type -> Type}
    (program : Program (EffectProgram Op)) where
  context : InvocationMeta
  request : program.Request

def ProgramInvocation.toInvocation
    {Op : Type -> Type}
    {program : Program (EffectProgram Op)}
    (invocation : ProgramInvocation program) : Invocation Op :=
  { context := invocation.context
    resultType := program.Response invocation.request
    program := program.run invocation.request }

/--
The public history wrapper closes the raw scheduler over one fixed application
program. A proof about this history cannot inject a different EffectProgram.
-/
structure ProgramProtocolHistory
    {Op : Type -> Type}
    (semantics : ProtocolSemantics Op)
    (program : Program (EffectProgram Op)) where
  invocations : List (ProgramInvocation program)
  raw : ProtocolHistory semantics
  invocationBinding :
    raw.invocations = invocations.map ProgramInvocation.toInvocation

def ProgramProtocolConcurrentRuns
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    {program : Program (EffectProgram Op)}
    (history : ProgramProtocolHistory semantics program) : Prop :=
  ProtocolConcurrentRuns semantics history.raw

/-- A typed completion used by protocol specifications. -/
structure ProgramCompletion
    {Op : Type -> Type}
    (program : Program (EffectProgram Op)) where
  context : InvocationMeta
  request : program.Request
  response : program.Response request
  invokedAt : EventId
  returnedAt : EventId

def ProgramCompletion.BelongsTo
    {Op : Type -> Type}
    {semantics : ProtocolSemantics Op}
    {program : Program (EffectProgram Op)}
    (completion : ProgramCompletion program)
    (history : ProgramProtocolHistory semantics program) : Prop :=
  (∃ envelope,
      envelope ∈ history.raw.events
      ∧ envelope.id = completion.invokedAt
      ∧ envelope.invocation = completion.context
      ∧ envelope.payload = .invoked)
  ∧ (∃ envelope,
      envelope ∈ history.raw.events
      ∧ envelope.id = completion.returnedAt
      ∧ envelope.invocation = completion.context
      ∧ envelope.payload = .returned)
  ∧ (∃ completed,
      completed ∈ history.raw.completed
      ∧ completed.invocation.context = completion.context
      ∧ HEq completed.result completion.response)
  ∧ (∃ invocation,
      invocation ∈ history.invocations
      ∧ invocation.context = completion.context
      ∧ HEq invocation.request completion.request)

def ProgramCompletion.ReturnedBeforeInvoked
    (first second : ProgramCompletion program) : Prop :=
  first.returnedAt < second.invokedAt

def ProgramCompletion.Overlaps
    (first second : ProgramCompletion program) : Prop :=
  first.invokedAt < second.returnedAt
  ∧ second.invokedAt < first.returnedAt

/-- Global properties are checked only against histories of the fixed program. -/
def ProgramSatisfiesHistoryProperty
    {Op : Type -> Type}
    (semantics : ProtocolSemantics Op)
    (program : Program (EffectProgram Op))
    (property : ProgramProtocolHistory semantics program -> Prop) : Prop :=
  forall history,
    ProgramProtocolConcurrentRuns history -> property history

end PddCore
