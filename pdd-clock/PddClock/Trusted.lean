import PddClock.Runtime

namespace PddClock.Trusted

abbrev NativeWorld := Void IO.RealWorld

/-- Abstract UTC reference supplied by the reviewed deployment environment. -/
opaque referenceUnixSeconds : NativeWorld -> Nat

/-- Relation between the mutable package interpreter and its logical state. -/
opaque InterpreterRepresentsState :
  PddClock.Runtime.Interpreter -> NativeWorld -> PddClock.Service.State -> Prop

def ServiceRuntimeRefinesSemantics : Prop :=
  (∀ (config : PddClock.RuntimeConfig) (world : NativeWorld),
    match PddClock.Runtime.Interpreter.open config world with
    | EST.Out.ok interpreter afterWorld =>
        InterpreterRepresentsState interpreter afterWorld
          PddClock.Service.initialState
    | EST.Out.error _ _ => True)
  ∧
  (∀ (interpreter : PddClock.Runtime.Interpreter)
    {result : Type}
    (operation : PddClock.Service.Effect result)
    (world : NativeWorld)
    (before : PddClock.Service.State),
    InterpreterRepresentsState interpreter world before ->
    match interpreter.fallibleHandler.run operation world with
    | EST.Out.ok (Except.ok observed) afterWorld =>
        ∃ after events,
          PddClock.Service.effectSemantics.step
            operation before observed after events
          ∧ InterpreterRepresentsState interpreter afterWorld after
    | EST.Out.ok (Except.error _) _ => True
    | EST.Out.error _ _ => True)

/--
Successful readings are within the configured absolute error of UTC. This is
an operational synchronization assumption, not a fact established by reading
the host clock itself.
-/
def SystemUtcAccuracy (config : PddClock.RuntimeConfig) : Prop :=
  ∀ (interpreter : PddClock.Runtime.Interpreter)
    (world : NativeWorld),
    interpreter.profile = config.profile ->
    match config.assumedMaximumAbsoluteErrorSeconds with
    | none => True
    | some maximumError =>
        match interpreter.fallibleHandler.run .unixSeconds world with
        | EST.Out.ok (Except.ok observed) _ =>
            PddClock.absoluteDifference observed
              (referenceUnixSeconds world) <= maximumError
        | EST.Out.ok (Except.error _) _ => True
        | EST.Out.error _ _ => True

/-- Package-owned mutex/clamping and host timestamp boundary. -/
axiom service_runtime_refines_semantics :
  ServiceRuntimeRefinesSemantics

/-- Explicit deployment assumption for UTC synchronization accuracy. -/
axiom system_utc_accuracy
    (config : PddClock.RuntimeConfig) : SystemUtcAccuracy config

end PddClock.Trusted
