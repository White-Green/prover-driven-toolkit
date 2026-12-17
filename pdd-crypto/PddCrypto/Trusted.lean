import PddCrypto.ServiceSemantics
import PddCrypto.RuntimeSecurity

namespace PddCrypto.Trusted

open PddCrypto.Service

/-- An interpretation may restrict nondeterministic results of the formal provider. -/
structure Model where
  step : {α : Type} → Effect α → Nat → α → Nat → List Event → Prop

structure Laws (m : Model) : Prop where
  sound : ∀ {α} {op : Effect α} {s a t es}, m.step op s a t es → OperationStep op s a t es
  progress : ∀ {α} {op : Effect α} {s}, (∃ a t es, OperationStep op s a t es) →
    ∃ a t es, m.step op s a t es

def reference : Model := ⟨OperationStep⟩

theorem reference_laws : Laws reference := ⟨id, id⟩

abbrev NativeWorld := Void IO.RealWorld

/-- Correspondence with the installed host is an explicit boundary of a native claim. -/
def Realizes (m : Model) : Prop :=
  ∀ (i : Interpreter) {α} (op : Effect α) (world : NativeWorld) (before : Nat)
    (observed : α) (afterWorld : NativeWorld),
    i.fallibleHandler.run op world = EST.Out.ok (Except.ok observed) afterWorld →
    ∃ after events, m.step op before observed after events

theorem native_refines {m : Model} (laws : Laws m) (host : Realizes m) : Realizes reference := by
  intro i α op world before observed afterWorld ran
  obtain ⟨after, events, step⟩ := host i op world before observed afterWorld ran
  exact ⟨after, events, laws.sound step⟩

end PddCrypto.Trusted
