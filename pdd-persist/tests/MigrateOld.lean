import PddPersist.Migrate
import PddEvolution.OneShot
import state.A.State

namespace ReleaseHistory.E_old.App
open PddPersist PddEvolution

def increment (n : Nat) (_ : Unit) (m : Nat) := m = n + 1

abbrev Image := AtomicState Nat Nat

-- Every old invocation increments once. The same scheduled executions
-- supply the domain for the atomic update and the compatibility obligations.
def old : Deployment.Epoch where
  Revision := Unit
  releases _ := { Input := Unit, Output := fun _ => Unit, Op := Id, run := fun _ => .call () .pure }
  Phase := Unit
  World := Nat
  Event := Unit
  model := {
    initial := fun c => c = ⟨(), 0, [], 0⟩
    admit := fun _ _ _ => True
    effect := fun _ {_} op before reply after events =>
      reply = op ∧ increment before () after ∧ events = [()]
    rollout := fun _ _ => False
    recover := Eq }
  exit c := c.pending = []
  Storage := Image
  observe := .before

def oldFor (seed : Nat) : Deployment.Epoch :=
  { old with model := { old.model with initial := fun c => c = ⟨(), seed, [], 0⟩ } }

def source (c : old.State) (n : Nat) : Prop := n = c.world

def legacy : Image → Nat
  | .before n | .after n => n

def driver := old.releases ()
abbrev storage := Image
def observe (n : state.A.SurfaceState) (data : Image) := n = legacy data

end ReleaseHistory.E_old.App
