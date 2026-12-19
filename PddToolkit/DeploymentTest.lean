import PddToolkit.Deployment

namespace PddHttp.Rollout.Test
open PddCore PddPersist PddPersist.Deployment.Rolling

inductive Job : Type → Type where
  | change : Job Bool

abbrev releases : Bool → Deployment.Release
  | false => { Input := Nat, Output := fun _ => Nat, Op := Job,
               run := fun n => .pure (n + 1) }
  | true => { Input := Unit, Output := fun _ => Bool, Op := Job,
              run := fun _ => .call .change .pure }

abbrev Machine := Deployment.Config releases Phase Bool
abbrev Source := Deployment.Observation releases Phase Bool
abbrev old : Deployment.Call releases := ⟨7, 4, false, 3⟩
abbrev migrate : Deployment.Call releases := ⟨8, 2, true, ()⟩

def model : Deployment.Model releases Phase Bool Bool where
  initial a := a = ⟨.mixed12, false, [old.start], 8⟩
  admit phase r _ := phase = .migrating ∧ r = true
  effect _ _ _ _ _ _ _ := False
  failed call _ _ before after es := call = migrate ∧ before = false ∧ after = true ∧ es = [true]
  rollout a b := a.phase = .mixed12 ∧ b = .migrating
  recover := Eq

def view : View releases Phase Bool Bool Bool where
  version r := r.toNat
  represents s a := s = a.world
  committed _ _ _ := none
  action c before reply after events :=
    (c = migrate ∧ HEq reply true ∧ before = false ∧ after = true ∧ events = [true]) ∨
    (c = old ∧ HEq reply (4 : Nat) ∧ after = before ∧ events = [])

def a : Machine := ⟨.mixed12, false, [old.start], 8⟩
def b : Machine := ⟨.migrating, true, [old.start], 9⟩
def d : Machine := ⟨.migrating, true, [], 9⟩
def trace : List Source := [.deployed .migrating, .admitted migrate, .failed migrate [true]]

theorem actual : Deployment.Trace model a trace b := by
  apply Deployment.Trace.cons (Deployment.Step.rollout (m := model) a .migrating ⟨rfl, rfl⟩)
  apply Deployment.Trace.cons (Deployment.Step.admit (m := model) _ 2 true () ⟨rfl, rfl⟩)
  exact .cons (.fail _ [] [old.start] migrate .change .pure rfl ⟨rfl, rfl, rfl, rfl⟩) (.nil _)

/-- The migration committed despite a lost reply. Its failure did not remove
    a pending request from a different release with a different result type. -/
theorem explain : view.Explains a false trace b true := by
  unfold View.Explains
  refine .invoke 2 1 (⟨true, ()⟩ : Input releases) ?_
  refine .commit [] (view.slots false a) (invoke view.version migrate)
    (result migrate true) (events := [true]) (middle := true) ?_ ?_
  · exact ⟨migrate, true, rfl, rfl, .inl ⟨rfl, HEq.rfl, rfl, rfl, rfl⟩⟩
  exact .fail [] _ _ _ (.stop ⟨rfl, rfl⟩)

example : Deployment.Trace model a (trace ++ [.returned old 4]) d :=
  actual.append (.cons (.finish b [] [] old 4 rfl) (.nil _))

example : view.Explains b true [.returned old 4] d true := by
  apply History.SerialTo.commit [] [] (invoke view.version old) (result old 4)
    (events := []) (middle := true)
  · exact ⟨old, 4, rfl, rfl, .inr ⟨rfl, HEq.rfl, rfl, rfl⟩⟩
  exact .reply [] [] _ _ (.stop ⟨rfl, rfl⟩)

example : ¬view.transaction (invoke view.version old) false (result migrate true) true [true] := by
  rintro ⟨c, value, equal, _, h⟩
  rcases h with ⟨rfl, _⟩ | ⟨_, _, impossible, _⟩
  · have : (7 : Nat) = 8 := congrArg (·.context.id) equal
    contradiction
  contradiction

example (proof : view.Linearizable model) : ∃ s, view.represents s b :=
  proof.represented (actual.reachable (.initial rfl))

end PddHttp.Rollout.Test
