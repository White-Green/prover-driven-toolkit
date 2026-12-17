import PddEvolution.Contract

namespace PddEvolution

universe u v w x y
variable {A : Type u} {B : Type v} {I : Type w} {J : Type x} {O : Type y}

/-- The adapter interprets every concrete system turn, including failures and
    delayed environment effects. Internal steps may stutter only when they
    produce no public observations. -/
structure Simulation (concrete : System A I) (model : System B J)
    (actualView : I → List O) (modelView : J → List O) where
  related : A → B → Prop
  roots : ∀ a, concrete.initial a → ∃ b, model.initial b ∧ related a b
  advance : ∀ {a b e a'}, related a b → concrete.step a e a' →
    ∃ events b', Prefix model b events b' ∧ related a' b' ∧ events.flatMap modelView = actualView e

variable {concrete : System A I} {model : System B J} {actualView : I → List O} {modelView : J → List O}

theorem Simulation.prefixes (sim : Simulation concrete model actualView modelView)
    (path : Prefix concrete a events a') (related : sim.related a b) :
    ∃ history b', Prefix model b history b' ∧ sim.related a' b' ∧
      history.flatMap modelView = events.flatMap actualView := by
  induction path generalizing b with
  | nil => exact ⟨[], _, .nil _, related, rfl⟩
  | cons step _ ih =>
    obtain ⟨head, mid, first, rel, observed⟩ := sim.advance related step
    obtain ⟨tail, last, rest, finalRel, tailObs⟩ := ih rel
    exact ⟨head ++ tail, last, first.append rest, finalRel, by simp [observed, tailObs]⟩

theorem Simulation.safe (sim : Simulation concrete model actualView modelView)
    (safe : Safety model modelView allowed) : Safety concrete actualView allowed := by
  intro a es a' root path
  obtain ⟨b, init, rel⟩ := sim.roots a root
  obtain ⟨xs,b',mapped,_,obs⟩ := sim.prefixes path rel
  rw [← obs]
  exact safe _ _ _ init mapped

/-- One modeled turn per concrete turn. This stricter adapter can transport
    progress: an infinite concrete stall cannot vanish into zero abstract
    steps, and a finite deadlock must still be a maximal execution. -/
structure TurnMap (concrete : System A I) (model : System B J) where
  state : A → B
  event : I → J
  initial : ∀ a, concrete.initial a → model.initial (state a)
  step : ∀ {a e t}, concrete.step a e t → model.step (state a) (event e) (state t)
  deadEnd : ∀ a, DeadEnd concrete a → DeadEnd model (state a)

namespace TurnMap
variable (f : TurnMap concrete model)

private def pair (p : I × A) : J × B := (f.event p.1, f.state p.2)

private theorem walk (path : Walk concrete a steps) :
    Walk model (f.state a) (steps.map f.pair) := by
  induction path with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (f.step step) ih

private theorem lastState (a : A) (steps : List (I × A)) :
    endState (f.state a) (steps.map f.pair) = f.state (endState a steps) := by
  induction steps generalizing a with
  | nil => rfl
  | cons p _ ih => exact ih p.2

def stream (r : InfiniteRun concrete) : InfiniteRun model :=
  ⟨fun n => f.state (r.state n), fun n => f.event (r.event n), fun n => f.step (r.valid n)⟩

def maximal : MaximalRun concrete a → MaximalRun model (f.state a)
  | .finite steps path ended =>
    .finite (steps.map f.pair) (f.walk path) (f.lastState a steps ▸ f.deadEnd _ ended)
  | .infinite r start => .infinite (f.stream r) (congrArg f.state start)

def policy (p : ProgressPolicy model) : ProgressPolicy concrete where
  assumeStart a := p.assumeStart (f.state a)
  fair r := p.fair (f.stream r)
  target a := p.target (f.state a)
  permittedExit a := p.permittedExit (f.state a)

private theorem fair (p : ProgressPolicy model) (r : MaximalRun concrete a)
    (h : r.fairFor (f.policy p)) : (f.maximal r).fairFor p := by cases r <;> exact h

private theorem occurrence (r : MaximalRun concrete a) (p : B → Prop)
    (h : (f.maximal r).eventually p) : r.eventually (fun s => p (f.state s)) := by
  cases r with
  | infinite => exact h
  | finite steps _ _ =>
    obtain ⟨b, member, hit⟩ := h
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, List.mem_cons_self, hit⟩
    · obtain ⟨_, inPairs, rfl⟩ := List.mem_map.mp member
      obtain ⟨v, inSteps, rfl⟩ := List.mem_map.mp inPairs
      exact ⟨v.2, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,inSteps,rfl⟩), hit⟩

private theorem persists (r : MaximalRun concrete a) (p : B → Prop)
    (h : (f.maximal r).eventuallyAlways p) : r.eventuallyAlways (fun s => p (f.state s)) := by
  cases r with
  | infinite => exact h
  | finite steps _ _ =>
    change p (endState (f.state a) (steps.map f.pair)) at h
    change p (f.state (endState a steps))
    rwa [f.lastState] at h

theorem progress (p : ProgressPolicy model) (proved : Progress model p) :
    Progress concrete (f.policy p) := by
  intro a root approved r allowed
  exact f.occurrence r _ (proved _ (f.initial a root) approved _ (f.fair p r allowed))

theorem stable (p : ProgressPolicy model) (proved : StableProgress model p) :
    StableProgress concrete (f.policy p) := by
  intro a root approved r allowed
  exact (proved _ (f.initial a root) approved _ (f.fair p r allowed)).imp
    (f.persists r _) (f.persists r _)

end TurnMap

end PddEvolution
