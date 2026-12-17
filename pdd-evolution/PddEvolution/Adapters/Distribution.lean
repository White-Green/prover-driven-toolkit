import PddEvolution.Controller

namespace PddEvolution.Distribution

/-- An artifact may be available to download, installed at a location, selected
    for the next launch, or pinned by an already-running actor. -/
structure State (Place Actor Artifact : Type) where
  published : Artifact → Bool
  installed : Place → Artifact → Bool
  selected : Place → Option Artifact
  running : Actor → Option (Place × Artifact)

variable {P A R : Type} [DecidableEq P] [DecidableEq A] [DecidableEq R]

def empty : State P A R :=
  ⟨fun _ => false, fun _ _ => false, fun _ => none, fun _ => none⟩

inductive Command (P R : Type) where
  | publish (release : R)
  | install (place : P) (release : R)
  | activate (place : P) (release : R)
  | withdraw (place : P) (release : R)
deriving DecidableEq

/-- Choosing the release for future launches preserves the code references of
    already-running tabs, clients, and workers. Removing a cached artifact at
    one location cannot remove another user's offline copy. -/
def apply (s : State P A R) : Command P R → Option (State P A R)
  | .publish r => some {s with published := fun v => v == r || s.published v}
  | .install p r =>
    if s.published r then
      some {s with installed := fun site v => (site == p && v == r) || s.installed site v}
    else none
  | .activate p r =>
    if s.installed p r then some {s with selected := fun site => if site = p then some r else s.selected site}
    else none
  | .withdraw p r =>
    some {s with
      installed := fun site v => (site != p || v != r) && s.installed site v
      selected := fun site => if site = p ∧ s.selected p = some r then none else s.selected site}

def launch (s : State P A R) (p : P) (actor : A) : Option (State P A R) := do
  guard (s.running actor).isNone
  let r ← s.selected p
  guard (s.installed p r)
  return {s with running := fun a => if a = actor then some (p,r) else s.running a}

def stop (s : State P A R) (actor : A) : State P A R :=
  {s with running := fun a => if a = actor then none else s.running a}

omit [DecidableEq A] in
theorem runningUnchanged {s t : State P A R} (cmd : Command P R) (ok : apply s cmd = some t) :
    t.running = s.running := by
  cases cmd <;> simp only [apply] at ok
  all_goals first | (split at ok <;> cases ok <;> rfl) | (cases ok; rfl)

inductive Effect (P A R : Type) : Type → Type where
  | command (cmd : Command P R) : Effect P A R Bool
  | selected (whereAt : P) : Effect P A R (Option R)
  | running (actor : A) : Effect P A R (Option (P × R))

inductive Event (P A R : Type) where
  | command (cmd : Command P R) (accepted : Bool)
  | launched (place : P) (actor : A) (revision : R)
  | stopped (actor : A)

/-- The operator can publish an artifact globally. Changing a location's
    installation or selection requires control of that location. -/
def handler (managed : P → Prop) [DecidablePred managed] :
    ObservedHandler (Effect P A R) (State P A R) (Event P A R) :=
  fun op s => match op with
    | .command cmd =>
      let allowed := match cmd with
        | .publish _ => true
        | .install p _ | .activate p _ | .withdraw p _ => decide (managed p)
      match (if allowed then apply s cmd else none) with
      | none => (false, [.command cmd false], s)
      | some t => (true, [.command cmd true], t)
    | .selected p => (s.selected p, [], s)
    | .running a => (s.running a, [], s)

/-- The customer may install or activate a previously published binary at a
    location they control. Launch/termination remain possible during rollout.
    The caller supplies its own application traffic and actor cache state. -/
inductive External (userControls : P → Prop) :
    State P A R → List (Event P A R) → Signal → State P A R → Prop where
  | install (allowed : userControls p) (done_ : apply s (.install p r) = some t) :
      External userControls s [.command (.install p r) true] .preserve t
  | activate (allowed : userControls p) (done_ : apply s (.activate p r) = some t) :
      External userControls s [.command (.activate p r) true] .preserve t
  | launch (started : launch s p a = some t) (code : s.selected p = some r) :
      External userControls s [.launched p a r] .preserve t
  | stop (s : State P A R) (a : A) : External userControls s [.stopped a] .preserve (stop s a)

def platform (initial : State P A R → Prop) (managed userControls : P → Prop) [DecidablePred managed]
    (traffic : State P A R → List (Event P A R) → State P A R → Prop) :
    Platform (Effect P A R) (State P A R) (Event P A R) where
  initial := initial
  application := traffic
  environment := External userControls
  perform op s result events t := handler managed op s = (result, events, t)

theorem handlerAgrees (initial : State P A R → Prop) (managed userControls : P → Prop)
    [DecidablePred managed] (traffic : State P A R → List (Event P A R) → State P A R → Prop) :
    ObservedHandler.agrees (handler managed) (platform initial managed userControls traffic) :=
  fun _ _ => rfl

end PddEvolution.Distribution
