import PddPersist.Deployment
import PddEvolution.Controller
import PddEvolution.History

namespace PddPersist.Deployment

variable {Rev Phase World Event : Type} {rs : Rev → Release}

section Handoff

variable {Rev' Phase' World' : Type} {rs' : Rev' → Release}

/-- A successor may rename a revision in its dispatch table, but it must
    continue running the archived code, input and exact residual program.
    A drained handoff does not require unused code to remain dispatchable. -/
structure Frame.Carried (revision : Rev → Rev' → Prop) (a : Frame rs) (b : Frame rs') : Prop where
  id : a.call.id = b.call.id
  actor : a.call.actor = b.call.actor
  renamed : revision a.call.revision b.call.revision
  release : rs a.call.revision = rs' b.call.revision
  input : HEq a.call.input b.call.input
  continuation : HEq a.remaining b.remaining

inductive PendingCarry (revision : Rev → Rev' → Prop) : List (Frame rs) → List (Frame rs') → Prop where
  | nil : PendingCarry revision [] []
  | cons (frame : Frame.Carried revision a b) (rest : PendingCarry revision xs ys) :
      PendingCarry revision (a :: xs) (b :: ys)

/-- The only application choices at a cut are the physical-world and phase
    interpretations and revision names. Calls and the allocator survive.
    Recovery, cancellation and draining belong to actual deployment steps. -/
structure PhysicalCarry (revision : Rev → Rev' → Prop) (phase : Phase → Phase' → Prop)
    (world : World → World' → Prop) (a : Config rs Phase World) (b : Config rs' Phase' World') :
    Prop where
  phaseMatches : phase a.phase b.phase
  worldMatches : world a.world b.world
  pending : PendingCarry revision a.pending b.pending
  nextId : a.nextId = b.nextId

theorem PendingCarry.refl (xs : List (Frame rs)) : PendingCarry Eq xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩ ih

theorem PhysicalCarry.refl (c : Config rs Phase World) : PhysicalCarry Eq Eq Eq c c :=
  ⟨rfl, rfl, .refl _, rfl⟩

theorem PhysicalCarry.drained {revision : Rev → Rev' → Prop} {phase : Phase → Phase' → Prop}
    {world : World → World' → Prop} {a : Config rs Phase World} {b : Config rs' Phase' World'}
    (carry : PhysicalCarry revision phase world a b) (empty : b.pending = []) :
    a.pending = [] := by
  cases a
  have h := carry.pending
  rw [empty] at h
  cases h
  rfl

/-- Chain one deployment interval, not a fresh boot. The previous event type
    and scheduler may differ from those selected by the successor. -/
def Model.following {PreviousEvent : Type} (m : Model rs' Phase' World' Event)
    (previous : PddEvolution.System (Config rs Phase World) PreviousEvent)
    (cut : Config rs Phase World → Prop)
    (revision : Rev → Rev' → Prop) (phase : Phase → Phase' → Prop)
    (world : World → World' → Prop) :
    PddEvolution.System (Config rs' Phase' World') (Observation rs' Phase' Event) :=
  previous.continueFrom cut (PhysicalCarry revision phase world) (Step m)

end Handoff

/-- The historical machine is kept intact, including its typed call stacks. -/
def Model.system (m : Model rs Phase World Event) :
    PddEvolution.System (Config rs Phase World) (Observation rs Phase Event) where
  initial := m.initial
  step := Step m

variable {m : Model rs Phase World Event}

theorem Trace.toPrefix (trace : Trace m a es b) : PddEvolution.Prefix m.system a es b := by
  induction trace with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step ih

theorem traceOfPrefix (path : PddEvolution.Prefix m.system a es b) : Trace m a es b := by
  induction path with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step ih

theorem reach_iff_evolution : Reach m c ↔ PddEvolution.Reachable m.system c := by
  constructor
  · intro reached
    induction reached with
    | initial h => exact ⟨_, [], h, .nil _⟩
    | next _ step ih => exact ih.next step
  · rintro ⟨_, es, root, path⟩
    exact (traceOfPrefix path).reachable (.initial root)

/-- A sealed execution model, including its earlier hand-offs through
    model.initial. The exit cut closes admissions, not existing calls. -/
structure Epoch where
  Revision : Type
  releases : Revision → Release
  Phase : Type
  World : Type
  Event : Type
  model : Model releases Phase World Event
  exit : Config releases Phase World → Prop
  Storage : Type
  observe : World → Storage

abbrev Epoch.State (e : Epoch) := Config e.releases e.Phase e.World

/-- The only distinguished empty boundary is before the first release. -/
def Epoch.origin : Epoch where
  Revision := Empty
  releases := Empty.elim
  Phase := Unit
  World := Unit
  Event := Empty
  model := {
    initial := fun c => c = ⟨(), (), [], 0⟩
    admit := fun _ r => nomatch r
    effect := fun c => nomatch c.revision
    rollout := fun _ _ => False
    recover := fun _ _ => False }
  exit := fun _ => True
  Storage := Unit
  observe := id

theorem Epoch.origin_eq {c : Epoch.origin.State} (r : Reach Epoch.origin.model c) :
    c = ⟨(), (), [], 0⟩ := by
  induction r with
  | initial h => exact h
  | next _ step ih =>
    cases step with
    | admit _ _ rev => exact Empty.elim rev
    | perform _ _ _ call | fail _ _ _ call | finish _ _ _ call => exact Empty.elim call.revision
    | recover _ h | interrupt _ _ h | environment _ h | rollout _ _ h => exact False.elim h

/-- The application describes how the physical state and admission modes
    are viewed by the next implementation. The framework owns the rest. -/
structure Handoff (old : Epoch) (rs : Rev → Release) (Phase World : Type) where
  revision : old.Revision → Rev → Prop
  phase : old.Phase → Phase → Prop
  world : old.World → World → Prop
  Storage : Type
  observe : World → Storage

namespace Handoff

variable {old : Epoch} (h : Handoff old rs Phase World)

def predecessor (_ : Handoff old rs Phase World) := old

def related : old.State → Config rs Phase World → Prop :=
  PhysicalCarry h.revision h.phase (fun a b =>
    h.world a b ∧ (old = Epoch.origin ∨ HEq (old.observe a) (h.observe b)))

def starts (next : Config rs Phase World) : Prop :=
  ∃ last, Reach old.model last ∧ old.exit last ∧ h.related last next

def Covered : Prop := old.model.system.CoversCut old.exit h.related

/-- An adapter supplies the representation-level handoff. The reviewed
    transition policy independently limits every choice made by that adapter.
    A total relation by itself could admit an unapproved serving epoch. -/
structure Certified (admission : old.State → Config rs Phase World → Prop) : Prop where
  covered : h.Covered
  permitted : ∀ last, Reach old.model last → old.exit last →
    ∀ next, h.related last next → admission last next

theorem Certified.starts {admission : old.State → Config rs Phase World → Prop}
    (cert : h.Certified admission) {next : Config rs Phase World} (start : h.starts next) :
    ∃ last, Reach old.model last ∧ old.exit last ∧ h.related last next ∧ admission last next := by
  obtain ⟨last, reached, ready, link⟩ := start
  exact ⟨last, reached, ready, link, cert.permitted last reached ready next link⟩

theorem cover (proof : h.Covered) (last : old.State)
    (reachable : Reach old.model last) (eligible : old.exit last) :
    ∃ next, h.related last next ∧ h.starts next := by
  obtain ⟨next, rel⟩ := proof last (reach_iff_evolution.mp reachable) eligible
  exact ⟨next, rel, last, reachable, eligible, rel⟩

theorem starts_iff (next : Config rs Phase World) :
    h.starts next ↔ ∃ last, PddEvolution.Reachable old.model.system last ∧
      old.exit last ∧ h.related last next := by
  simp only [starts, reach_iff_evolution]

end Handoff

private def Observation.ordinary : Observation rs Phase Event → Bool
  | .admitted _ | .performed .. | .failed .. | .returned .. => true
  | _ => false

private def Observation.signal (updater : PddCore.ActorId) :
    Observation rs Phase Event → Option PddEvolution.Signal
  | .recovered => some .restart
  | .interrupted actor => some (if actor = updater then .restart else .preserve)
  | .external _ => some .preserve
  | _ => none

/-- Every previously reachable cut, including a cut with in-flight old calls,
    can be the start of an update. A new deployment transition must be issued
    by the controller's interpreter. The old nondeterministic rollout rule is
    used solely to describe the historical baseline. -/
def Model.updatePlatform (m : Model rs Phase World Event) (updater : PddCore.ActorId)
    {Op : Type → Type}
    (perform : {α : Type} → Op α → Config rs Phase World → α →
      List (Observation rs Phase Event) → Config rs Phase World → Prop)
    (interrupted : {α : Type} → Op α → Config rs Phase World →
      List (Observation rs Phase Event) → Config rs Phase World → Prop) :
    PddEvolution.Platform Op (Config rs Phase World) (Observation rs Phase Event) where
  initial := Reach m
  perform := perform
  interrupted := interrupted
  application a es b := ∃ e, e.ordinary = true ∧ Step m a e b ∧ es = [e]
  environment a es signal b := ∃ e, e.signal updater = some signal ∧ Step m a e b ∧ es = [e]

/-- A checked deployment interpreter can implement one operation by several
    historical steps. Preserve their public observations and all pending work. -/
theorem controllerPrefix {Op : Type → Type} {Local Exit : Type}
    {a b : PddEvolution.Config (Config rs Phase World) Local Exit}
    {runOp : {α : Type} → Op α → Config rs Phase World → α →
      List (Observation rs Phase Event) → Config rs Phase World → Prop}
    {lost : {α : Type} → Op α → Config rs Phase World →
      List (Observation rs Phase Event) → Config rs Phase World → Prop}
    (refines : ∀ {α} (op : Op α) {c v es d}, runOp op c v es d → Trace m c es d)
    (lostRefines : ∀ {α} (op : Op α) {c es d}, lost op c es d → Trace m c es d)
    (updater : PddCore.ActorId) (controller : PddEvolution.Controller Op Local Exit)
    (path : PddEvolution.Prefix ((m.updatePlatform updater runOp lost).system controller) a es b) :
    Trace m a.world (es.flatMap PddEvolution.Turn.events) b.world := by
  induction path with
  | nil => exact .nil _
  | cons step _ ih =>
    cases step with
    | application h | environment h =>
      obtain ⟨_, _, action, rfl⟩ := h
      exact .cons action ih
    | controller h =>
      generalize instruction : controller.tick _ = op at h
      cases h with
      | perform observed => exact (refines _ observed).append ih
      | delay | stop => exact ih
    | interrupted _ h => exact (lostRefines _ h).append ih

end PddPersist.Deployment
