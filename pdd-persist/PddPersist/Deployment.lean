import PddCore.Protocol

namespace PddPersist.Deployment

open PddCore

/-- The entry points and code actually shipped in one release. -/
structure Release where
  Input : Type
  Output : Input → Type
  Op : Type → Type
  run : (input : Input) → EffectProgram Op (Output input)

structure Call {Rev : Type} (rs : Rev → Release) where
  id : InvocationId
  actor : ActorId
  revision : Rev
  input : (rs revision).Input

abbrev Call.Output {rs : Rev → Release} (call : Call rs) :=
  (rs call.revision).Output call.input

/-- Supply scheduler-owned identity to existing adapter operation semantics. -/
def Call.context {Rev : Type} {rs : Rev → Release} (call : Call rs)
    (version : Rev → ReleaseVersion) (role : InvocationRole := .application) : InvocationMeta :=
  { id := call.id, actor := call.actor, release := version call.revision, role }

structure Frame {Rev : Type} (rs : Rev → Release) where
  call : Call rs
  remaining : EffectProgram (rs call.revision).Op call.Output

def Call.start {rs : Rev → Release} (call : Call rs) : Frame rs :=
  ⟨call, (rs call.revision).run call.input⟩

structure Config {Rev : Type} (rs : Rev → Release) (Phase World : Type) where
  phase : Phase
  world : World
  pending : List (Frame rs) := []
  nextId : InvocationId := 0

/-- All releases interpret their effects in the same physical world. Recovery
    of a single actor may drop only that actor's continuations. -/
structure Model {Rev : Type} (rs : Rev → Release) (Phase World Event : Type) where
  /-- The complete hand-off at a release boundary. A cold boot sets the
      pending list and allocator explicitly. A continuation inherits both. -/
  initial : Config rs Phase World → Prop
  admit : Phase → (r : Rev) → (rs r).Input → Prop
  /-- Runtime admission may also depend on the actor's opened session in this
      configuration. Standalone entry points can use the default. -/
  ready : Config rs Phase World → ActorId → (r : Rev) → (rs r).Input → Prop :=
    fun _ _ _ _ => True
  effect : (call : Call rs) → {α : Type} → (rs call.revision).Op α →
    World → α → World → List Event → Prop
  failed : (call : Call rs) → {α : Type} → (rs call.revision).Op α →
    World → World → List Event → Prop := fun _ _ _ _ _ _ => False
  rollout : Config rs Phase World → Phase → Prop
  recover : World → World → Prop
  interrupt : Config rs Phase World → ActorId → World → Prop := fun _ _ _ => False
  environment : World → Event → World → Prop := fun _ _ _ => False

/-- A trace is a logical witness. Configurations do not store a history. -/
inductive Observation {Rev : Type} (rs : Rev → Release) (Phase Event : Type) where
  | admitted (call : Call rs)
  | performed (call : Call rs) (events : List Event)
  | failed (call : Call rs) (events : List Event)
  | returned (call : Call rs) (value : call.Output)
  | deployed (phase : Phase)
  | recovered
  | interrupted (actor : ActorId)
  | external (event : Event)

variable {Rev Phase World Event : Type} {rs : Rev → Release}

/-- Prefix semantics. An admission can construct only the entry stored in the
    archive. A rollout changes the admission policy and keeps outstanding work. -/
inductive Step (m : Model rs Phase World Event) :
    Config rs Phase World → Observation rs Phase Event → Config rs Phase World → Prop where
  | admit (c : Config rs Phase World) (actor : ActorId) (r : Rev) (i : (rs r).Input)
      (enabled : m.admit c.phase r i) (ready : m.ready c actor r i := by trivial) :
      Step m c (.admitted ⟨c.nextId, actor, r, i⟩)
        { c with pending := (Call.start ⟨c.nextId, actor, r, i⟩) :: c.pending,
                 nextId := c.nextId + 1 }
  | perform (c : Config rs Phase World) (left right : List (Frame rs)) (call : Call rs)
      (op : (rs call.revision).Op α)
      (next : α → EffectProgram (rs call.revision).Op call.Output)
      (scheduled : c.pending = left ++ ⟨call, .call op next⟩ :: right)
      (effect : m.effect call op c.world value after events) :
      Step m c (.performed call events)
        { c with world := after, pending := left ++ ⟨call, next value⟩ :: right }
  | fail (c : Config rs Phase World) (left right : List (Frame rs)) (call : Call rs)
      (op : (rs call.revision).Op α)
      (next : α → EffectProgram (rs call.revision).Op call.Output)
      (scheduled : c.pending = left ++ ⟨call, .call op next⟩ :: right)
      (failure : m.failed call op c.world after events) :
      Step m c (.failed call events) { c with world := after, pending := left ++ right }
  | finish (c : Config rs Phase World) (left right : List (Frame rs)) (call : Call rs)
      (value : call.Output)
      (scheduled : c.pending = left ++ ⟨call, .pure value⟩ :: right) :
      Step m c (.returned call value) { c with pending := left ++ right }
  | rollout (c : Config rs Phase World) (phase : Phase) (enabled : m.rollout c phase) :
      Step m c (.deployed phase) { c with phase }
  | recover (c : Config rs Phase World) (recovery : m.recover c.world after) :
      Step m c .recovered { c with world := after, pending := [] }
  | interrupt (c : Config rs Phase World) (actor : ActorId)
      (recovery : m.interrupt c actor after) :
      Step m c (.interrupted actor)
        { c with world := after, pending := c.pending.filter (·.call.actor != actor) }
  | environment (c : Config rs Phase World) (change : m.environment c.world event after) :
      Step m c (.external event) { c with world := after }

variable {m : Model rs Phase World Event}

inductive Reach (m : Model rs Phase World Event) : Config rs Phase World → Prop where
  | initial (h : m.initial start) : Reach m start
  | next (previous : Reach m before) (step : Step m before obs after) : Reach m after

theorem Reach.invariant {P : Config rs Phase World → Prop}
    (initial : ∀ c, m.initial c → P c)
    (preserve : ∀ {before obs after}, Reach m before → P before → Step m before obs after → P after)
    (reachable : Reach m c) : P c := by
  induction reachable with
  | initial h => exact initial _ h
  | next previous step ih => exact preserve previous ih step

inductive Trace (m : Model rs Phase World Event) :
    Config rs Phase World → List (Observation rs Phase Event) → Config rs Phase World → Prop where
  | nil (c) : Trace m c [] c
  | cons (step : Step m a obs b) (tail : Trace m b rest c) : Trace m a (obs :: rest) c

theorem Trace.append (first : Trace m a xs b) (second : Trace m b ys c) :
    Trace m a (xs ++ ys) c := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

theorem Trace.reachable (trace : Trace m a xs b) (initial : Reach m a) : Reach m b := by
  induction trace with
  | nil => exact initial
  | cons step _ ih => exact ih (.next initial step)

/-- Extend a release graph, or interpret an archived graph in a newer one.
    Each old prefix must still have an execution in the new configuration. -/
theorem Reach.simulate {Rev' Phase' World' Event' : Type} {rs' : Rev' → Release}
    {newModel : Model rs' Phase' World' Event'}
    (embed : Config rs Phase World → Config rs' Phase' World')
    (root : ∀ c, m.initial c → Reach newModel (embed c))
    (advance : ∀ {a obs b}, Reach m a → Step m a obs b →
      ∃ xs, Trace newModel (embed a) xs (embed b))
    (old : Reach m c) : Reach newModel (embed c) := by
  induction old with
  | initial h => exact root _ h
  | next reachable step ih =>
    obtain ⟨_, trace⟩ := advance reachable step
    exact trace.reachable ih

/-- Project a deployment reachability proof to the predicates used by a store
    reader. A mixed-release update itself should keep the full configuration. -/
def ReachableWorld (m : Model rs Phase World Event) (phase : Phase) (world : World) : Prop :=
  ∃ c, Reach m c ∧ c.phase = phase ∧ c.world = world

/-- A job key identifies a store lineage/generation and a deployment request as
    appropriate. The library defines the concrete durable marker and commit event. -/
structure OneShot {Rev : Type} (rs : Rev → Release) (Key World Event : Type) where
  revision : Rev
  input : Key → (rs revision).Input
  applied : Key → World → Bool
  isCommit : Key → Event → Bool

namespace OneShot

variable {Key : Type} (job : OneShot rs Key World Event)

/-- An observable commit count includes environment events, so an external write
    cannot be silently attributed to an archived job. -/
def commits (key : Key) : Observation rs Phase Event → Nat
  | .performed _ events | .failed _ events => events.countP (job.isCommit key)
  | .external event => if job.isCommit key event then 1 else 0
  | _ => 0

def fromEntry (key : Key) : Observation rs Phase Event → Prop
  | .performed call _ | .failed call _ =>
    (⟨call.revision, call.input⟩ : (r : Rev) × (rs r).Input) = ⟨job.revision, job.input key⟩
  | _ => False

/-- Both laws are proved about the actual store steps. For a restore which
    creates a new generation use a new key and retain the old generation's
    marker in the logical world, or certify the trace within one generation. -/
structure Valid (m : Model rs Phase World Event) : Prop where
  balance : ∀ key {before obs after}, Reach m before → Step m before obs after →
    (job.applied key before.world).toNat + job.commits key obs = (job.applied key after.world).toNat
  origin : ∀ key {before obs after}, Reach m before → Step m before obs after →
    0 < job.commits key obs → job.fromEntry key obs

def commitCount (key : Key) (trace : List (Observation rs Phase Event)) : Nat :=
  (trace.map (job.commits key)).sum

theorem Valid.traceBalance (valid : job.Valid m) (key : Key)
    (trace : Trace m a xs b) (reachable : Reach m a) :
    (job.applied key a.world).toNat + job.commitCount key xs = (job.applied key b.world).toNat := by
  induction trace with
  | nil => simp [commitCount]
  | cons step _ ih =>
    have first := valid.balance key reachable step
    have tail := ih (.next reachable step)
    simp only [commitCount, List.map_cons, List.sum_cons] at *
    omega

theorem Valid.atMostOnce (valid : job.Valid m) (key : Key)
    (trace : Trace m a xs b) (reachable : Reach m a) : job.commitCount key xs ≤ 1 := by
  have balance := valid.traceBalance job key trace reachable
  cases ending : job.applied key b.world <;> simp [ending] at balance <;> omega

theorem Valid.exactlyOnce (valid : job.Valid m) (key : Key)
    (trace : Trace m a xs b) (reachable : Reach m a)
    (fresh : job.applied key a.world = false) (complete : job.applied key b.world = true) :
    job.commitCount key xs = 1 := by
  simpa [fresh, complete] using valid.traceBalance job key trace reachable

end OneShot

/-- A release proof holds in every model of the joint library contracts. The
    separate witness prevents contradictory contracts from proving arbitrary claims. -/
structure Certificate {M : Type u} (Laws Claim : M → Prop) : Prop where
  jointModel : ∃ model, Laws model
  valid : ∀ model, Laws model → Claim model

theorem Certificate.realized {M : Type u} {Laws Claim : M → Prop}
    (certificate : Certificate Laws Claim) : ∃ model, Laws model ∧ Claim model := by
  obtain ⟨model, laws⟩ := certificate.jointModel
  exact ⟨model, laws, certificate.valid model laws⟩

end PddPersist.Deployment
