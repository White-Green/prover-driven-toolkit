import PddEvolution.Controller

namespace PddEvolution

/-- The operation key belongs to a particular deployment journal. Retries and
    changes of updater version keep it. The provider can use (job,key) for
    deduplication when applying non-idempotent external effects. -/
structure Outstanding (Request : Type) where
  key : Nat
  request : Request
deriving DecidableEq

/-- One durable record per update job. Checkpoint and outstanding intent must
    be published atomically by the persistence adapter. -/
structure Journal (Revision Checkpoint Request : Type) where
  revision : Revision
  epoch : Nat := 0
  checkpoint : Checkpoint
  nextKey : Nat := 0
  pending : Option (Outstanding Request) := none
deriving DecidableEq

namespace Journal

variable {R C Q A : Type}

def submit (workerEpoch : Nat) (request : Q) (j : Journal R C Q) : Option (Journal R C Q) :=
  if workerEpoch = j.epoch ∧ j.pending.isNone then
    some {j with nextKey := j.nextKey + 1, pending := some ⟨j.nextKey, request⟩}
  else none

/-- Interpret a response under a particular updater's checkpoint format. -/
abbrev Resume (R C Q A : Type) := R → C → Q → A → Option C

def confirm (resume : Resume R C Q A) (workerEpoch key : Nat) (answer : A)
    (j : Journal R C Q) : Option (Journal R C Q) := do
  guard (workerEpoch = j.epoch)
  let item ← j.pending
  guard (key = item.key)
  let checkpoint ← resume j.revision j.checkpoint item.request answer
  return {j with checkpoint, pending := none}

/-- Only checkpoints in the declared migration domain may be handed off.
    For an already-issued request, every possible old response must be
    interpreted compatibly by the incoming updater, including rejected
    responses. No new external operation is issued by the handoff. -/
structure Transfer (resume : Resume R C Q A) (old new : R) where
  translate : C → Option C
  resumes : ∀ oldState newState, translate oldState = some newState → ∀ request reply,
    match resume old oldState request reply with
    | none => resume new newState request reply = none
    | some successor => ∃ transferred, translate successor = some transferred ∧
        resume new newState request reply = some transferred

def handoff [DecidableEq R] {resume : Resume R C Q A} {old new : R}
    (change : Transfer resume old new) (workerEpoch : Nat) (j : Journal R C Q) :
    Option (Journal R C Q) :=
  if workerEpoch = j.epoch ∧ j.revision = old then
    (change.translate j.checkpoint).map fun checkpoint =>
      {j with revision := new, epoch := j.epoch + 1, checkpoint}
  else none

theorem handedOff [DecidableEq R] {resume : Resume R C Q A} {old new : R}
    {epoch : Nat} {before after : Journal R C Q}
    (change : Transfer resume old new) (moved : handoff change epoch before = some after) :
    epoch = before.epoch ∧ before.revision = old ∧ after.epoch = before.epoch + 1 ∧
    after.revision = new ∧ after.pending = before.pending ∧ after.nextKey = before.nextKey ∧
    change.translate before.checkpoint = some after.checkpoint := by
  by_cases owns : epoch = before.epoch ∧ before.revision = old
  · cases checkpoint : change.translate before.checkpoint with
    | none => simp [handoff, owns, checkpoint] at moved
    | some value =>
      simp [handoff, owns, checkpoint] at moved
      subst after
      exact ⟨owns.1, owns.2, rfl, rfl, rfl, rfl, rfl⟩
  · simp [handoff, owns] at moved

theorem staleWorker [DecidableEq R] {resume : Resume R C Q A} {old new : R}
    {epoch : Nat} {before after : Journal R C Q}
    (change : Transfer resume old new) (moved : handoff change epoch before = some after)
    (request : Q) (key : Nat) (answer : A) :
    submit epoch request after = none ∧ confirm resume epoch key answer after = none := by
  obtain ⟨worker, _, advanced, _⟩ := handedOff change moved
  have stale : epoch ≠ after.epoch := by omega
  simp [submit, confirm, guard, stale]

/-- The new worker can consume the acknowledgement of the original
    outstanding intent. Its resulting checkpoint denotes the same completed
    work; the old request key is never allocated a second time. -/
theorem lateReply [DecidableEq R] {resume : Resume R C Q A} {old new : R}
    {epoch : Nat} {before after : Journal R C Q} (change : Transfer resume old new)
    (moved : handoff change epoch before = some after) (item : Outstanding Q)
    (pending : before.pending = some item)
    (accepted : resume old before.checkpoint item.request answer = some successor) :
    ∃ checkpoint, change.translate successor = some checkpoint ∧
      confirm resume after.epoch item.key answer after =
        some {after with checkpoint, pending := none} := by
  obtain ⟨_, _, _, revision, kept, _, translated⟩ := handedOff change moved
  have compatible := change.resumes _ _ translated item.request answer
  rw [accepted] at compatible
  obtain ⟨checkpoint, converted, result⟩ := compatible
  exact ⟨checkpoint, converted, by simp [confirm, guard, kept, pending, revision, result]⟩

end Journal

/-- Schedule one of any number of versioned controllers against the same
    world and capability semantics. A controller can neither select another
    controller's local state nor edit the scheduler. -/
structure Fleet (Key : Type) (Op : Type → Type) where
  Local : Key → Type
  Exit : Key → Type
  controller : (k : Key) → Controller Op (Local k) (Exit k)

namespace Fleet

variable {K W E : Type} {Op : Type → Type}

structure State (fleet : Fleet K Op) (W : Type) where
  world : W
  workers : (k : K) → Control (fleet.Local k) (fleet.Exit k)

inductive Event (K E : Type) where
  | application (events : List E)
  | external (events : List E)
  | worker (key : K) (events : List E)

private def replacing [DecidableEq K] {V : K → Type} (f : ∀ k, V k) (k : K)
    (v : V k) : ∀ i, V i := fun i => if h : k = i then h ▸ v else f i

/-- The reviewed recovery domain selects which workers lose volatile state.
    Persistent journals and in-flight provider requests reside in W. -/
inductive Step [DecidableEq K] (fleet : Fleet K Op) (host : Platform Op W E)
    (restarts : W → List E → W → K → Bool) :
    State fleet W → Event K E → State fleet W → Prop where
  | application (s : State fleet W) (act : host.application s.world es w) :
      Step fleet host restarts s (.application es) {s with world := w}
  | external (s : State fleet W) (act : host.environment s.world es signal w) :
      Step fleet host restarts s (.external es)
        ⟨w, fun k => if signal = .restart && restarts s.world es w k
           then .running (fleet.controller k).initial else s.workers k⟩
  | worker (s : State fleet W) (k : K) {loc : fleet.Local k}
      {next : Config W (fleet.Local k) (fleet.Exit k)} (enabled : s.workers k = .running loc)
      (act : Instruction.Step host ((fleet.controller k).tick loc) s.world es next) :
      Step fleet host restarts s (.worker k es)
        ⟨next.world, replacing s.workers k next.control⟩
  | interrupted (s : State fleet W) (k : K) {loc : fleet.Local k}
      {α : Type} {op : Op α} {next : α → fleet.Local k}
      (enabled : s.workers k = .running loc) (issued : (fleet.controller k).tick loc = .perform op next)
      (failed : host.interrupted op s.world es w) :
      Step fleet host restarts s (.worker k es)
        ⟨w, replacing s.workers k (.running (fleet.controller k).initial)⟩

def system [DecidableEq K] (fleet : Fleet K Op) (host : Platform Op W E)
    (restarts : W → List E → W → K → Bool) : System (State fleet W) (Event K E) where
  initial s := host.initial s.world ∧ ∀ k, s.workers k = .running (fleet.controller k).initial
  step := Step fleet host restarts

theorem otherWorker [DecidableEq K] {fleet : Fleet K Op} {host : Platform Op W E}
    {a b : State fleet W} {restarts : W → List E → W → K → Bool} {k i : K}
    (turn : Step fleet host restarts a (.worker k es) b) (other : i ≠ k) :
    b.workers i = a.workers i := by
  cases turn with
  | worker | interrupted => simp [replacing, Ne.symm other]

end Fleet
end PddEvolution
