import PddPersist.Deployment

namespace PddPersist.Maintenance

open PddCore Deployment

structure Generation where
  lineage : Nat
  number : Nat
deriving DecidableEq

structure SnapshotId where
  generation : Generation
  name : Nat
deriving DecidableEq

inductive Job where
  | save (id : SnapshotId)
  | migrate (generation : Generation) (change : Nat)
  | repair (generation : Generation) (change : Nat)
  | restore (lineage : Nat) (request : Nat)
deriving DecidableEq

structure Image (Data : Type) where
  format : Nat
  data : Data

/-- The definitions referenced by a change or restore request are fixed by its
    release. A restore request always names the same captured snapshot. -/
structure Plan (Data : Type) where
  migrate : Nat → Image Data → Option (Image Data)
  repair : Nat → Image Data → Option Data
  restoreSource : Nat → Nat → Option SnapshotId

/-- The catalog, generation counter and receipts live outside the restored
    image. A backend must implement this atomic boundary before using this model. -/
structure Store (Data : Type) where
  generation : Generation
  image : Image Data
  snapshots : SnapshotId → Option (Image Data) := fun _ => none
  receipts : List Job := []

inductive Error where
  | wrongGeneration
  | wrongLineage
  | unsupportedChange
  | unknownRequest
  | missingSnapshot
deriving DecidableEq

inductive Result where
  | applied
  | alreadyApplied
  | rejected (reason : Error)
deriving DecidableEq

private def prepare (plan : Plan Data) (key : Job) (s : Store Data) :
    Except Error (Store Data) := do
  match key with
  | .save id =>
    unless id.generation = s.generation do throw .wrongGeneration
    return { s with snapshots := fun other => if other = id then some s.image else s.snapshots other }
  | .migrate generation change =>
    unless generation = s.generation do throw .wrongGeneration
    let some image := plan.migrate change s.image | throw .unsupportedChange
    return { s with image }
  | .repair generation change =>
    unless generation = s.generation do throw .wrongGeneration
    let some data := plan.repair change s.image | throw .unsupportedChange
    return { s with image := { s.image with data } }
  | .restore lineage request =>
    unless lineage = s.generation.lineage do throw .wrongLineage
    let some id := plan.restoreSource lineage request | throw .unknownRequest
    unless id.generation.lineage = lineage do throw .wrongLineage
    let some image := s.snapshots id | throw .missingSnapshot
    return { s with generation := { s.generation with number := s.generation.number + 1 }, image }

structure Outcome (Data : Type) where
  result : Result
  world : Store Data
  commits : List Job

/-- Execute one physical transaction under the adapter's atomic publication
    contract. Replaying a successful restore cannot rewind the generation. -/
def execute (plan : Plan Data) (key : Job) (s : Store Data) : Outcome Data :=
  if key ∈ s.receipts then ⟨.alreadyApplied, s, []⟩
  else match prepare plan key s with
    | .error reason => ⟨.rejected reason, s, []⟩
    | .ok next => ⟨.applied, { next with receipts := key :: s.receipts }, [key]⟩

inductive Effect : Type → Type where
  | execute (key : Job) : Effect Result

def archive (_ : Unit) : Release where
  Input := Job
  Output := fun _ => Result
  Op := Effect
  run key := EffectProgram.perform (.execute key)

def oneShot (Data : Type) : OneShot archive Job (Store Data) Job where
  revision := ()
  input := id
  applied key s := decide (key ∈ s.receipts)
  isCommit key event := decide (event = key)

/-- Check the supplied operation against the dispatched request before running
    the transaction. The check concerns only the invocation and is executable. -/
private def dispatch (plan : Plan Data) (entry operation : Job) (s : Store Data) : Outcome Data :=
  if entry = operation then execute plan entry s else ⟨.rejected .unknownRequest, s, []⟩

def model (plan : Plan Data) (root : Generation) (initialImage : Image Data) :
    Model archive Unit (Store Data) Job where
  initial c := c.world = { generation := root, image := initialImage } ∧ c.pending = [] ∧ c.nextId = 0
  admit _ _ _ := True
  effect call _ op before value after events := match op with
    | .execute key =>
      let outcome := dispatch plan call.input key before
      value = outcome.result ∧ after = outcome.world ∧ events = outcome.commits
  failed call _ op before after events := match op with
    | .execute key =>
      (after = before ∧ events = []) ∨
      (after = (dispatch plan call.input key before).world ∧ events = (dispatch plan call.input key before).commits)
  rollout _ _ := False
  recover before after := after = before

/-- A healthy invocation has a complete execution and preserves other pending
    frames. Other interleavings and lost responses remain in the same model. -/
theorem runEntry (plan : Plan Data) (root : Generation) (initialImage : Image Data)
    (c : Config archive Unit (Store Data)) (actor : ActorId) (key : Job) :
    let call : Call archive := ⟨c.nextId, actor, (), key⟩
    let outcome := execute plan key c.world
    Trace (model plan root initialImage) c
      [.admitted call, .performed call outcome.commits, .returned call outcome.result]
      { c with world := outcome.world, nextId := c.nextId + 1 } := by
  dsimp only
  let call : Call archive := ⟨c.nextId, actor, (), key⟩
  let outcome := execute plan key c.world
  apply Trace.cons (Step.admit (m := model plan root initialImage) c actor () key trivial)
  apply Trace.cons (Step.perform (m := model plan root initialImage)
    { c with pending := call.start :: c.pending, nextId := c.nextId + 1 } [] c.pending call
    (.execute key) .pure rfl (value := outcome.result) (after := outcome.world)
    (events := outcome.commits) (by simp [model, dispatch, call, outcome]))
  exact .cons (.finish _ [] c.pending call outcome.result rfl) (.nil _)

private theorem balance (plan : Plan Data) (entry operation counted : Job) (s : Store Data) :
    ((oneShot Data).applied counted s).toNat +
      (dispatch plan entry operation s).commits.countP ((oneShot Data).isCommit counted) =
    ((oneShot Data).applied counted (dispatch plan entry operation s).world).toNat := by
  simp only [dispatch, execute, oneShot]
  split
  · split
    · simp
    · rename_i fresh
      split
      · simp
      · by_cases same : entry = counted
        · subst counted
          simp [fresh]
        · simp [same, Ne.symm same]
  · simp

private theorem attributed (plan : Plan Data) (entry operation counted : Job) (s : Store Data)
    (positive : 0 < (dispatch plan entry operation s).commits.countP ((oneShot Data).isCommit counted)) :
    entry = counted := by
  by_cases different : entry = counted
  · exact different
  simp only [dispatch, execute, oneShot] at positive
  split at positive
  · split at positive
    · simp at positive
    · split at positive <;> simp [different] at positive
  · simp at positive

theorem valid (plan : Plan Data) (root : Generation) (image : Image Data) :
    (oneShot Data).Valid (model plan root image) where
  balance := by
    intro key c obs after _ step
    cases step with
    | perform _ _ _ call op _ _ effect =>
      cases op with
      | execute operation =>
        obtain ⟨_, rfl, rfl⟩ := effect
        exact balance plan call.input operation key _
    | fail _ _ _ call op _ _ failed =>
      cases op with
      | execute operation =>
        rcases failed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [OneShot.commits]
        · exact balance plan call.input operation key _
    | recover _ h => cases h; simp [OneShot.commits]
    | environment _ h | interrupt _ _ h | rollout _ _ h => exact False.elim h
    | admit | finish => simp [OneShot.commits]
  origin := by
    intro key c obs after _ step counted
    cases step with
    | perform _ _ _ call op _ _ effect =>
      cases op with
      | execute operation =>
        obtain ⟨_, rfl, rfl⟩ := effect
        have same := attributed plan call.input operation key c.world counted
        rcases call with ⟨_, _, ⟨⟩, input⟩
        cases same
        rfl
    | fail _ _ _ call op _ _ failed =>
      cases op with
      | execute operation =>
        rcases failed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [OneShot.commits] at counted
        · have same := attributed plan call.input operation key c.world counted
          rcases call with ⟨_, _, ⟨⟩, input⟩
          cases same
          rfl
    | environment _ h => exact False.elim h
    | admit | finish | rollout | recover | interrupt => simp [OneShot.commits] at counted

end PddPersist.Maintenance
