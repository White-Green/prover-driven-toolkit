import PddPersistFilesystem.Deployment
import PddPersistFilesystem.Evolution

namespace PddPersistFilesystem.DeploymentTest

open PddCore PddPersist.Deployment

private def target : Path := "notes"
private def source (bytes : ByteArray) : FileRecord := ⟨1, bytes⟩

private def implementation (newRelease : Bool) : MigrationImplementation :=
  let format := if newRelease then 3 else 2
  { currentFormat := format, migrate := fun record => { record with format } }

private abbrev archive (r : Bool) := (implementation r).release
private abbrev State := Config archive Bool FileSystemState

private def store (bytes : ByteArray) : FileSystemState :=
  { files := updateAt (fun _ => none) target (some (source bytes)) }

private def model (bytes : ByteArray) : Model archive Bool FileSystemState FileEvent :=
  deploymentModel implementation Bool.toNat
    (fun phase world => phase = false ∧ world = store bytes)
    (fun retired revision _ => retired = false ∨ revision = true)
    (fun c retired => c.phase = false ∧ retired = true)

private def firstCall : Call archive := ⟨0, 10, false, target⟩
private def secondCall : Call archive := ⟨1, 11, true, target⟩

private def recovered (bytes : ByteArray) (record : FileRecord) : Prop :=
  ∃ c : State, Reach (model bytes) c ∧ c.phase = true ∧ c.pending = [] ∧
    c.world.locks target = none ∧ c.world.files target = some record

/-- The old process may still publish after its release has retired. The other
    CLI, running in the same interval, receives busy. Both crash cuts run the
    file adapter's real recovery transition with the same source bytes. -/
theorem competingOpenAndCrash (bytes : ByteArray) :
    (∃ a b, Reach (model bytes) a ∧ Step (model bytes) a (.returned secondCall .busy) b) ∧
    recovered bytes (source bytes) ∧
    recovered bytes ((implementation false).migrate (source bytes)) := by
  let boot : State := ⟨false, store bytes, [], 0⟩
  have root : Reach (model bytes) boot := .initial ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have first := Reach.next root (Step.admit _ 10 false target (Or.inl rfl))
  have locked := Reach.next first
    (Step.perform _ [] [] firstCall (.acquireExclusive target) _ rfl
      (FileOperationStep.acquireFree _ _ _ rfl))
  have retired := Reach.next locked (Step.rollout _ true ⟨rfl, rfl⟩)
  have second := Reach.next retired (Step.admit _ 11 true target (Or.inr rfl))
  have busy := Reach.next second
    (Step.perform _ [] [_] secondCall (.acquireExclusive target) _ rfl
      (FileOperationStep.acquireBusy _ _ _ 0 (by simp [updateAt, firstCall, Call.context])))
  have finishBusy {c : State} (_ : Reach (model bytes) c) (other : Frame archive)
      (scheduled : c.pending = [⟨secondCall, .pure .busy⟩, other]) :
      Step (model bytes) c (.returned secondCall .busy) { c with pending := [other] } :=
    .finish c [] [other] secondCall .busy scheduled
  have returned := finishBusy busy _ rfl
  have alone := Reach.next busy returned
  have read := Reach.next alone
    (Step.perform _ [] [] firstCall (.readLocked target) _ rfl
      (FileOperationStep.read _ _ _ (by simp [updateAt])))
  have staged := Reach.next read
    (Step.perform _ [] [] firstCall (.stageReplacement target _) _ rfl
      (FileOperationStep.stage _ _ _ _ (by simp [updateAt])))
  have flushed := Reach.next staged
    (Step.perform _ [] [] firstCall (.flushReplacement target) _ rfl
      (FileOperationStep.flush _ _ ((implementation false).migrate (source bytes)) _ rfl rfl))
  have published := Reach.next flushed
    (Step.perform _ [] [] firstCall (.publishReplacement target) _ rfl
      (FileOperationStep.publish _ _ ((implementation false).migrate (source bytes)) _ rfl rfl rfl))
  exact ⟨⟨_, _, busy, returned⟩,
    ⟨_, .next flushed (.recover _ rfl), rfl, rfl, rfl, rfl⟩,
    ⟨_, .next published (.recover _ rfl), rfl, rfl, rfl, rfl⟩⟩

end PddPersistFilesystem.DeploymentTest

namespace PddPersistFilesystem.DeploymentTest

/-- A user can withdraw consent after a CLI has staged the bytes. A subsequent
    publication from that same in-flight call takes the typed failure path and
    releases its own lock/stages, without changing any file or another worker's
    software selection. -/
example (before : Client.World Unit Bool)
    (old : PddPersist.Deployment.Call (fun r => (implementation r).release)) :
    let backend := Client.model implementation (fun b => if b then 2 else 1)
      (fun _ : Client.World Unit Bool => True) (fun _ => True)
    let denied : Client.World Unit Bool := {before with consent := updateAt before.consent old.input false}
    let released : Client.World Unit Bool := {denied with fs := denied.fs.interrupt (· == old.id)}
    backend.environment before (.consent old.input false) denied ∧
    (∀ v es next, ¬ backend.effect old (.publishReplacement old.input) denied v next es) ∧
    backend.failed old (.publishReplacement old.input) denied released [.denied old.input] ∧
    released.fs.files = before.fs.files := by
  dsimp only
  refine ⟨rfl, ?_, ?_, rfl⟩
  · intro v es next allowed
    have consent := Client.publishRequiresConsent _ _ _ _ old allowed
    simp [updateAt] at consent
  · exact ⟨old.input, rfl, by simp [updateAt], rfl, rfl⟩

end PddPersistFilesystem.DeploymentTest
