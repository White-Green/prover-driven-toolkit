import PddPersistFilesystem.Deployment
import PddPersist.Evolution
import PddEvolution.Adapters.Distribution

namespace PddPersistFilesystem.Client

open PddCore PddPersist.Deployment PddEvolution.Distribution

/-- A user can keep a local copy and run it alongside older processes.
    A file published by any such process still belongs to the shared store. -/
structure World (Place Rev : Type) where
  fs : FileSystemState
  software : State Place ActorId Rev
  consent : Path → Bool

inductive Event (Place Rev : Type) where
  | file (event : FileEvent)
  | software (event : PddEvolution.Distribution.Event Place ActorId Rev)
  | consent (path : Path) (granted : Bool)
  | denied (path : Path)

def authorized (consent : Path → Bool) : FileEffect α → Prop
  | .publishReplacement path => consent path = true
  | _ => True

variable {Place Rev : Type} [DecidableEq Place] [DecidableEq Rev]

/-- Volatile locks and staged files of a terminated process are released.
    Actor identities cannot be reused until their pending calls are gone. -/
def model (impl : Rev → MigrationImplementation) (version : Rev → ReleaseVersion)
    (initial : World Place Rev → Prop) (userControls : Place → Prop) :
    Model (fun r => (impl r).release) Unit (World Place Rev) (Event Place Rev) where
  initial c := initial c.world ∧ c.pending = [] ∧ c.nextId = 0
  admit _ _ _ := True
  ready c actor rev _ := (∃ place, c.world.software.running actor = some (place,rev)) ∧
    ∀ f ∈ c.pending, f.call.actor ≠ actor
  effect call _ op before answer after events :=
    authorized before.consent op ∧ ∃ emitted,
    FileOperationStep (call.context version) op before.fs answer after.fs emitted ∧
    after = {before with fs := after.fs} ∧ events = emitted.map Event.file
  failed call _ op before after events :=
    ∃ path, (match op with | .publishReplacement p => p = path | _ => False) ∧
      before.consent path = false ∧
      after = {before with fs := before.fs.interrupt (· == call.id)} ∧ events = [.denied path]
  environment before event after := match event with
    | .consent path granted => after = {before with consent := updateAt before.consent path granted}
    | .software ev =>
      (match ev with | .stopped _ => False | _ => True) ∧
      External userControls before.software [ev] .preserve after.software ∧
      after = {before with software := after.software}
    | _ => False
  rollout _ _ := False
  recover before after := after = {before with
    fs := before.fs.recover
    software := {before.software with running := fun _ => none}}
  interrupt c actor after := after = {c.world with
    fs := c.world.fs.interrupt (fun id => c.pending.any (fun f => f.call.actor == actor && f.call.id == id))
    software := PddEvolution.Distribution.stop c.world.software actor}

/-- Consent is checked at publication, even if it was granted at open and
    withdrawn during a flush. Failure discards only the caller's unpublished
    replacement; recovery and retry use the original model of the filesystem. -/
theorem publishRequiresConsent (impl : Rev → MigrationImplementation) (version : Rev → ReleaseVersion)
    (initial : World Place Rev → Prop) (userControls : Place → Prop)
    (call : Call (fun r => (impl r).release)) {path world result next events}
    (published : (model impl version initial userControls).effect call (.publishReplacement path)
      world result next events) : world.consent path = true :=
  published.1

end PddPersistFilesystem.Client
