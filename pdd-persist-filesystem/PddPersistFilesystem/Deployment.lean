import PddPersist.Deployment
import PddPersistFilesystem.Upgrade

namespace PddPersistFilesystem

open PddPersist.Deployment

/-- The path is the CLI input. Only the archived migrate-on-open program can be
    admitted; its private lock and publication operations stay inside the frame. -/
def MigrationImplementation.release (impl : MigrationImplementation) : Release where
  Input := Path
  Output := fun _ => OpenResult
  Op := FileEffect
  run path := migrateOnOpen path impl.currentFormat impl.migrate

/-- All processes lose their locks and unpublished stages on recovery. -/
def FileSystemState.recover (world : FileSystemState) : FileSystemState :=
  { files := world.files }

/-- A process crash releases its own locks and stages. Other processes can keep
    running on their original continuations. -/
def FileSystemState.interrupt (world : FileSystemState)
    (lost : PddCore.InvocationId → Bool) : FileSystemState :=
  { files := world.files
    locks := fun path => (world.locks path).filter (fun owner => !(lost owner))
    staged := fun key => if lost key.owner then none else world.staged key
    stagedDurable := fun key => !lost key.owner && world.stagedDurable key }

/-- Every released CLI shares one set of files, invocation-owned locks and
    temporary replacements. Admission and rollout policy belong to the caller. -/
def deploymentModel {Rev Phase : Type} (impl : Rev → MigrationImplementation)
    (version : Rev → PddCore.ReleaseVersion)
    (initial : Phase → FileSystemState → Prop)
    (admit : Phase → Rev → Path → Prop)
    (rollout : Config (fun r => (impl r).release) Phase FileSystemState → Phase → Prop) :
    Model (fun r => (impl r).release) Phase FileSystemState FileEvent where
  initial c := initial c.phase c.world ∧ c.pending = [] ∧ c.nextId = 0
  admit := admit
  effect call _ op := fileProtocolSemantics.step (call.context version) op
  rollout := rollout
  recover before after := after = before.recover
  interrupt config actor after :=
    after = config.world.interrupt (fun id =>
      config.pending.any (fun frame => frame.call.actor == actor && frame.call.id == id))

end PddPersistFilesystem
