import PddPersist.Refinement

namespace PddPersist

abbrev LogicalVersion := Nat
abbrev FormatVersion := Nat

/--
A physical format is more than a version marker.  It identifies the physical
states accepted at that version and fixes their interpretation as logical
application states.
-/
structure PhysicalFormat
    (Op : Type -> Type)
    (spec : PddCore.ActionSpec)
    (backend : Backend Op) where
  version : FormatVersion
  accepts : backend.PhysicalState -> Prop
  representation : Representation spec backend
  invariant : backend.PhysicalState -> Prop := fun _ => True

def PhysicalFormat.Represents
    (format : PhysicalFormat Op spec backend)
    (physical : backend.PhysicalState)
    (logical : spec.State) : Prop :=
  format.accepts physical
  ∧ format.invariant physical
  ∧ format.representation.relates physical logical

/-- A reified migration invocation.  Its backend events remain in the same
global history as ordinary application invocations. -/
structure PhysicalMigration
    (Op : Type -> Type)
    (sourceSpec targetSpec : PddCore.ActionSpec)
    (backend : Backend Op) where
  source : PhysicalFormat Op sourceSpec backend
  target : PhysicalFormat Op targetSpec backend
  context : PddCore.InvocationMeta
  program : PddCore.EffectProgram Op PUnit
  logicalRelation : sourceSpec.State -> targetSpec.State -> Prop

def PhysicalMigration.invocation
    (migration : PhysicalMigration Op sourceSpec targetSpec backend) :
    PddCore.Invocation Op :=
  { context := migration.context
    resultType := PUnit
    program := migration.program }

def MigrationCompletionAgrees
    (migration : PhysicalMigration Op sourceSpec targetSpec backend)
    (history : backend.History) : Prop :=
  match backend.completions history with
  | [completed] =>
      completed.invocation.context = migration.context
      ∧ HEq completed.result PUnit.unit
  | _ => False

/--
Successful migration is required to establish the target format and to refine
the reviewed logical migration relation.  Merely changing a numeric marker can
never satisfy this predicate unless the target representation also holds.
-/
def PhysicalMigrationRefines
    (migration : PhysicalMigration Op sourceSpec targetSpec backend) : Prop :=
  ∀ physicalBefore logicalBefore physicalAfter history,
    migration.source.Represents physicalBefore logicalBefore ->
    backend.concurrentRuns [migration.invocation]
      physicalBefore physicalAfter history ->
    ∃ logicalAfter,
      migration.target.Represents physicalAfter logicalAfter
      ∧ migration.logicalRelation logicalBefore logicalAfter
      ∧ MigrationCompletionAgrees migration history

def PhysicalMigrationTotal
    (migration : PhysicalMigration Op sourceSpec targetSpec backend) : Prop :=
  ∀ physicalBefore logicalBefore,
    migration.source.Represents physicalBefore logicalBefore ->
    ∃ physicalAfter history,
      backend.concurrentRuns [migration.invocation]
        physicalBefore physicalAfter history

/--
Safety obligations for a migration that may report a classified failure.  A
failed transaction is allowed to leave the source format in place; every
successful execution must establish the target representation and the logical
migration relation.
-/
structure PhysicalMigrationSafetyCertificate
    (migration : PhysicalMigration Op sourceSpec targetSpec backend) : Prop where
  distinctFormats : migration.source.version ≠ migration.target.version
  migratorRole : migration.context.role = .migrator
  sourceRepresentationUnambiguous :
    RepresentationUnambiguous migration.source.representation
  targetRepresentationUnambiguous :
    RepresentationUnambiguous migration.target.representation
  refines : PhysicalMigrationRefines migration

structure PhysicalMigrationCertificate
    (migration : PhysicalMigration Op sourceSpec targetSpec backend) : Prop where
  distinctFormats : migration.source.version ≠ migration.target.version
  migratorRole : migration.context.role = .migrator
  sourceRepresentationUnambiguous :
    RepresentationUnambiguous migration.source.representation
  targetRepresentationUnambiguous :
    RepresentationUnambiguous migration.target.representation
  total : PhysicalMigrationTotal migration
  refines : PhysicalMigrationRefines migration

def PhysicalMigrationCertificate.safety
    (certificate : PhysicalMigrationCertificate migration) :
    PhysicalMigrationSafetyCertificate migration :=
  { distinctFormats := certificate.distinctFormats
    migratorRole := certificate.migratorRole
    sourceRepresentationUnambiguous :=
      certificate.sourceRepresentationUnambiguous
    targetRepresentationUnambiguous :=
      certificate.targetRepresentationUnambiguous
    refines := certificate.refines }

/--
Release support is supplied as a proposition, normally the existence of the
exact refinement and runtime-composition certificates for that release/format
pair.  The rollout model does not accept unverified readable/writable lists.
-/
abbrev ReleaseSupportsFormat := PddCore.ReleaseVersion -> FormatVersion -> Prop

structure SharedStorePhase where
  deployed : List PddCore.ReleaseVersion
  storeFormat : FormatVersion
  migrator : Option PddCore.ReleaseVersion := none
  changedFeatureEnabled : Bool := false
deriving Repr

def MixedFleetCompatible
    (supports : ReleaseSupportsFormat)
    (phase : SharedStorePhase) : Prop :=
  (∀ release, release ∈ phase.deployed ->
    supports release phase.storeFormat)
  ∧
  (∀ migrator, phase.migrator = some migrator ->
    supports migrator phase.storeFormat)

structure SharedStoreUpgradePlan where
  current : SharedStorePhase
  compatibilityRelease : SharedStorePhase
  migrated : SharedStorePhase
  final : SharedStorePhase
  oldFormat : FormatVersion
  newFormat : FormatVersion
deriving Repr

/-- Four-phase shared-store rollout: old, bridge, migrated bridge, final. -/
def StagedSharedStoreUpgradeSafe
    (supports : ReleaseSupportsFormat)
    (plan : SharedStoreUpgradePlan) : Prop :=
  plan.current.storeFormat = plan.oldFormat
  ∧ plan.compatibilityRelease.storeFormat = plan.oldFormat
  ∧ plan.migrated.storeFormat = plan.newFormat
  ∧ plan.final.storeFormat = plan.newFormat
  ∧ plan.oldFormat ≠ plan.newFormat
  ∧ MixedFleetCompatible supports plan.current
  ∧ MixedFleetCompatible supports plan.compatibilityRelease
  ∧ MixedFleetCompatible supports plan.migrated
  ∧ MixedFleetCompatible supports plan.final
  ∧ plan.compatibilityRelease.deployed = plan.migrated.deployed
  ∧ plan.current.migrator = none
  ∧ plan.compatibilityRelease.migrator = none
  ∧ plan.migrated.migrator.isSome
  ∧ plan.final.migrator = none
  ∧ plan.current.changedFeatureEnabled = false
  ∧ plan.compatibilityRelease.changedFeatureEnabled = false
  ∧ plan.migrated.changedFeatureEnabled = false
  ∧ plan.final.changedFeatureEnabled = true

structure SharedStoreUpgradeCertificate
    (migration : PhysicalMigration Op sourceSpec targetSpec backend)
    (supports : ReleaseSupportsFormat)
    (plan : SharedStoreUpgradePlan) : Prop where
  versionsMatch :
    migration.source.version = plan.oldFormat
    ∧ migration.target.version = plan.newFormat
  migration : PhysicalMigrationCertificate migration
  rollout : StagedSharedStoreUpgradeSafe supports plan

inductive OpenDecision where
  | openCurrent
  | migrateThenOpen
  | rejectFutureVersion
  | rejectInvalidState
deriving DecidableEq, Repr

/--
Media with one local owner may migrate while opening under an exclusive lock.
Every interrupted prefix must recover to a state accepted by either the source
or target format; a half-published physical representation is not admissible.
-/
structure MigrateOnOpenObligations
    (PhysicalState MigrationHistory : Type) where
  sourceAccepted : PhysicalState -> Prop
  targetAccepted : PhysicalState -> Prop
  formatOf : PhysicalState -> FormatVersion
  currentFormat : FormatVersion
  decideOpen : PhysicalState -> OpenDecision
  lockHeld : MigrationHistory -> Prop
  atomicPublication : MigrationHistory -> Prop
  crashRecoverable : PhysicalState -> MigrationHistory -> Prop
  migrationRefines : PhysicalState -> PhysicalState -> MigrationHistory -> Prop
  futureVersionRejected :
    ∀ state,
      formatOf state > currentFormat ->
      decideOpen state = .rejectFutureVersion
  invalidStateRejected :
    ∀ state,
      ¬ sourceAccepted state ->
      ¬ targetAccepted state ->
      decideOpen state = .rejectInvalidState
  migrationRequiresLock :
    ∀ before after history,
      decideOpen before = .migrateThenOpen ->
      migrationRefines before after history ->
      lockHeld history
  migrationPublishesAtomically :
    ∀ before after history,
      migrationRefines before after history ->
      atomicPublication history
  everyInterruptedPrefixRecovers :
    ∀ before history,
      crashRecoverable before history

inductive DeploymentStrategy where
  | stagedSharedStore
  | migrateOnOpen
deriving DecidableEq, Repr

end PddPersist
