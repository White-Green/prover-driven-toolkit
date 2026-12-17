import PddPersist.Refinement

namespace PddPersist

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
  accepts : StatePred backend.PhysicalState
  representation : Representation spec.State backend.PhysicalState
  invariant : StatePred backend.PhysicalState := fun _ => True

def PhysicalFormat.Represents
    (format : PhysicalFormat Op spec backend)
    (logical : spec.State) : StatePred backend.PhysicalState :=
  fun physical =>
    format.accepts physical
    ∧ format.invariant physical
    ∧ format.representation logical physical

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
    migration.source.Represents logicalBefore physicalBefore ->
    backend.concurrentRuns [migration.invocation]
      physicalBefore physicalAfter history ->
    ∃ logicalAfter,
      migration.target.Represents logicalAfter physicalAfter
      ∧ migration.logicalRelation logicalBefore logicalAfter
      ∧ MigrationCompletionAgrees migration history

def PhysicalMigrationTotal
    (migration : PhysicalMigration Op sourceSpec targetSpec backend) : Prop :=
  ∀ physicalBefore logicalBefore,
    migration.source.Represents logicalBefore physicalBefore ->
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

end PddPersist
