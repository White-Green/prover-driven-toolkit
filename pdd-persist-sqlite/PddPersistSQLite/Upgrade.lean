import PddPersistSQLite.Format

namespace PddPersistSQLite

structure FormatMigration
    (sourceSpec targetSpec : PddCore.ActionSpec) where
  source : FormatProfile sourceSpec
  target : FormatProfile targetSpec
  context : PddCore.InvocationMeta
  program : Service.TransactionProgram Unit
  logicalRelation : sourceSpec.State -> targetSpec.State -> Prop

def FormatMigration.physicalMigration
    (migration : FormatMigration sourceSpec targetSpec) :
    PddPersist.PhysicalMigration Service.Effect
      sourceSpec targetSpec Service.Backend :=
  { source := migration.source.physicalFormat
    target := migration.target.physicalFormat
    context := migration.context
    program := Service.transaction .exclusive migration.program
    logicalRelation := migration.logicalRelation }

abbrev FormatMigrationSafetyCertificate
    (migration : FormatMigration sourceSpec targetSpec) : Prop :=
  PddPersist.PhysicalMigrationSafetyCertificate migration.physicalMigration

end PddPersistSQLite
