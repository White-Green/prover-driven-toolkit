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

structure FormatMigrationCertificate
    (migration : FormatMigration sourceSpec targetSpec) : Prop where
  physical :
    PddPersist.PhysicalMigrationCertificate migration.physicalMigration

structure FormatMigrationSafetyCertificate
    (migration : FormatMigration sourceSpec targetSpec) : Prop where
  physical :
    PddPersist.PhysicalMigrationSafetyCertificate migration.physicalMigration

structure SharedUpgradeCertificate
    (migration : FormatMigration sourceSpec targetSpec)
    (supports : PddPersist.ReleaseSupportsFormat)
    (plan : PddPersist.SharedStoreUpgradePlan) : Prop where
  physical : FormatMigrationCertificate migration
  rollout :
    PddPersist.SharedStoreUpgradeCertificate
      migration.physicalMigration supports plan

end PddPersistSQLite
