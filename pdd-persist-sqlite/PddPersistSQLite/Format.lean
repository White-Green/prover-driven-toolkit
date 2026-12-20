import PddPersist.Upgrade
import PddPersistSQLite.Service
import PddPersistSQLite.ServiceSemantics

namespace PddPersistSQLite

open SQLiteFormal

def metadataTableName : TableName := "pdd_metadata"
def jobLedgerTableName : TableName := "pdd_applied_jobs"

def snapshotTablePrefix : String := "pdd_snapshot_"
def restoreTableName : TableName := "pdd_restore_receipts"

def reservedApplicationTable (name : TableName) : Bool :=
  let folded := name.toLower
  folded == metadataTableName || folded == jobLedgerTableName ||
    folded == restoreTableName || folded.startsWith snapshotTablePrefix

def metadataSingletonId : Int := 1

def metadataTable : TableSchema :=
  { name := metadataTableName
    columns := [
      { name := "singleton_id", affinity := .integer,
        notNull := true, primaryKey := true },
      { name := "format_version", affinity := .integer, notNull := true }
    ] }

def managedSchema (applicationTables : List TableSchema) : Schema :=
  { tables := metadataTable :: applicationTables }

/-- Register the formats understood by this deployment. Changes to managed
    DDL require an explicit layout. Independently owned tables may coexist. -/
def schemaPolicy (formats : List Service.ManagedFormat) (allowEmpty := true) :
    Service.SchemaPolicy where
  marker := metadataTable
  key := "singleton_id"
  id := metadataSingletonId
  version := "format_version"
  formats := formats
  allowEmpty := allowEmpty

def databaseTableSchemaAt?
    (state : DatabaseState)
    (name : TableName) : Option TableSchema :=
  (state.schema.tables.find? fun table => table.name == name)

def SchemaContains (expected : Schema) (state : DatabaseState) : Prop :=
  ∀ table, table ∈ expected.tables ->
    databaseTableSchemaAt? state table.name = some table

def metadataFormatVersion? (state : DatabaseState) : Option PddPersist.FormatVersion := do
  let table <- state.table? metadataTableName
  let row <- table.rows.find? fun row =>
    match row.cell? "singleton_id" with
    | some (.integer value) => value == metadataSingletonId
    | _ => false
  match row.cell? "format_version" with
  | some (.integer value) => if value < 0 then none else some value.toNat
  | _ => none

structure FormatProfile (spec : PddCore.ActionSpec) where
  version : PddPersist.FormatVersion
  applicationSchema : Schema
  representation : PddPersist.Representation spec.State DatabaseState
  invariant : DatabaseState -> Prop := DatabaseStateWellFormed

def FormatProfile.schema (profile : FormatProfile spec) : Schema :=
  managedSchema profile.applicationSchema.tables

def FormatProfile.accepts
    (profile : FormatProfile spec)
    (state : DatabaseState) : Prop :=
  SchemaContains profile.schema state
  ∧ metadataFormatVersion? state = some profile.version

def FormatProfile.physicalFormat
    (profile : FormatProfile spec) :
    PddPersist.PhysicalFormat Service.Effect spec Service.Backend :=
  { version := profile.version
    accepts := profile.accepts
    representation := profile.representation
    invariant := profile.invariant }

def metadataQuery : SelectStmt :=
  { table := metadataTableName
    projection := ["singleton_id", "format_version"]
    whereExpr := some (.binary .eq
      (.column { column := "singleton_id" })
      (.value (.integer metadataSingletonId))) }

def metadataSelect : BoundStatement :=
  { statement := .select metadataQuery }

def metadataInsert (version : PddPersist.FormatVersion) : BoundStatement :=
  { statement := .insert
      { table := metadataTableName
        values := [
          ("singleton_id", .value (.integer metadataSingletonId)),
          ("format_version", .value (.integer version))
        ] } }

def metadataUpdate (version : PddPersist.FormatVersion) : BoundStatement :=
  { statement := .update
      { table := metadataTableName
        assignments := [
          ("format_version", .value (.integer version))
        ]
        whereExpr := some (.binary .eq
          (.column { column := "singleton_id" })
          (.value (.integer metadataSingletonId))) } }

def createSchemaProgram
    (schema : Schema)
    (operation : PddPersist.FailureOperation := .initialize) :
    Service.TransactionProgram Unit := do
  for table in schema.tables do
    let _ <- Service.TransactionProgram.execute
      { statement := .createTable table } operation
  pure ()

def initializeFormatProgram
    (profile : FormatProfile spec) : Service.TransactionProgram Unit := do
  let _ <- createSchemaProgram profile.schema .initialize
  let result <- Service.TransactionProgram.execute (metadataInsert profile.version)
    .initialize
  match result with
  | .changed 1 => pure ()
  | _ => .abort (Service.TransactionProgram.codecFailure .initialize
      "SQLite metadata initialization did not insert exactly one row")

def decodeMetadataVersion
    (result : StatementResult) : Except PddPersist.Failure PddPersist.FormatVersion :=
  match result with
  | .selected _ [row] =>
      match row.cell? "singleton_id", row.cell? "format_version" with
      | some (.integer singleton), some (.integer version) =>
          if singleton = metadataSingletonId ∧ 0 ≤ version then
            .ok version.toNat
          else
            .error <| Service.TransactionProgram.incompatibleFormat .initialize
              "invalid SQLite persistence metadata values"
      | _, _ =>
          .error <| Service.TransactionProgram.incompatibleFormat .initialize
            "invalid SQLite persistence metadata columns"
  | .selected _ _ =>
      .error <| Service.TransactionProgram.incompatibleFormat .initialize
        "SQLite persistence metadata must contain exactly one row"
  | .failed error => .error <| Service.TransactionProgram.statementFailure .initialize error
  | .changed _ =>
      .error <| Service.TransactionProgram.incompatibleFormat .initialize
        "SQLite metadata query returned a non-row result"

def checkFormatResult
    (supported : List PddPersist.FormatVersion) (result : StatementResult) :
    Service.TransactionProgram PddPersist.FormatVersion :=
  match decodeMetadataVersion result with
  | .error failure => Service.TransactionProgram.throw failure
  | .ok version =>
      if version ∈ supported then
        pure version
      else
        Service.TransactionProgram.throw <|
          Service.TransactionProgram.incompatibleFormat .initialize
            s!"unsupported SQLite persistence format {version}"

def requireFormatProgram
    (supported : List PddPersist.FormatVersion) :
    Service.TransactionProgram PddPersist.FormatVersion := do
  let result <- Service.TransactionProgram.executeRaw metadataSelect
  checkFormatResult supported result

structure Bootstrap
    (spec : PddCore.ActionSpec)
    (profile : FormatProfile spec) where
  logical : spec.State
  program : Service.TransactionProgram Unit := initializeFormatProgram profile
  contract : Service.TransactionContract Unit :=
    { pre := fun state => state.schema.tables = [] ∧ state.tables = []
      post := fun _ _ after _ =>
        profile.accepts after ∧ profile.representation logical after }

abbrev BootstrapCertificate (bootstrap : Bootstrap spec profile) : Prop :=
  Service.TransactionSatisfies bootstrap.program bootstrap.contract

end PddPersistSQLite
