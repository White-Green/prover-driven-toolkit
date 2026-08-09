import PddPersist.Durability
import PddPersist.Runtime
import PddPersistSQLite.Upgrade

namespace PddPersistSQLite.RelationalService

open SQLiteFormal

abbrev TableImage := TableName × List Row
abbrev Image := List TableImage

structure Layout (State : Type) where
  version : PddPersist.FormatVersion
  schema : Schema
  initial : State
  encode : State -> Image
  decode : Image -> Except PddPersist.Failure State

def metadataRow (version : PddPersist.FormatVersion) : Row :=
  { cells := [
      ("singleton_id", .integer metadataSingletonId),
      ("format_version", .integer version)
    ] }

def Layout.managedSchema (layout : Layout State) : Schema :=
  PddPersistSQLite.managedSchema layout.schema.tables

def Layout.databaseOf (layout : Layout State) (state : State) : DatabaseState :=
  { schema := layout.managedSchema
    tables :=
      (metadataTableName,
        { schema := metadataTable, rows := [metadataRow layout.version] }) ::
      layout.schema.tables.map fun table =>
        let rows := (layout.encode state).find? (fun image => image.1 == table.name)
        (table.name, { schema := table, rows := rows.map Prod.snd |>.getD [] }) }

def Layout.represents
    (layout : Layout State)
    (database : DatabaseState)
    (state : State) : Prop :=
  database = layout.databaseOf state
  ∧ layout.decode (layout.encode state) = .ok state

def Layout.initialRoundTrips (layout : Layout State) : Prop :=
  layout.decode (layout.encode layout.initial) = .ok layout.initial

structure Layout.CodecLaws (layout : Layout State) : Prop where
  decodeEncode : ∀ state, layout.decode (layout.encode state) = .ok state
  encodeDecode : ∀ image state,
    layout.decode image = .ok state -> layout.encode state = image

theorem Layout.CodecLaws.initialRoundTrips
    (laws : Layout.CodecLaws layout) : Layout.initialRoundTrips layout :=
  laws.decodeEncode layout.initial

def Layout.formatProfile
    (layout : Layout spec.State) : PddPersistSQLite.FormatProfile spec :=
  { version := layout.version
    applicationSchema := layout.schema
    representation := layout.represents }

structure Executor (spec : PddCore.ActionSpec) where
  run : (action : spec.Action) -> spec.State -> spec.Result action × spec.State
  satisfies :
    ∀ action before,
      spec.step action before (run action before).1 (run action before).2

def primaryKeyColumn? (table : TableSchema) : Option ColumnName := do
  let primary <- table.columns.find? (fun column => column.primaryKey)
  if table.columns.any (fun column => column.primaryKey && column.name != primary.name) then
    none
  else
    some primary.name

def rowKey? (primaryKey : ColumnName) (row : Row) : Option Value :=
  row.cell? primaryKey

def valueSame (left right : Value) : Bool :=
  SQLiteFormal.valueEquals left right

def cellsSame : List (ColumnName × Value) -> List (ColumnName × Value) -> Bool
  | [], [] => true
  | (leftName, leftValue) :: leftRest,
      (rightName, rightValue) :: rightRest =>
      leftName == rightName && valueSame leftValue rightValue &&
        cellsSame leftRest rightRest
  | _, _ => false

def rowsSame (left right : Row) : Bool :=
  cellsSame left.cells right.cells

def rowListsSame : List Row -> List Row -> Bool
  | [], [] => true
  | left :: leftRest, right :: rightRest =>
      rowsSame left right && rowListsSame leftRest rightRest
  | _, _ => false

def imagesSame : Image -> Image -> Bool
  | [], [] => true
  | (leftName, leftRows) :: leftRest,
      (rightName, rightRows) :: rightRest =>
      leftName == rightName && rowListsSame leftRows rightRows &&
        imagesSame leftRest rightRest
  | _, _ => false

def findRowByKey?
    (primaryKey : ColumnName)
    (key : Value)
    (rows : List Row) : Option Row :=
  rows.find? fun row =>
    match rowKey? primaryKey row with
    | some candidate => valueSame candidate key
    | none => false

def selectedRows
    (table : TableSchema)
    (result : StatementResult)
    (operation : PddPersist.FailureOperation := .execute) :
    Except PddPersist.Failure (List Row) :=
  let columns := table.columns.map (fun column => column.name)
  match result with
  | .selected actual rows =>
      if actual == columns then
        .ok rows
      else
        .error <| Service.TransactionProgram.codecFailure operation
          s!"SQLite projection mismatch while loading `{table.name}`"
  | .changed _ =>
      .error <| Service.TransactionProgram.codecFailure operation
        s!"SQLite returned a change count while loading `{table.name}`"
  | .failed error =>
      .error <| Service.TransactionProgram.statementFailure operation error

def selectAll (table : TableSchema) : BoundStatement :=
  { statement := .select
      { table := table.name
        projection := table.columns.map (fun column => column.name) } }

def loadImageProgram
    (tables : List TableSchema)
    (operation : PddPersist.FailureOperation := .execute) :
    Service.TransactionProgram Image :=
  match tables with
  | [] => pure []
  | table :: rest => do
      let result <- Service.TransactionProgram.execute (selectAll table) operation
      match selectedRows table result operation with
      | .error failure => .abort failure
      | .ok rows =>
          let tail <- loadImageProgram rest operation
          pure ((table.name, rows) :: tail)

def imageRows (image : Image) (table : TableName) : List Row :=
  (image.find? fun entry => entry.1 == table).map Prod.snd |>.getD []

def wherePrimaryKey (column : ColumnName) (value : Value) : Expr :=
  .binary .eq (.column { column := column }) (.value value)

def requireOneChange
    (table operation : String)
    (result : StatementResult) : Service.TransactionProgram Unit :=
  match result with
  | .changed 1 => pure ()
  | _ => .abort <| Service.TransactionProgram.codecFailure .execute
      s!"SQLite {operation} on `{table}` did not affect exactly one row"

def deleteRow
    (table : TableSchema)
    (primaryKey : ColumnName)
    (key : Value) : Service.TransactionProgram Unit := do
  let result <- Service.TransactionProgram.execute
    { statement := .delete
        { table := table.name
          whereExpr := some (wherePrimaryKey primaryKey key) } }
  requireOneChange table.name "delete" result

def insertRow
    (table : TableSchema)
    (row : Row) : Service.TransactionProgram Unit := do
  let result <- Service.TransactionProgram.execute
    { statement := .insert
        { table := table.name
          values := row.cells.map fun cell => (cell.1, .value cell.2) } }
  requireOneChange table.name "insert" result

def updateRow
    (table : TableSchema)
    (primaryKey : ColumnName)
    (key : Value)
    (row : Row) : Service.TransactionProgram Unit := do
  let assignments := row.cells.filterMap fun cell =>
    if cell.1 == primaryKey then none else some (cell.1, .value cell.2)
  let result <- Service.TransactionProgram.execute
    { statement := .update
        { table := table.name
          assignments := assignments
          whereExpr := some (wherePrimaryKey primaryKey key) } }
  requireOneChange table.name "update" result

def deleteMissingRows
    (table : TableSchema)
    (primaryKey : ColumnName)
    (before after : List Row) : Service.TransactionProgram Unit := do
  for row in before do
    match rowKey? primaryKey row with
    | none =>
        Service.TransactionProgram.throw <|
          Service.TransactionProgram.codecFailure .execute
            s!"row in `{table.name}` has no primary key"
    | some key =>
        if (findRowByKey? primaryKey key after).isNone then
          deleteRow table primaryKey key

def insertOrUpdateRows
    (table : TableSchema)
    (primaryKey : ColumnName)
    (before after : List Row) : Service.TransactionProgram Unit := do
  for row in after do
    match rowKey? primaryKey row with
    | none =>
        Service.TransactionProgram.throw <|
          Service.TransactionProgram.codecFailure .execute
            s!"row in `{table.name}` has no primary key"
    | some key =>
        match findRowByKey? primaryKey key before with
        | none => insertRow table row
        | some old =>
            if !rowsSame old row then
              updateRow table primaryKey key row

def deletePhase
    (tables : List TableSchema)
    (before after : Image) : Service.TransactionProgram Unit := do
  for table in tables.reverse do
    match primaryKeyColumn? table with
    | none =>
        Service.TransactionProgram.throw <|
          Service.TransactionProgram.codecFailure .execute
            s!"table `{table.name}` must have exactly one primary key"
    | some primaryKey =>
        deleteMissingRows table primaryKey
          (imageRows before table.name) (imageRows after table.name)

def writePhase
    (tables : List TableSchema)
    (before after : Image) : Service.TransactionProgram Unit := do
  for table in tables do
    match primaryKeyColumn? table with
    | none =>
        Service.TransactionProgram.throw <|
          Service.TransactionProgram.codecFailure .execute
            s!"table `{table.name}` must have exactly one primary key"
    | some primaryKey =>
        insertOrUpdateRows table primaryKey
          (imageRows before table.name) (imageRows after table.name)

def persistDiffProgram
    (tables : List TableSchema)
    (before after : Image) : Service.TransactionProgram Unit := do
  deletePhase tables before after
  writePhase tables before after

def requireRoundTrip
    [DecidableEq State]
    (layout : Layout State)
    (state : State)
    (operation : PddPersist.FailureOperation) :
    Service.TransactionProgram Unit :=
  match layout.decode (layout.encode state) with
  | .error _ =>
      .abort <| Service.TransactionProgram.codecFailure operation
        "relational layout could not decode its own encoded state"
  | .ok decoded =>
      if decoded = state then pure ()
      else
        .abort <| Service.TransactionProgram.codecFailure operation
          "relational layout encode/decode round trip changed the state"

def loadValidatedStateProgram
    [DecidableEq State]
    (layout : Layout State)
    (operation : PddPersist.FailureOperation) :
    Service.TransactionProgram State := do
  let image <- loadImageProgram layout.schema.tables operation
  let state <-
    match layout.decode image with
    | .ok state => pure state
    | .error failure => .abort { failure with operation := operation }
  if !imagesSame (layout.encode state) image then
    .abort <| Service.TransactionProgram.codecFailure operation
      "relational layout accepted a non-canonical database image"
  requireRoundTrip layout state operation
  pure state

def operationProgram
    [DecidableEq spec.State]
    (layout : Layout spec.State)
    (executor : Executor spec)
    (action : spec.Action) :
    Service.TransactionProgram (spec.Result action) := do
  let _ <- PddPersistSQLite.requireFormatProgram [layout.version]
  let beforeImage <- loadImageProgram layout.schema.tables
  let before <-
    match layout.decode beforeImage with
    | .ok state => pure state
    | .error failure => .abort failure
  if !imagesSame (layout.encode before) beforeImage then
    .abort <| Service.TransactionProgram.codecFailure .execute
      "relational layout accepted a non-canonical database image"
  let outcome := executor.run action before
  let afterImage := layout.encode outcome.2
  match layout.decode afterImage with
  | .error _ =>
      .abort <| Service.TransactionProgram.codecFailure .execute
        "relational layout could not decode its own encoded state"
  | .ok decoded =>
      if decoded = outcome.2 then
        persistDiffProgram layout.schema.tables beforeImage afterImage
        let persisted <- loadValidatedStateProgram layout .execute
        if persisted = outcome.2 then
          pure outcome.1
        else
          .abort <| Service.TransactionProgram.codecFailure .execute
            "persisted operation result did not decode to the expected state"
      else
        .abort <| Service.TransactionProgram.codecFailure .execute
          "relational layout encode/decode round trip changed the state"

def compiler
    [DecidableEq spec.State]
    (layout : Layout spec.State)
    (executor : Executor spec) :
    PddPersist.Compiler spec Service.Effect where
  compileOperation
    | .execute action =>
        Service.transaction .immediate (operationProgram layout executor action)

def initialStates
    (layout : Layout spec.State) :
    PddPersist.InitialStates spec Service.Backend :=
  { logical := fun state => state = layout.initial
    physical := fun database => database = layout.databaseOf layout.initial }

def representation
    (layout : Layout spec.State) :
    PddPersist.Representation spec Service.Backend :=
  { relates := layout.represents }

abbrev prefixBackend :=
  PddPersist.operationPrefixBackend Service.protocolSemantics

def physicalDurability
    {spec : PddCore.ActionSpec}
    (layout : Layout spec.State) :
    PddPersist.PhysicalDurabilitySpec prefixBackend :=
  { DurableView := DatabaseState
    project := id
    fresh := fun database => database = layout.databaseOf layout.initial
    recovers := fun before after => before = after
    recoveryPreserves := by
      intro before after recovered
      exact recovered }

abbrev SuccessfulRefinementCertificate
    [DecidableEq spec.State]
    (layout : Layout spec.State)
    (executor : Executor spec) :=
  PddPersist.SuccessfulRefinementCertificate
    Service.Backend
    (compiler layout executor)
    (initialStates layout)
    (representation layout)
    PddPersist.LogicalHistorySatisfiesSpec

abbrev DurabilityCertificate
    [DecidableEq spec.State]
    (layout : Layout spec.State)
    (executor : Executor spec)
    (logical : PddPersist.DurabilitySpec spec.State) :=
  PddPersist.DurabilityCertificate
    Service.Backend
    prefixBackend
    (physicalDurability layout)
    (compiler layout executor)
    (representation layout)
    logical

def insertImageProgram
    (tables : List TableSchema)
    (image : Image) : Service.TransactionProgram Unit := do
  for table in tables do
    for row in imageRows image table.name do
      insertRow table row

def dropTablesProgram
    (tables : List TableSchema)
    (operation : PddPersist.FailureOperation) :
    Service.TransactionProgram Unit := do
  for table in tables.reverse do
    let _ <- Service.TransactionProgram.execute
      { statement := .dropTable table.name } operation
  pure ()

/--
Pure logical migration plus its source and target relational layouts.  The
runtime program is generated below; applications do not hand-write migration
SQL or update the format marker directly.
-/
structure Migration
    (sourceSpec targetSpec : PddCore.ActionSpec) where
  source : Layout sourceSpec.State
  target : Layout targetSpec.State
  context : PddCore.InvocationMeta
  migrate : sourceSpec.State -> targetSpec.State
  logicalRelation : sourceSpec.State -> targetSpec.State -> Prop

def Migration.program
    [DecidableEq sourceSpec.State]
    [DecidableEq targetSpec.State]
    (migration : Migration sourceSpec targetSpec) :
    Service.TransactionProgram Unit := do
  if migration.source.version = migration.target.version then
    .abort <| Service.TransactionProgram.incompatibleFormat .migrate
      "source and target SQLite formats must have different versions"
  let _ <- PddPersistSQLite.requireFormatProgram [migration.source.version]
  let sourceState <-
    loadValidatedStateProgram migration.source .migrate
  let targetState := migration.migrate sourceState
  requireRoundTrip migration.target targetState .migrate
  dropTablesProgram migration.source.schema.tables .migrate
  let _ <- PddPersistSQLite.createSchemaProgram migration.target.schema .migrate
  insertImageProgram migration.target.schema.tables
    (migration.target.encode targetState)
  let persisted <- loadValidatedStateProgram migration.target .migrate
  if persisted = targetState then pure ()
  else
    .abort <| Service.TransactionProgram.codecFailure .migrate
      "persisted migration target did not decode to the migrated state"
  let updated <- Service.TransactionProgram.execute
    (PddPersistSQLite.metadataUpdate migration.target.version) .migrate
  requireOneChange metadataTableName "format update" updated

def Migration.formatMigration
    [DecidableEq sourceSpec.State]
    [DecidableEq targetSpec.State]
    (migration : Migration sourceSpec targetSpec) :
    PddPersistSQLite.FormatMigration sourceSpec targetSpec :=
  { source := migration.source.formatProfile
    target := migration.target.formatProfile
    context := migration.context
    program := migration.program
    logicalRelation := migration.logicalRelation }

abbrev MigrationSafetyCertificate
    [DecidableEq sourceSpec.State]
    [DecidableEq targetSpec.State]
    (migration : Migration sourceSpec targetSpec) :=
  PddPersistSQLite.FormatMigrationSafetyCertificate migration.formatMigration

def bootstrapProgram
    [DecidableEq State]
    (layout : Layout State) : Service.TransactionProgram Unit := do
  match layout.decode (layout.encode layout.initial) with
  | .error _ =>
      .abort <| Service.TransactionProgram.codecFailure .initialize
        "relational layout could not decode its encoded initial state"
  | .ok decoded =>
      if decoded = layout.initial then pure ()
      else
        .abort <| Service.TransactionProgram.codecFailure .initialize
          "relational layout encode/decode changed the initial state"
  let _ <- PddPersistSQLite.createSchemaProgram layout.managedSchema .initialize
  let metadataResult <- Service.TransactionProgram.execute
    (PddPersistSQLite.metadataInsert layout.version) .initialize
  requireOneChange metadataTableName "insert" metadataResult
  insertImageProgram layout.schema.tables (layout.encode layout.initial)
  let persisted <- loadValidatedStateProgram layout .initialize
  if persisted = layout.initial then pure ()
  else
    .abort <| Service.TransactionProgram.codecFailure .initialize
      "persisted initial state did not decode to the expected state"

/--
Fresh databases are initialized; existing databases must already carry the
selected format.  Format-changing programs are composed by the application as
separate certified migration steps rather than hidden in this default.
-/
def prepareCurrentProgram
    [DecidableEq State]
    (layout : Layout State) : Service.TransactionProgram Unit := do
  let metadata <- Service.TransactionProgram.executeRaw PddPersistSQLite.metadataSelect
  match metadata with
  | .failed (.unknownTable table) =>
      if table == metadataTableName then bootstrapProgram layout
      else .abort (Service.TransactionProgram.statementFailure .initialize
        (.unknownTable table))
  | result =>
      match PddPersistSQLite.decodeMetadataVersion result with
      | .ok version =>
          if version == layout.version then
            let _ <- loadValidatedStateProgram layout .initialize
            pure ()
          else .abort (Service.TransactionProgram.incompatibleFormat .initialize
            s!"expected SQLite format {layout.version}, found {version}")
      | .error failure => .abort failure

/--
Single-owner migrate-on-open protocol.  Fresh files receive the target layout;
source files are rebuilt by the generated migration in one exclusive
transaction; current files are decoded and validated before publication.
-/
def prepareMigrationProgram
    [DecidableEq sourceSpec.State]
    [DecidableEq targetSpec.State]
    (migration : Migration sourceSpec targetSpec) :
    Service.TransactionProgram Unit := do
  let metadata <- Service.TransactionProgram.executeRaw
    PddPersistSQLite.metadataSelect
  match metadata with
  | .failed (.unknownTable table) =>
      if table == metadataTableName then bootstrapProgram migration.target
      else .abort (Service.TransactionProgram.statementFailure .initialize
        (.unknownTable table))
  | result =>
      match PddPersistSQLite.decodeMetadataVersion result with
      | .ok version =>
          if version == migration.source.version then
            migration.program
          else if version == migration.target.version then
            let _ <- loadValidatedStateProgram migration.target .initialize
            pure ()
          else
            .abort <| Service.TransactionProgram.incompatibleFormat .initialize
              (s!"unsupported SQLite format {version}; expected " ++
                s!"{migration.source.version} or {migration.target.version}")
      | .error failure => .abort failure

def openResult
    [DecidableEq State]
    (filename : System.FilePath)
    (config : Service.Config)
    (layout : Layout State)
    (prepare : Service.TransactionProgram Unit := prepareCurrentProgram layout) :
    IO (Except PddPersist.Failure Service.Interpreter) :=
  Service.Interpreter.openPreparedResult filename config prepare .exclusive .initialize

end PddPersistSQLite.RelationalService
