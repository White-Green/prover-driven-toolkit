import SQLite.LowLevel
import SQLiteFormal.Transaction

namespace SQLiteFormal

namespace Runtime

inductive JournalMode where
  | delete
  | wal
  | memory
  | off
deriving DecidableEq, Repr

inductive SynchronousMode where
  | off
  | normal
  | full
  | extra
deriving DecidableEq, Repr

private def journalModeSqlKeyword : JournalMode -> String
  | .delete => "DELETE"
  | .wal => "WAL"
  | .memory => "MEMORY"
  | .off => "OFF"

private def synchronousModeSqlKeyword : SynchronousMode -> String
  | .off => "OFF"
  | .normal => "NORMAL"
  | .full => "FULL"
  | .extra => "EXTRA"

structure Config where
  foreignKeys : Bool := true
  journalMode : JournalMode := .wal
  synchronousMode : SynchronousMode := .full
  readUncommitted : Bool := false
  busyTimeoutMs : Int32 := 0
deriving Repr

structure Connection where
  private mk ::
  private db : SQLite

/--
A capability for executing typed statements inside one live SQLite
transaction. Its constructor is private so callers cannot manufacture a
transaction or access the raw SQLite handle.
-/
structure Transaction where
  private mk ::
  private connection : Connection

private def quoteIdentifier (name : String) : String :=
  let escaped := name.toList.map fun c =>
    if c == Char.ofNat 34 then
      "\"\""
    else
      String.singleton c
  "\"" ++ String.join escaped ++ "\""

private def joinComma (parts : List String) : String :=
  String.intercalate ", " parts

private def typeAffinitySqlName : TypeAffinity -> String
  | .integer => "INTEGER"
  | .real => "REAL"
  | .text => "TEXT"
  | .blob => "BLOB"
  | .numeric => "NUMERIC"

private def transactionModeToSQLite : TransactionMode -> SQLite.TransactionMode
  | .deferred => .deferred
  | .immediate => .immediate
  | .exclusive => .exclusive

private def errorMessage : Error -> String
  | .unknownTable table => s!"unknown table {table}"
  | .unknownColumn table column => s!"unknown column {table}.{column}"
  | .constraintViolation message => s!"constraint violation: {message}"
  | .typeMismatch message => s!"type mismatch: {message}"
  | .busy => "sqlite busy"
  | .unsupported message => s!"unsupported sqlite-formal operation: {message}"

private def throwSqliteFormalError (error : Error) : IO α :=
  throw <| IO.userError (errorMessage error)

private def int64ToNat (value : Int64) : Nat :=
  value.toInt.toNat

private def checkedInteger (value : Int) : Except Error Int64 :=
  let native := Int64.ofInt value
  if native.toInt == value then .ok native
  else .error (.typeMismatch "integer is outside the signed 64-bit SQLite range")

private def bindValue (stmt : SQLite.Stmt) (index : Nat) : Value -> IO Unit
  | .null => stmt.bindNull index.toInt32
  | .integer value => do
      match checkedInteger value with
      | .ok native => stmt.bindInt64 index.toInt32 native
      | .error err => throwSqliteFormalError err
  | .real value => stmt.bindFloat index.toInt32 value
  | .text value => do
      if value.contains '\x00' then throwSqliteFormalError (.typeMismatch "NUL in SQLite identifier")
      stmt.bindText index.toInt32 value
  | .blob value => stmt.bindBlob index.toInt32 value

private partial def bindValuesFrom
    (stmt : SQLite.Stmt)
    (index : Nat)
    : List Value -> IO Unit
  | [] => pure ()
  | value :: rest => do
      bindValue stmt index value
      bindValuesFrom stmt (index + 1) rest

private def bindValues (stmt : SQLite.Stmt) (values : List Value) : IO Unit :=
  bindValuesFrom stmt 1 values

private def lookupParameter
    (parameters : List ParameterBinding)
    (name : ParameterName)
    : Option Value :=
  (parameters.find? fun binding => binding.name == name).map (fun binding => binding.value)

private structure RenderedExpr where
  sql : String
  values : List Value

private def paren (sql : String) : String :=
  "(" ++ sql ++ ")"

private def unaryOpSqlName : UnaryOp -> String
  | .not => "NOT"
  | .negate => "-"
  | .isNull => "IS NULL"
  | .isNotNull => "IS NOT NULL"

private def binaryOpSqlName : BinaryOp -> String
  | .eq => "="
  | .ne => "<>"
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .and => "AND"
  | .or => "OR"
  | .like => "LIKE"

private def renderQualifiedColumn (column : QualifiedColumn) : String :=
  match column.table with
  | some table => quoteIdentifier table ++ "." ++ quoteIdentifier column.column
  | none => quoteIdentifier column.column

/-- leansqlite's bindText takes a C string. Use its length-aware BLOB binding
    and recover the TEXT storage class in SQLite for embedded zero bytes. -/
private def boundValue (value : Value) : Except Error RenderedExpr := do
  match value with
  | .integer n => discard <| checkedInteger n
  | .text s =>
      if s.contains '\x00' then
        return { sql := "CAST(? AS TEXT)", values := [.blob s.toUTF8] }
  | _ => pure ()
  return { sql := "?", values := [value] }

private def renderExpr
    (parameters : List ParameterBinding)
    : Expr -> Except Error RenderedExpr
  | .value value => boundValue value
  | .column column => .ok { sql := renderQualifiedColumn column, values := [] }
  | .parameter name =>
      match lookupParameter parameters name with
      | some value => boundValue value
      | none => .error (.unsupported s!"missing parameter binding `{name}`")
  | .unary .isNull expr => do
      let rendered <- renderExpr parameters expr
      .ok { sql := paren (rendered.sql ++ " IS NULL"), values := rendered.values }
  | .unary .isNotNull expr => do
      let rendered <- renderExpr parameters expr
      .ok { sql := paren (rendered.sql ++ " IS NOT NULL"), values := rendered.values }
  | .unary .negate _ =>
      .error (.unsupported "numeric negation is not in the runtime-refined SQLite subset")
  | .unary op expr => do
      let rendered <- renderExpr parameters expr
      .ok { sql := paren (unaryOpSqlName op ++ " " ++ rendered.sql), values := rendered.values }
  | .binary .add _ _ =>
      .error (.unsupported "arithmetic expressions are not in the runtime-refined SQLite subset")
  | .binary .sub _ _ =>
      .error (.unsupported "arithmetic expressions are not in the runtime-refined SQLite subset")
  | .binary .mul _ _ =>
      .error (.unsupported "arithmetic expressions are not in the runtime-refined SQLite subset")
  | .binary .div _ _ =>
      .error (.unsupported "arithmetic expressions are not in the runtime-refined SQLite subset")
  | .binary op left right => do
      let leftRendered <- renderExpr parameters left
      let rightRendered <- renderExpr parameters right
      .ok
        { sql := paren (leftRendered.sql ++ " " ++ binaryOpSqlName op ++ " " ++ rightRendered.sql)
          values := leftRendered.values ++ rightRendered.values }

private structure RenderedStatement where
  sql : String
  values : List Value
  unitShift : Option (TableName × ColumnName × String) := none

private def renderedExprValues (rendered : List RenderedExpr) : List Value :=
  rendered.foldl (fun acc expr => acc ++ expr.values) []

private def renderedAssignmentValues (rendered : List (String × List Value)) : List Value :=
  rendered.foldl (fun acc assignment => acc ++ assignment.snd) []

private def renderWhere
    (parameters : List ParameterBinding)
    : Option Expr -> Except Error (String × List Value)
  | none => .ok ("", [])
  | some expr => do
      let rendered <- renderExpr parameters expr
      .ok (" WHERE " ++ rendered.sql, rendered.values)

private def renderSelect
    (parameters : List ParameterBinding)
    (stmt : SelectStmt)
    : Except Error RenderedStatement := do
  if stmt.projection.isEmpty then
    .error (.unsupported "select projection must be explicit")
  else
    if let some limit := stmt.limit then discard <| checkedInteger limit
    let (whereSql, whereValues) <- renderWhere parameters stmt.whereExpr
    let orderSql := match ← stmt.keyOrder with
      | none => ""
      | some (column, ascending) =>
        " ORDER BY " ++ quoteIdentifier stmt.table ++ "." ++ quoteIdentifier column ++
          (if ascending then " ASC" else " DESC")
    let limitSql :=
      match stmt.limit with
      | some limit => s!" LIMIT {limit}"
      | none => ""
    .ok
      { sql :=
          "SELECT " ++ joinComma (stmt.projection.map quoteIdentifier) ++
          " FROM " ++ quoteIdentifier stmt.table ++ whereSql ++ orderSql ++ limitSql
        values := whereValues }

private def renderInsert
    (parameters : List ParameterBinding)
    (stmt : InsertStmt)
    : Except Error RenderedStatement := do
  if stmt.values.isEmpty then
    .error (.unsupported "insert values must be non-empty")
  else
    let columns := stmt.values.map (fun value => quoteIdentifier value.fst)
    let rendered <- stmt.values.mapM (fun value => renderExpr parameters value.snd)
    .ok
      { sql :=
          "INSERT INTO " ++ quoteIdentifier stmt.table ++
          " (" ++ joinComma columns ++ ") VALUES (" ++
          joinComma (rendered.map (fun value => value.sql)) ++ ")"
        values := renderedExprValues rendered }

private def renderUpdate
    (parameters : List ParameterBinding)
    (stmt : UpdateStmt)
    : Except Error RenderedStatement := do
  if stmt.assignments.isEmpty then
    .error (.unsupported "update assignments must be non-empty")
  else
    let (whereSql, whereValues) ← renderWhere parameters stmt.whereExpr
    -- Only an in-place unit shift on a single INTEGER column may use
    -- arithmetic. The exact same predicate and bindings protect the write.
    if let [(name, .binary op (.column ref) (.value (.integer 1)))] := stmt.assignments then
      if (op == .add || op == .sub) && ref.column == name && ref.table.isNone then
        let column := quoteIdentifier name
        let table := quoteIdentifier stmt.table
        let limit := if op == .add then "9223372036854775807" else "-9223372036854775808"
        let invalid := "(typeof(" ++ column ++ ") <> 'integer' OR " ++ column ++ " = " ++ limit ++ ")"
        let guardSql := "SELECT 1 FROM " ++ table ++ whereSql ++
          (if stmt.whereExpr.isSome then " AND " else " WHERE ") ++ invalid ++ " LIMIT 1"
        return {
          sql := "UPDATE " ++ table ++ " SET " ++ column ++ " = " ++ column ++ " " ++
            binaryOpSqlName op ++ " 1" ++ whereSql
          values := whereValues
          unitShift := some (stmt.table, name, guardSql) }
    let renderedAssignments <- stmt.assignments.mapM fun assignment => do
      let rendered <- renderExpr parameters assignment.snd
      pure (quoteIdentifier assignment.fst ++ " = " ++ rendered.sql, rendered.values)
    .ok
      { sql :=
          "UPDATE " ++ quoteIdentifier stmt.table ++ " SET " ++
          joinComma (renderedAssignments.map Prod.fst) ++ whereSql
        values := renderedAssignmentValues renderedAssignments ++ whereValues }

private def renderDelete
    (parameters : List ParameterBinding)
    (stmt : DeleteStmt)
    : Except Error RenderedStatement := do
  let (whereSql, whereValues) <- renderWhere parameters stmt.whereExpr
  .ok
    { sql := "DELETE FROM " ++ quoteIdentifier stmt.table ++ whereSql
      values := whereValues }

private def renderLiteral : Value -> Except Error String
  | .null => .ok "NULL"
  | .integer value => do
      discard <| checkedInteger value
      pure s!"{value}"
  | .real value => .ok s!"{value}"
  | .text value =>
      let escaped := value.toList.map fun c =>
        if c == Char.ofNat 39 then
          "''"
        else
          String.singleton c
      .ok ("'" ++ String.join escaped ++ "'")
  | .blob _ => .error (.unsupported "blob default values are not supported")

private def renderColumnSchema (column : ColumnSchema) : Except Error String := do
  let defaultSql <-
    match column.defaultValue with
    | some value => do
        let rendered <- renderLiteral value
        pure (" DEFAULT " ++ rendered)
    | none => pure ""
  pure <|
    quoteIdentifier column.name ++ " " ++ typeAffinitySqlName column.affinity ++
    (if column.notNull then " NOT NULL" else "") ++
    (if column.primaryKey then " PRIMARY KEY" else "") ++
    (if column.unique then " UNIQUE" else "") ++
    defaultSql

private def renderForeignKey (foreignKey : ForeignKey) : String :=
  "FOREIGN KEY (" ++ joinComma (foreignKey.columns.map quoteIdentifier) ++ ") REFERENCES " ++
    quoteIdentifier foreignKey.referencedTable ++
    " (" ++ joinComma (foreignKey.referencedColumns.map quoteIdentifier) ++ ")"

private def renderCreateTable
    (table : TableSchema)
    (ifNotExists : Bool := true)
    : Except Error String := do
  if table.columns.isEmpty then
    .error (.unsupported s!"table `{table.name}` must have at least one column")
  else
    let columns <- table.columns.mapM renderColumnSchema
    let foreignKeys := table.foreignKeys.map renderForeignKey
    pure <|
      "CREATE TABLE " ++
      (if ifNotExists then "IF NOT EXISTS " else "") ++
      quoteIdentifier table.name ++
      " (" ++ joinComma (columns ++ foreignKeys) ++ ")"

private def renderStatement (stmt : BoundStatement) : Except Error RenderedStatement :=
  match stmt.statement with
  | .schemaIsEmpty =>
      pure { sql := "SELECT NOT EXISTS (SELECT 1 FROM main.sqlite_schema WHERE name NOT GLOB 'sqlite_*')", values := [] }
  | .select select => renderSelect stmt.parameters select
  | .insert insert => renderInsert stmt.parameters insert
  | .update update => renderUpdate stmt.parameters update
  | .delete delete => renderDelete stmt.parameters delete
  | .createTable table => do
      let sql ← renderCreateTable table false
      pure { sql := sql, values := [] }
  | .dropTable table =>
      pure { sql := "DROP TABLE " ++ quoteIdentifier table, values := [] }
  | .renameTable source target =>
      pure
        { sql :=
            "ALTER TABLE " ++ quoteIdentifier source ++
              " RENAME TO " ++ quoteIdentifier target
          values := [] }

private def readPragmaText (db : SQLite) (name : String) : IO String := do
  let statement ← SQLite.prepare db ("PRAGMA " ++ name)
  unless ← statement.step do
    throw <| IO.userError s!"SQLite PRAGMA {name} returned no value"
  statement.columnText 0

private def readPragmaInt (db : SQLite) (name : String) : IO Int := do
  let statement ← SQLite.prepare db ("PRAGMA " ++ name)
  unless ← statement.step do
    throw <| IO.userError s!"SQLite PRAGMA {name} returned no value"
  pure (← statement.columnInt64 0).toInt

private def verifyJournalMode
    (db : SQLite)
    (requested : JournalMode) : IO Unit := do
  let expected := journalModeSqlKeyword requested
  let actual := (← readPragmaText db "journal_mode").toLower
  unless actual == expected.toLower do
    throw <| IO.userError
      s!"SQLite rejected PRAGMA journal_mode={expected}; effective value is {actual}"

private def verifyPragmaInt
    (db : SQLite)
    (name : String)
    (expected : Int) :
    IO Unit := do
  let actual ← readPragmaInt db name
  unless actual == expected do
    throw <| IO.userError
      s!"SQLite rejected PRAGMA {name}={expected}; effective value is {actual}"

private def synchronousModeValue : SynchronousMode -> Int
  | .off => 0
  | .normal => 1
  | .full => 2
  | .extra => 3

/-- Non-unique indexes are physical optimizations. Their definitions are
    checked alongside application tables on managed connections. -/
structure SecondaryIndex where
  name : String
  table : TableName
  columns : List ColumnName
deriving Repr

structure ManagedFormat where
  version : Nat
  schema : Schema
  indexes : List SecondaryIndex := []
deriving Repr

/-- A set of application layouts selected by one integer row. The marker is
    separate from the application tables. Auxiliary tables can coexist with
    the application but cannot occupy a name reserved by another format. -/
structure SchemaPolicy where
  marker : TableSchema
  key : ColumnName
  id : Int
  version : ColumnName
  formats : List ManagedFormat
  allowEmpty : Bool := true
deriving Repr

private structure CatalogEntry where
  kind : String
  name : String
  table : String
  sql : String

private def catalog (db : SQLite) : IO (List CatalogEntry) := do
  let rows ← db.prepare
    "SELECT type, name, tbl_name, sql FROM main.sqlite_schema WHERE name NOT GLOB 'sqlite_*'"
  let mut entries := []
  while ← rows.step do
    entries := { kind := ← rows.columnText 0, name := ← rows.columnText 1,
                 table := ← rows.columnText 2, sql := ← rows.columnText 3 } :: entries
  return entries

private def verifyTable (entries : List CatalogEntry) (table : TableSchema) : IO Unit := do
  let some entry := entries.find? fun item => item.kind == "table" && item.name == table.name
    | throw <| IO.userError s!"unrecognized SQLite database: missing table {table.name}"
  let .ok expected := renderCreateTable table false
    | throw <| IO.userError s!"invalid managed schema for {table.name}"
  -- The writer owns the DDL. Comparing the exact CREATE text also covers
  -- generated columns, constraints and collations hidden by table_info.
  unless entry.sql == expected do
    throw <| IO.userError s!"SQLite schema changed for managed table {table.name}"

private def readFormat (db : SQLite) (policy : SchemaPolicy) : IO ManagedFormat := do
  let sql := "SELECT " ++ quoteIdentifier policy.version ++ " FROM main." ++
    quoteIdentifier policy.marker.name ++ " WHERE " ++ quoteIdentifier policy.key ++ " = ?"
  if sql.contains '\x00' then throw <| IO.userError "invalid SQLite format marker"
  let stmt ← db.prepare sql
  bindValue stmt 1 (.integer policy.id)
  unless ← stmt.step do throw <| IO.userError "missing SQLite format marker"
  let .integer ← stmt.columnType 0 | throw <| IO.userError "invalid SQLite format marker"
  let version := (← stmt.columnInt64 0).toInt
  if ← stmt.step then throw <| IO.userError "ambiguous SQLite format marker"
  let [format] := policy.formats.filter fun f => (f.version : Int) == version
    | throw <| IO.userError s!"unsupported or ambiguous SQLite format {version}"
  return format

private def renderIndex (schema : Schema) (idx : SecondaryIndex) : IO String := do
  let some table := schema.tables.find? fun t => t.name == idx.table
    | throw <| IO.userError s!"unknown table in index {idx.name}"
  unless !idx.columns.isEmpty && idx.columns.all (fun c => table.columns.any (·.name == c)) do
    throw <| IO.userError s!"invalid columns in index {idx.name}"
  let sql := "CREATE INDEX " ++ quoteIdentifier idx.name ++ " ON " ++
    quoteIdentifier idx.table ++ " (" ++ joinComma (idx.columns.map quoteIdentifier) ++ ")"
  if sql.contains '\x00' then throw <| IO.userError "NUL in SQLite index definition"
  return sql

/-- Read-only admission check. Returns the missing approved indexes, which
    can only be created inside a successful write transaction. -/
private def inspectSchema (db : SQLite) (policy : SchemaPolicy) : IO (List String) := do
  let entries ← catalog db
  if entries.isEmpty && policy.allowEmpty then return []
  verifyTable entries policy.marker
  let format ← readFormat db policy
  for table in format.schema.tables do verifyTable entries table
  let protectedNames := policy.marker.name ::
    policy.formats.flatMap fun f => f.schema.tables.map (·.name)
  let managed := policy.marker.name :: format.schema.tables.map (·.name)
  let mut missing := []
  for idx in format.indexes do
    let ddl ← renderIndex format.schema idx
    if let some entry := entries.find? fun e => e.name == idx.name then
      unless entry.kind == "index" && entry.sql == ddl do
        throw <| IO.userError s!"SQLite index definition changed for {idx.name}"
    else
      missing := ddl :: missing
  for entry in entries do
    if managed.contains entry.table then
      unless entry.kind == "table" ||
          (entry.kind == "index" && format.indexes.any (·.name == entry.name)) do
        throw <| IO.userError s!"unexpected {entry.kind} {entry.name} on managed table {entry.table}"
    else if protectedNames.any (·.toLower == entry.name.toLower) then
      throw <| IO.userError s!"SQLite schema name reserved by another format: {entry.name}"
    else if entry.kind == "table" then
      let refs ← db.prepare "SELECT \"table\" FROM pragma_foreign_key_list(?)"
      refs.bindText 1 entry.name
      while ← refs.step do
        let target ← refs.columnText 0
        if protectedNames.any (·.toLower == target.toLower) then
          throw <| IO.userError s!"unexpected reference from {entry.name} to managed table {target}"
  return missing.reverse

def «open» (filename : System.FilePath) (config : Config := {})
    (preflight : Option SchemaPolicy := none) : IO Connection := do
  if filename.toString.contains '\x00' then throw <| IO.userError "NUL in SQLite database path"
  let db <- SQLite.open filename config.busyTimeoutMs
  unless (← readPragmaText db "encoding") == "UTF-8" do
    throw <| IO.userError "SQLiteFormal requires UTF-8 database encoding"
  if let some policy := preflight then
    SQLite.beginTransaction db .deferred
    try
      discard <| inspectSchema db policy
    finally
      SQLite.rollback db
  SQLite.exec db s!"PRAGMA foreign_keys = {if config.foreignKeys then "ON" else "OFF"}"
  SQLite.exec db s!"PRAGMA journal_mode = {journalModeSqlKeyword config.journalMode}"
  SQLite.exec db s!"PRAGMA synchronous = {synchronousModeSqlKeyword config.synchronousMode}"
  SQLite.exec db s!"PRAGMA read_uncommitted = {if config.readUncommitted then "ON" else "OFF"}"
  verifyPragmaInt db "foreign_keys" (if config.foreignKeys then 1 else 0)
  verifyJournalMode db config.journalMode
  verifyPragmaInt db "synchronous" (synchronousModeValue config.synchronousMode)
  verifyPragmaInt db "read_uncommitted"
    (if config.readUncommitted then 1 else 0)
  pure { db := db }

def createSchema (connection : Connection) (schema : Schema) : IO Unit := do
  for table in schema.tables do
    match renderCreateTable table with
    | .ok sql =>
        if sql.contains '\x00' then throw <| IO.userError "NUL in SQLite schema"
        SQLite.exec connection.db sql
    | .error error => throwSqliteFormalError error

private partial def readRowCellsFrom
    (stmt : SQLite.Stmt)
    (columns : List ColumnName)
    (index : Nat)
    (acc : List (ColumnName × Value))
    : IO (List (ColumnName × Value)) := do
  match columns with
  | [] => pure acc.reverse
  | column :: rest =>
      let value <-
        match (<- stmt.columnType index.toInt32) with
        | .integer => pure <| Value.integer (<- stmt.columnInt64 index.toInt32).toInt
        | .float => pure <| Value.real (<- stmt.columnDouble index.toInt32)
        | .text => do
            let some text := String.fromUTF8? (← stmt.columnBlob index.toInt32)
              | throwSqliteFormalError (.typeMismatch "invalid UTF-8 text")
            pure (Value.text text)
        | .blob => pure <| Value.blob (<- stmt.columnBlob index.toInt32)
        | .null => pure Value.null
      readRowCellsFrom stmt rest (index + 1) ((column, value) :: acc)

private def readCurrentRow (stmt : SQLite.Stmt) (columns : List ColumnName) : IO Row := do
  pure { cells := (<- readRowCellsFrom stmt columns 0 []) }

private partial def collectRows
    (stmt : SQLite.Stmt)
    (columns : List ColumnName)
    (acc : List Row)
    : IO (List Row) := do
  if (<- stmt.step) then
    let row <- readCurrentRow stmt columns
    collectRows stmt columns (row :: acc)
  else
    pure acc.reverse

/-- Rendering alone cannot tell whether a column is an integer primary key.
    Inspect only schema metadata, preserving SQLite's indexed ORDER BY LIMIT. -/
private def orderedByIntegerKey (connection : Connection) (table column : String) : IO Bool := do
  let check ← SQLite.prepare connection.db
    "SELECT name, upper(type) FROM pragma_table_info(?) WHERE pk > 0"
  bindValues check [.text table]
  unless ← check.step do return false
  let name ← check.columnText 0
  let affinity ← check.columnText 1
  let composite ← check.step
  return !composite && name == column && affinity == "INTEGER"

private def executeRenderedStatement
    (connection : Connection)
    (bound : BoundStatement)
    (rendered : RenderedStatement)
    : IO StatementResult := do
  if rendered.sql.contains '\x00' then return .failed (.typeMismatch "NUL in SQLite identifier or schema")
  if let some (table, column, guardSql) := rendered.unitShift then
    unless ← connection.db.inTransaction do
      return .failed (.unsupported "integer unit shifts require an explicit transaction")
    let declared ← connection.db.prepare
      "SELECT 1 FROM pragma_table_info(?) WHERE name = ? AND upper(type) = 'INTEGER'"
    bindValues declared [.text table, .text column]
    unless ← declared.step do
      return .failed (.typeMismatch "integer unit shift requires an INTEGER column")
    let check ← connection.db.prepare guardSql
    bindValues check rendered.values
    if ← check.step then
      return .failed (.typeMismatch "integer unit shift requires non-null values in signed 64-bit range")
  let prepared <- SQLite.prepare connection.db rendered.sql
  bindValues prepared rendered.values
  match bound.statement with
  | .schemaIsEmpty =>
      pure (.selected ["empty"] (← collectRows prepared ["empty"] []))
  | .select stmt =>
      if let .ok (some (column, _)) := stmt.keyOrder then
        unless ← orderedByIntegerKey connection stmt.table column do
          return .failed (.unsupported "ORDER BY requires one integer primary key")
      let rows <- collectRows prepared stmt.projection []
      pure (.selected stmt.projection rows)
  | .insert _ =>
      prepared.exec
      pure (.changed (int64ToNat (<- SQLite.changes connection.db)))
  | .update _ =>
      prepared.exec
      pure (.changed (int64ToNat (<- SQLite.changes connection.db)))
  | .delete _ =>
      prepared.exec
      pure (.changed (int64ToNat (<- SQLite.changes connection.db)))
  | .createTable _ =>
      prepared.exec
      pure (.changed 0)
  | .dropTable _ =>
      prepared.exec
      pure (.changed 0)
  | .renameTable _ _ =>
      prepared.exec
      pure (.changed 0)

private def sqlitePrimaryResultCode? : IO.Error -> Option UInt32
  | .otherError code _ => some (code &&& 0xff)
  | .resourceBusy _ _ => some 5
  | _ => none

private def missingTableFromMessage? (message : String) : Option String :=
  let marker := "no such table: "
  if message.startsWith marker then
    some (message.drop marker.length).toString
  else
    none

def errorFromIOError (error : IO.Error) : Error :=
  match sqlitePrimaryResultCode? error with
  | some 5
  | some 6 => .busy
  | some 1 =>
      match error with
      | .otherError _ message =>
          match missingTableFromMessage? message with
          | some table => .unknownTable table
          | none => .unsupported s!"sqlite runtime error: {error}"
      | _ => .unsupported s!"sqlite runtime error: {error}"
  | some 19 => .constraintViolation error.toString
  | _ => .unsupported s!"sqlite runtime error: {error}"

private def ioErrorToResult (error : IO.Error) : StatementResult :=
  .failed (errorFromIOError error)

def executeStatement (connection : Connection) (statement : BoundStatement) : IO StatementResult := do
  match renderStatement statement with
  | .error error => pure (.failed error)
  | .ok rendered =>
      try
        executeRenderedStatement connection statement rendered
      catch error =>
        pure (ioErrorToResult error)

def Transaction.execute
    (transaction : Transaction)
    (statement : BoundStatement)
    : IO StatementResult :=
  executeStatement transaction.connection statement

def Transaction.executeOrThrow
    (transaction : Transaction)
    (statement : BoundStatement)
    : IO StatementResult := do
  let result ← transaction.execute statement
  match result with
  | .failed error => throwSqliteFormalError error
  | _ => pure result

/--
Runs an adaptive typed-AST program in one SQLite transaction. The callback may
branch on earlier statement results; commit and rollback remain owned by the
binding.
-/
def withTransaction
    (connection : Connection)
    (mode : TransactionMode)
    (body : Transaction -> IO α)
    : IO α := do
  SQLite.beginTransaction connection.db (transactionModeToSQLite mode)
  try
    let result ← body { connection := connection }
    SQLite.commit connection.db
    pure result
  catch error =>
    try
      SQLite.rollback connection.db
    catch _ =>
      pure ()
    throw error

/--
Runs a transaction whose body has a typed application failure channel. A
typed failure rolls the transaction back without erasing the failure into an
`IO.Error`; native SQLite failures remain `IO.Error` values for the binding
layer to classify.
-/
def withTransactionExcept
    {Failure : Type}
    (connection : Connection)
    (mode : TransactionMode)
    (body : Transaction -> IO (Except Failure α))
    : IO (Except Failure α) := do
  SQLite.beginTransaction connection.db (transactionModeToSQLite mode)
  try
    match ← body { connection := connection } with
    | .ok result =>
        SQLite.commit connection.db
        pure (.ok result)
    | .error failure =>
        SQLite.rollback connection.db
        pure (.error failure)
  catch error =>
    try
      SQLite.rollback connection.db
    catch _ =>
      pure ()
    throw error

/-- Run a result-dependent program in a single native transaction. Only a
    successful continuation can commit. Typed failures roll back, and native
    connection failures use the existing IO exception channel. -/
def runProgram (connection : Connection) (mode : TransactionMode)
    (program : Transactions.Program Failure α) (policy : Option SchemaPolicy := none) :
    IO (Except Failure α) :=
  withTransactionExcept connection mode fun transaction => do
    if let some rules := policy then discard <| inspectSchema connection.db rules
    let outcome ← program.interpret transaction.execute
    if let some rules := policy then
      if let .ok _ := outcome then
        -- A deferred transaction can still write. Validate all commits,
        -- but never promote a deferred read to a write just for indexes.
        let pending ← inspectSchema connection.db rules
        if mode != .deferred then
          for sql in pending do SQLite.exec connection.db sql
    return outcome

private partial def executeStatements
    (connection : Connection)
    (statements : List BoundStatement)
    (acc : List StatementResult)
    : IO TransactionResult := do
  match statements with
  | [] =>
      try
        SQLite.commit connection.db
        pure { status := .committed, statementResults := acc.reverse }
      catch error =>
        try
          SQLite.rollback connection.db
        catch _ =>
          pure ()
        pure
          { status := .rolledBack
            statementResults := acc.reverse ++ [ioErrorToResult error] }
  | statement :: rest =>
      let result <- executeStatement connection statement
      match result with
      | .failed _ =>
          try
            SQLite.rollback connection.db
          catch _ =>
            pure ()
          pure { status := .rolledBack, statementResults := acc.reverse ++ [result] }
      | _ =>
          executeStatements connection rest (result :: acc)

def executeTransaction
    (connection : Connection)
    (program : TransactionProgram)
    : IO TransactionResult := do
  try
    SQLite.beginTransaction connection.db (transactionModeToSQLite program.mode)
    executeStatements connection program.statements []
  catch error =>
    pure { status := .rolledBack, statementResults := [ioErrorToResult error] }

end Runtime

end SQLiteFormal
