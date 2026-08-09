import SQLite.LowLevel
import SQLiteFormal.Semantics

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

private def bindValue (stmt : SQLite.Stmt) (index : Nat) : Value -> IO Unit
  | .null => stmt.bindNull index.toInt32
  | .integer value => stmt.bindInt64 index.toInt32 (Int64.ofInt value)
  | .real value => stmt.bindFloat index.toInt32 value
  | .text value => stmt.bindText index.toInt32 value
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

private def renderExpr
    (parameters : List ParameterBinding)
    : Expr -> Except Error RenderedExpr
  | .value value => .ok { sql := "?", values := [value] }
  | .column column => .ok { sql := renderQualifiedColumn column, values := [] }
  | .parameter name =>
      match lookupParameter parameters name with
      | some value => .ok { sql := "?", values := [value] }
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
  else if !stmt.orderBy.isEmpty then
    .error (.unsupported "ORDER BY semantics are not yet formalized")
  else
    let (whereSql, whereValues) <- renderWhere parameters stmt.whereExpr
    let limitSql :=
      match stmt.limit with
      | some limit => s!" LIMIT {limit}"
      | none => ""
    .ok
      { sql :=
          "SELECT " ++ joinComma (stmt.projection.map quoteIdentifier) ++
          " FROM " ++ quoteIdentifier stmt.table ++ whereSql ++ limitSql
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
    let renderedAssignments <- stmt.assignments.mapM fun assignment => do
      let rendered <- renderExpr parameters assignment.snd
      pure (quoteIdentifier assignment.fst ++ " = " ++ rendered.sql, rendered.values)
    let (whereSql, whereValues) <- renderWhere parameters stmt.whereExpr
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
  | .integer value => .ok s!"{value}"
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

def «open» (filename : System.FilePath) (config : Config := {}) : IO Connection := do
  let db <- SQLite.open filename config.busyTimeoutMs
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
    | .ok sql => SQLite.exec connection.db sql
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
        | .text => pure <| Value.text (<- stmt.columnText index.toInt32)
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

private def executeRenderedStatement
    (connection : Connection)
    (bound : BoundStatement)
    (rendered : RenderedStatement)
    : IO StatementResult := do
  let prepared <- SQLite.prepare connection.db rendered.sql
  bindValues prepared rendered.values
  match bound.statement with
  | .select stmt =>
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
