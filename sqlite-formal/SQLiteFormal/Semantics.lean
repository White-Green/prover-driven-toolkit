import SQLiteFormal.AST

namespace SQLiteFormal

structure TableState where
  schema : TableSchema
  rows : List Row
deriving Repr

structure DatabaseState where
  schema : Schema
  tables : List (TableName × TableState)
deriving Repr

inductive Error where
  | unknownTable (table : TableName)
  | unknownColumn (table : TableName) (column : ColumnName)
  | constraintViolation (message : String)
  | typeMismatch (message : String)
  | busy
  | unsupported (message : String)
deriving Repr

inductive StatementResult where
  | selected (columns : List ColumnName) (rows : List Row)
  | changed (count : Nat)
  | failed (error : Error)
deriving Repr

def TableState.hasColumn (table : TableState) (name : ColumnName) : Bool :=
  table.schema.columns.any fun column => column.name == name

def DatabaseState.table? (state : DatabaseState) (name : TableName) : Option TableState :=
  (state.tables.find? fun entry => entry.fst == name).map Prod.snd

def DatabaseState.hasTable (state : DatabaseState) (name : TableName) : Bool :=
  (state.table? name).isSome

def lookupParameter
    (parameters : List ParameterBinding)
    (name : ParameterName)
    : Option Value :=
  (parameters.find? fun binding => binding.name == name).map
    (fun binding => binding.value)

def boolValue (value : Bool) : Value :=
  .integer (if value then 1 else 0)

/--
Exact value identity used by schema constraints. SQL comparison operators use
`sqlEquals` below because SQL NULL is not ordinary value equality.
-/
def valueEquals : Value -> Value -> Bool
  | .null, .null => true
  | .integer left, .integer right => left == right
  | .real left, .real right => left == right
  | .text left, .text right => left == right
  | .blob left, .blob right => left == right
  | _, _ => false

def sqlEquals : Value -> Value -> Value
  | .null, _ => .null
  | _, .null => .null
  | .integer left, .integer right => boolValue (left == right)
  | .integer left, .real right => boolValue (Float.ofInt left == right)
  | .real left, .integer right => boolValue (left == Float.ofInt right)
  | .real left, .real right => boolValue (left == right)
  | .text left, .text right => boolValue (left == right)
  | .blob left, .blob right => boolValue (left == right)
  | _, _ => boolValue false

def sqlNotEquals (left right : Value) : Value :=
  match sqlEquals left right with
  | .null => .null
  | .integer value => boolValue (value == 0)
  | _ => .null

def storageClassRank : Value -> Nat
  | .null => 0
  | .integer _ | .real _ => 1
  | .text _ => 2
  | .blob _ => 3

def compareFloat (left right : Float) : Ordering :=
  if left < right then .lt
  else if left == right then .eq
  else .gt

def compareNonNull : Value -> Value -> Ordering
  | .integer left, .integer right => compare left right
  | .integer left, .real right => compareFloat (Float.ofInt left) right
  | .real left, .integer right => compareFloat left (Float.ofInt right)
  | .real left, .real right => compareFloat left right
  | .text left, .text right => compare left right
  | .blob left, .blob right => compare left.toList right.toList
  | left, right => compare (storageClassRank left) (storageClassRank right)

def sqlCompare
    (accept : Ordering -> Bool)
    (left right : Value)
    : Value :=
  match left, right with
  | .null, _ | _, .null => .null
  | _, _ => boolValue (accept (compareNonNull left right))

def sqlLessThan (left right : Value) : Value :=
  sqlCompare (· == .lt) left right

def sqlLessOrEqual (left right : Value) : Value :=
  sqlCompare (fun order => order == .lt || order == .eq) left right

def sqlGreaterThan (left right : Value) : Value :=
  sqlCompare (· == .gt) left right

def sqlGreaterOrEqual (left right : Value) : Value :=
  sqlCompare (fun order => order == .gt || order == .eq) left right

abbrev SqlTruth := Option Bool

def truthValue : Value -> Except Error SqlTruth
  | .null => pure none
  | .integer value => pure (some (value != 0))
  | .real value => pure (some (value != 0.0))
  | _ => throw (.typeMismatch "boolean context requires NULL or a numeric value")

def truthValueResult : SqlTruth -> Value
  | none => .null
  | some value => boolValue value

def sqlNot : SqlTruth -> SqlTruth
  | none => none
  | some value => some !value

def sqlAnd : SqlTruth -> SqlTruth -> SqlTruth
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def sqlOr : SqlTruth -> SqlTruth -> SqlTruth
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def asciiFold (character : Char) : Char :=
  if 'A' <= character && character <= 'Z' then
    Char.ofNat (character.toNat + ('a'.toNat - 'A'.toNat))
  else
    character

def likeMatches : List Char -> List Char -> Bool
  | [], [] => true
  | value, '%' :: pattern =>
      likeMatches value pattern ||
        match value with
        | [] => false
        | _ :: rest => likeMatches rest ('%' :: pattern)
  | _ :: value, '_' :: pattern => likeMatches value pattern
  | valueChar :: value, patternChar :: pattern =>
      asciiFold valueChar == asciiFold patternChar &&
        likeMatches value pattern
  | _, _ => false
termination_by value pattern => value.length + pattern.length
decreasing_by all_goals simp_wf <;> omega

def sqlLike : Value -> Value -> Except Error Value
  | .null, _ => pure .null
  | _, .null => pure .null
  | .text value, .text pattern =>
      pure (boolValue (likeMatches value.toList pattern.toList))
  | _, _ => throw (.typeMismatch "LIKE requires TEXT values")

def evalUnary (op : UnaryOp) (value : Value) : Except Error Value := do
  match op with
  | .isNull => pure (boolValue (valueEquals value .null))
  | .isNotNull => pure (boolValue !(valueEquals value .null))
  | .not => pure (truthValueResult (sqlNot (← truthValue value)))
  | .negate =>
      match value with
      | .null => pure .null
      | .integer number => pure (.integer (-number))
      | .real number => pure (.real (-number))
      | _ => throw (.typeMismatch "numeric negation requires INTEGER or REAL")

def evalBinary
    (op : BinaryOp)
    (left right : Value)
    : Except Error Value := do
  match op with
  | .eq => pure (sqlEquals left right)
  | .ne => pure (sqlNotEquals left right)
  | .lt => pure (sqlLessThan left right)
  | .le => pure (sqlLessOrEqual left right)
  | .gt => pure (sqlGreaterThan left right)
  | .ge => pure (sqlGreaterOrEqual left right)
  | .and =>
      pure (truthValueResult (sqlAnd (← truthValue left) (← truthValue right)))
  | .or =>
      pure (truthValueResult (sqlOr (← truthValue left) (← truthValue right)))
  | .add =>
      match left, right with
      | .null, _ | _, .null => pure .null
      | .integer a, .integer b => pure (.integer (a + b))
      | .real a, .real b => pure (.real (a + b))
      | _, _ => throw (.typeMismatch "addition requires matching numeric types")
  | .sub =>
      match left, right with
      | .null, _ | _, .null => pure .null
      | .integer a, .integer b => pure (.integer (a - b))
      | .real a, .real b => pure (.real (a - b))
      | _, _ => throw (.typeMismatch "subtraction requires matching numeric types")
  | .mul =>
      match left, right with
      | .null, _ | _, .null => pure .null
      | .integer a, .integer b => pure (.integer (a * b))
      | .real a, .real b => pure (.real (a * b))
      | _, _ => throw (.typeMismatch "multiplication requires matching numeric types")
  | .div =>
      match left, right with
      | .null, _ | _, .null => pure .null
      | .integer _, .integer 0 => throw (.typeMismatch "division by zero")
      | .integer a, .integer b => pure (.integer (a / b))
      | .real a, .real b => pure (.real (a / b))
      | _, _ => throw (.typeMismatch "division requires matching numeric types")
  | .like => sqlLike left right

def evalExpr
    (parameters : List ParameterBinding)
    (row : Row)
    : Expr -> Except Error Value
  | .value value => pure value
  | .column column =>
      match row.cell? column.column with
      | some value => pure value
      | none => throw (.unknownColumn (column.table.getD "") column.column)
  | .parameter name =>
      match lookupParameter parameters name with
      | some value => pure value
      | none => throw (.unsupported s!"missing parameter binding `{name}`")
  | .unary op expr => do
      evalUnary op (← evalExpr parameters row expr)
  | .binary op left right => do
      evalBinary op
        (← evalExpr parameters row left)
        (← evalExpr parameters row right)

def ExprQualifiedFor (table : TableName) : Expr -> Prop
  | .value _ => True
  | .parameter _ => True
  | .column column =>
      column.table = none ∨ column.table = some table
  | .unary _ expr => ExprQualifiedFor table expr
  | .binary _ left right =>
      ExprQualifiedFor table left ∧ ExprQualifiedFor table right

def ExprHasNoColumns : Expr -> Prop
  | .value _ => True
  | .parameter _ => True
  | .column _ => False
  | .unary _ expr => ExprHasNoColumns expr
  | .binary _ left right =>
      ExprHasNoColumns left ∧ ExprHasNoColumns right

def rowMatches
    (parameters : List ParameterBinding)
    (whereExpr : Option Expr)
    (row : Row)
    : Except Error Bool := do
  match whereExpr with
  | none => pure true
  | some expr =>
      match ← truthValue (← evalExpr parameters row expr) with
      | some true => pure true
      | some false | none => pure false

def projectRow (columns : List ColumnName) (row : Row) : Except Error Row := do
  let cells ← columns.mapM fun column =>
    match row.cell? column with
    | some value => pure (column, value)
    | none => throw (.unknownColumn "" column)
  pure { cells := cells }

/-- Only single-key ordering is supported. The formal and native interpreters
    use this same syntax check, including qualification of the column. -/
def SelectStmt.keyOrder (stmt : SelectStmt) : Except Error (Option (ColumnName × Bool)) :=
  match stmt.orderBy with
  | [] => .ok none
  | [⟨.column column, ascending⟩] =>
    if column.table.isNone || column.table == some stmt.table then
      .ok (some (column.column, ascending))
    else .error (.unknownColumn (column.table.getD "") column.column)
  | _ => .error (.unsupported "ORDER BY requires one integer primary key")

private def orderRows (schema : TableSchema) (rows : List Row)
    (column : ColumnName) (ascending : Bool) : Except Error (List Row) := do
  match schema.columns.filter (·.primaryKey) with
  | [key] =>
    unless key.name == column && key.affinity == .integer do
      throw (.unsupported "ORDER BY requires one integer primary key")
  | _ => throw (.unsupported "ORDER BY requires one integer primary key")
  let keyed : List (Int × Row) ← rows.mapM fun row => do
    match row.cell? column with
    | some (.integer n) => pure (n, row)
    | _ => throw (.typeMismatch "integer primary key expected")
  let sorted := keyed.mergeSort fun a b =>
    if ascending then decide (a.1 ≤ b.1) else decide (b.1 ≤ a.1)
  pure (sorted.map Prod.snd)

def selectRows
    (table : TableState)
    (parameters : List ParameterBinding)
    (stmt : SelectStmt)
    : Except Error (List Row) := do
  if stmt.projection.isEmpty then
    throw (.unsupported "select projection must be explicit")
  let order ← stmt.keyOrder
  let matching ← table.rows.filterM (rowMatches parameters stmt.whereExpr)
  let ordered ← match order with
    | none => pure matching
    | some (column, ascending) => orderRows table.schema matching column ascending
  let projected ← ordered.mapM (projectRow stmt.projection)
  pure <|
    match stmt.limit with
    | none => projected
    | some limit => projected.take limit

def Row.setCell (row : Row) (name : ColumnName) (value : Value) : Row :=
  { cells := row.cells.map fun cell =>
      if cell.fst == name then (name, value) else cell }

def evaluateAssignments
    (parameters : List ParameterBinding)
    (assignments : List (ColumnName × Expr))
    (row : Row)
    : Except Error Row := do
  let values ← assignments.mapM fun assignment => do
    match row.cell? assignment.fst with
    | none => throw (.unknownColumn "" assignment.fst)
    | some _ =>
        pure (assignment.fst, ← evalExpr parameters row assignment.snd)
  pure <| values.foldl
    (fun current assignment =>
      current.setCell assignment.fst assignment.snd)
    row

def updateRows
    (parameters : List ParameterBinding)
    (stmt : UpdateStmt)
    : List Row -> Except Error (List Row × Nat)
  | [] => pure ([], 0)
  | row :: rest => do
      let doesMatch ← rowMatches parameters stmt.whereExpr row
      let (updatedRest, changedRest) ← updateRows parameters stmt rest
      if doesMatch then
        pure ((← evaluateAssignments parameters stmt.assignments row) :: updatedRest,
          changedRest + 1)
      else
        pure (row :: updatedRest, changedRest)

def deleteRows
    (parameters : List ParameterBinding)
    (whereExpr : Option Expr)
    : List Row -> Except Error (List Row × Nat)
  | [] => pure ([], 0)
  | row :: rest => do
      let doesMatch ← rowMatches parameters whereExpr row
      let (keptRest, changedRest) ← deleteRows parameters whereExpr rest
      if doesMatch then
        pure (keptRest, changedRest + 1)
      else
        pure (row :: keptRest, changedRest)

def replaceTable
    (tables : List (TableName × TableState))
    (name : TableName)
    (replacement : TableState)
    : List (TableName × TableState) :=
  tables.map fun entry =>
    if entry.fst == name then (name, replacement) else entry

def removeTable
    (tables : List (TableName × TableState))
    (name : TableName)
    : List (TableName × TableState) :=
  tables.filter fun entry => entry.fst != name

def removeTableSchema
    (tables : List TableSchema)
    (name : TableName)
    : List TableSchema :=
  tables.filter fun table => table.name != name

def ValueMatchesAffinity : Value -> TypeAffinity -> Prop
  | .null, _ => True
  | .integer _, .integer => True
  | .integer _, .numeric => True
  | .real _, .real => True
  | .real _, .numeric => True
  | .text _, .text => True
  | .blob _, .blob => True
  | _, _ => False

def CellConforms (row : Row) (column : ColumnSchema) : Prop :=
  ∃ value,
    row.cell? column.name = some value
    ∧ ValueMatchesAffinity value column.affinity
    ∧ (column.notNull = true -> value ≠ .null)

def ValuesDistinctForColumn
    (column : ColumnName)
    : List Row -> Prop
  | [] => True
  | row :: rest =>
      (∀ other, other ∈ rest ->
        ∀ left right,
          row.cell? column = some left ->
          other.cell? column = some right ->
          left ≠ right)
      ∧ ValuesDistinctForColumn column rest

def TableStateWellFormed (table : TableState) : Prop :=
  (table.schema.columns.map fun column => column.name).Nodup
  ∧
  (∀ row, row ∈ table.rows ->
    (row.cells.map Prod.fst).Nodup
    ∧ (∀ column, column ∈ table.schema.columns -> CellConforms row column)
    ∧ (∀ cell, cell ∈ row.cells ->
        ∃ column, column ∈ table.schema.columns ∧ column.name = cell.fst))
  ∧
  (∀ column, column ∈ table.schema.columns ->
    (column.primaryKey = true ∨ column.unique = true) ->
    ValuesDistinctForColumn column.name table.rows)

def RowsMatchColumns
    (source : Row)
    (sourceColumns : List ColumnName)
    (target : Row)
    (targetColumns : List ColumnName)
    : Prop :=
  sourceColumns.length = targetColumns.length
  ∧ ∀ (index : Nat) sourceColumn targetColumn,
      sourceColumns[index]? = some sourceColumn ->
      targetColumns[index]? = some targetColumn ->
      source.cell? sourceColumn = target.cell? targetColumn

def ForeignKeysHold (state : DatabaseState) : Prop :=
  ∀ sourceName source,
    (sourceName, source) ∈ state.tables ->
    ∀ foreignKey,
      foreignKey ∈ source.schema.foreignKeys ->
      ∃ target,
        state.table? foreignKey.referencedTable = some target
        ∧ ∀ sourceRow,
            sourceRow ∈ source.rows ->
            ∃ targetRow,
              targetRow ∈ target.rows
              ∧ RowsMatchColumns sourceRow foreignKey.columns
                  targetRow foreignKey.referencedColumns

def DatabaseStateWellFormed (state : DatabaseState) : Prop :=
  (state.schema.tables.map fun table => table.name).Nodup
  ∧ (state.tables.map Prod.fst).Nodup
  ∧
  (∀ schemaTable, schemaTable ∈ state.schema.tables ->
    ∃ table,
      state.table? schemaTable.name = some table
      ∧ table.schema = schemaTable
      ∧ TableStateWellFormed table)
  ∧
  (∀ name table, (name, table) ∈ state.tables ->
    name = table.schema.name
    ∧ table.schema ∈ state.schema.tables
    ∧ TableStateWellFormed table)
  ∧ ForeignKeysHold state

def SchemaPreserved (before after : DatabaseState) : Prop :=
  after.schema = before.schema

def SelectResultSound
    (before : DatabaseState)
    (stmt : SelectStmt)
    (parameters : List ParameterBinding)
    (rows : List Row)
    : Prop :=
  ∃ table,
    before.table? stmt.table = some table
    ∧ stmt.projection ≠ []
    ∧ (∀ expr, stmt.whereExpr = some expr -> ExprQualifiedFor stmt.table expr)
    ∧ (∀ ordering, ordering ∈ stmt.orderBy ->
        ExprQualifiedFor stmt.table ordering.expr)
    ∧ selectRows table parameters stmt = .ok rows

def InsertEffect
    (before : DatabaseState)
    (stmt : InsertStmt)
    (parameters : List ParameterBinding)
    (changed : Nat)
    (after : DatabaseState)
    : Prop :=
  ∃ table row,
    before.table? stmt.table = some table
    ∧ stmt.values ≠ []
    ∧ (∀ assignment, assignment ∈ stmt.values ->
        ExprHasNoColumns assignment.snd)
    ∧ (stmt.values.mapM fun assignment => do
        pure (assignment.fst, ← evalExpr parameters { cells := [] } assignment.snd)) =
      .ok row.cells
    ∧ after =
      { before with
        tables := replaceTable before.tables stmt.table
          { table with rows := table.rows ++ [row] } }
    ∧ changed = 1
    ∧ DatabaseStateWellFormed after

def UpdateEffect
    (before : DatabaseState)
    (stmt : UpdateStmt)
    (parameters : List ParameterBinding)
    (changed : Nat)
    (after : DatabaseState)
    : Prop :=
  ∃ table rows,
    before.table? stmt.table = some table
    ∧ stmt.assignments ≠ []
    ∧ (∀ assignment, assignment ∈ stmt.assignments ->
        ExprQualifiedFor stmt.table assignment.snd)
    ∧ (∀ expr, stmt.whereExpr = some expr -> ExprQualifiedFor stmt.table expr)
    ∧ updateRows parameters stmt table.rows = .ok (rows, changed)
    ∧ after =
      { before with
        tables := replaceTable before.tables stmt.table
          { table with rows := rows } }
    ∧ DatabaseStateWellFormed after

def DeleteEffect
    (before : DatabaseState)
    (stmt : DeleteStmt)
    (parameters : List ParameterBinding)
    (changed : Nat)
    (after : DatabaseState)
    : Prop :=
  ∃ table rows,
    before.table? stmt.table = some table
    ∧ (∀ expr, stmt.whereExpr = some expr -> ExprQualifiedFor stmt.table expr)
    ∧ deleteRows parameters stmt.whereExpr table.rows = .ok (rows, changed)
    ∧ after =
      { before with
        tables := replaceTable before.tables stmt.table
          { table with rows := rows } }
    ∧ DatabaseStateWellFormed after

def CreateTableEffect
    (before : DatabaseState)
    (table : TableSchema)
    (after : DatabaseState)
    : Prop :=
  before.table? table.name = none
  ∧ (∀ existing, existing ∈ before.schema.tables -> existing.name ≠ table.name)
  ∧ after =
    { schema := { tables := before.schema.tables ++ [table] }
      tables :=
        before.tables ++
          [(table.name, { schema := table, rows := [] })] }
  ∧ DatabaseStateWellFormed after

def DropTableEffect
    (before : DatabaseState)
    (name : TableName)
    (after : DatabaseState)
    : Prop :=
  before.hasTable name = true
  ∧ after =
    { schema := { tables := removeTableSchema before.schema.tables name }
      tables := removeTable before.tables name }
  ∧ DatabaseStateWellFormed after

def renameForeignKeyTarget
    (source target : TableName)
    (foreignKey : ForeignKey) : ForeignKey :=
  if foreignKey.referencedTable == source then
    { foreignKey with referencedTable := target }
  else
    foreignKey

def renameTableSchema
    (source target : TableName)
    (table : TableSchema) : TableSchema :=
  { table with
    name := if table.name == source then target else table.name
    foreignKeys := table.foreignKeys.map (renameForeignKeyTarget source target) }

def renameTableSchemas
    (source target : TableName)
    (tables : List TableSchema) : List TableSchema :=
  tables.map (renameTableSchema source target)

def renameTableStates
    (source target : TableName)
    (tables : List (TableName × TableState)) : List (TableName × TableState) :=
  tables.map fun entry =>
    let name := if entry.1 == source then target else entry.1
    (name,
      { entry.2 with
        schema := renameTableSchema source target entry.2.schema })

def RenameTableEffect
    (before : DatabaseState)
    (source target : TableName)
    (after : DatabaseState) : Prop :=
  source ≠ target
  ∧ before.hasTable source = true
  ∧ before.table? target = none
  ∧ after =
      { schema :=
          { tables := renameTableSchemas source target before.schema.tables }
        tables := renameTableStates source target before.tables }
  ∧ DatabaseStateWellFormed after

inductive SuccessfulStatementStep :
    DatabaseState -> BoundStatement -> StatementResult -> DatabaseState -> Prop where
  | schemaIsEmpty (state : DatabaseState) (parameters : List ParameterBinding) :
      SuccessfulStatementStep state { statement := .schemaIsEmpty, parameters }
        (.selected ["empty"] [{ cells := [("empty", boolValue
          (state.schema.tables.isEmpty && state.tables.isEmpty))] }]) state
  | selectOk
      (before : DatabaseState)
      (stmt : SelectStmt)
      (parameters : List ParameterBinding)
      (rows : List Row)
      (sound : SelectResultSound before stmt parameters rows) :
      SuccessfulStatementStep before
        { statement := .select stmt, parameters := parameters }
        (.selected stmt.projection rows) before
  | insertOk
      (before after : DatabaseState)
      (stmt : InsertStmt)
      (parameters : List ParameterBinding)
      (changed : Nat)
      (effect : InsertEffect before stmt parameters changed after) :
      SuccessfulStatementStep before
        { statement := .insert stmt, parameters := parameters }
        (.changed changed) after
  | updateOk
      (before after : DatabaseState)
      (stmt : UpdateStmt)
      (parameters : List ParameterBinding)
      (changed : Nat)
      (effect : UpdateEffect before stmt parameters changed after) :
      SuccessfulStatementStep before
        { statement := .update stmt, parameters := parameters }
        (.changed changed) after
  | deleteOk
      (before after : DatabaseState)
      (stmt : DeleteStmt)
      (parameters : List ParameterBinding)
      (changed : Nat)
      (effect : DeleteEffect before stmt parameters changed after) :
      SuccessfulStatementStep before
        { statement := .delete stmt, parameters := parameters }
        (.changed changed) after
  | createTableOk
      (before after : DatabaseState)
      (table : TableSchema)
      (parameters : List ParameterBinding)
      (effect : CreateTableEffect before table after) :
      SuccessfulStatementStep before
        { statement := .createTable table, parameters := parameters }
        (.changed 0) after
  | dropTableOk
      (before after : DatabaseState)
      (table : TableName)
      (parameters : List ParameterBinding)
      (effect : DropTableEffect before table after) :
      SuccessfulStatementStep before
        { statement := .dropTable table, parameters := parameters }
        (.changed 0) after
  | renameTableOk
      (before after : DatabaseState)
      (source target : TableName)
      (parameters : List ParameterBinding)
      (effect : RenameTableEffect before source target after) :
      SuccessfulStatementStep before
        { statement := .renameTable source target, parameters := parameters }
        (.changed 0) after

def StatementCanSucceed
    (before : DatabaseState)
    (statement : BoundStatement)
    : Prop :=
  ∃ result after,
    SuccessfulStatementStep before statement result after

inductive StatementStep :
    DatabaseState -> BoundStatement -> StatementResult -> DatabaseState -> Prop where
  | succeeded
      (step : SuccessfulStatementStep before statement result after) :
      StatementStep before statement result after
  | failedNoChange
      (before : DatabaseState)
      (stmt : BoundStatement)
      (error : Error)
      (noSuccessfulOutcome : ¬ StatementCanSucceed before stmt) :
      StatementStep before stmt (.failed error) before

inductive TransactionStatus where
  | committed
  | rolledBack
deriving DecidableEq, Repr

structure TransactionResult where
  status : TransactionStatus
  statementResults : List StatementResult
deriving Repr

def StatementSucceeded : StatementResult -> Prop
  | .failed _ => False
  | _ => True

inductive TransactionBody :
    DatabaseState ->
    List BoundStatement ->
    List StatementResult ->
    TransactionStatus ->
    DatabaseState ->
    Prop where
  | done (state : DatabaseState) :
      TransactionBody state [] [] .committed state
  | success
      (before middle after : DatabaseState)
      (statement : BoundStatement)
      (rest : List BoundStatement)
      (result : StatementResult)
      (tailResults : List StatementResult)
      (status : TransactionStatus)
      (step : StatementStep before statement result middle)
      (succeeded : StatementSucceeded result)
      (tail :
        TransactionBody middle rest tailResults status after) :
      TransactionBody before (statement :: rest)
        (result :: tailResults) status after
  | failure
      (state : DatabaseState)
      (statement : BoundStatement)
      (rest : List BoundStatement)
      (error : Error)
      (step : StatementStep state statement (.failed error) state) :
      TransactionBody state (statement :: rest)
        [.failed error] .rolledBack state

inductive TransactionStep :
    DatabaseState -> TransactionProgram -> TransactionResult -> DatabaseState -> Prop where
  | committed
      (before after : DatabaseState)
      (mode : TransactionMode)
      (statements : List BoundStatement)
      (results : List StatementResult)
      (body : TransactionBody before statements results .committed after) :
      TransactionStep before
        { mode := mode, statements := statements }
        { status := .committed, statementResults := results }
        after
  | rolledBack
      (before tentative : DatabaseState)
      (mode : TransactionMode)
      (statements : List BoundStatement)
      (results : List StatementResult)
      (body :
        TransactionBody before statements results .rolledBack tentative) :
      TransactionStep before
        { mode := mode, statements := statements }
        { status := .rolledBack, statementResults := results }
        before
  | explicitlyRolledBack
      (before tentative : DatabaseState)
      (mode : TransactionMode)
      (statements : List BoundStatement)
      (results : List StatementResult)
      (body :
        TransactionBody before statements results .committed tentative) :
      TransactionStep before
        { mode := mode, statements := statements }
        { status := .rolledBack, statementResults := results }
        before

inductive IsolationLevel where
  | serializable
  | snapshot
  | sqliteDefault
deriving DecidableEq, Repr

abbrev TxId := Nat
abbrev StmtId := Nat
abbrev EventId := Nat
abbrev ActorId := Nat

inductive DbObject where
  | database
  | table (table : TableName)
  | row (table : TableName) (key : List Value)
  | column (table : TableName) (key : List Value) (column : ColumnName)
  | predicate (table : TableName) (whereExpr : Option Expr)
deriving Repr

inductive DbEventKind where
  | beginTx (tx : TxId) (mode : TransactionMode)
  | stmtStart (tx : TxId) (stmt : StmtId) (statement : BoundStatement)
  | read (tx : TxId) (stmt : StmtId) (object : DbObject) (value : Value)
  | predicateRead (tx : TxId) (stmt : StmtId) (table : TableName) (whereExpr : Option Expr)
  | write (tx : TxId) (stmt : StmtId) (object : DbObject) (value : Value)
  | commit (tx : TxId)
  | abort (tx : TxId) (error : Option Error)
deriving Repr

def DbEventKind.tx? : DbEventKind -> Option TxId
  | .beginTx tx _ => some tx
  | .stmtStart tx _ _ => some tx
  | .read tx _ _ _ => some tx
  | .predicateRead tx _ _ _ => some tx
  | .write tx _ _ _ => some tx
  | .commit tx => some tx
  | .abort tx _ => some tx

structure DbEvent where
  id : EventId
  actor : Option ActorId := none
  kind : DbEventKind
deriving Repr

def DbEvent.tx? (event : DbEvent) : Option TxId :=
  event.kind.tx?

def EventBeginsTx (event : DbEvent) (tx : TxId) : Prop :=
  match event.kind with
  | .beginTx actual _ => actual = tx
  | _ => False

def EventStartsStmt (event : DbEvent) (tx : TxId) (stmt : StmtId) : Prop :=
  match event.kind with
  | .stmtStart actualTx actualStmt _ => actualTx = tx ∧ actualStmt = stmt
  | _ => False

def EventReadsObject (event : DbEvent) (tx : TxId) (stmt : StmtId)
    (object : DbObject) : Prop :=
  match event.kind with
  | .read actualTx actualStmt actualObject _ =>
      actualTx = tx ∧ actualStmt = stmt ∧ actualObject = object
  | .predicateRead actualTx actualStmt table whereExpr =>
      actualTx = tx ∧ actualStmt = stmt ∧ object = .predicate table whereExpr
  | _ => False

def EventWritesObject (event : DbEvent) (tx : TxId) (object : DbObject) : Prop :=
  match event.kind with
  | .write actualTx _ actualObject _ => actualTx = tx ∧ actualObject = object
  | _ => False

def EventCommitsTx (event : DbEvent) (tx : TxId) : Prop :=
  match event.kind with
  | .commit actual => actual = tx
  | _ => False

def EventAbortsTx (event : DbEvent) (tx : TxId) : Prop :=
  match event.kind with
  | .abort actual _ => actual = tx
  | _ => False

def EventEndsTx (event : DbEvent) (tx : TxId) : Prop :=
  EventCommitsTx event tx ∨ EventAbortsTx event tx

structure DbHistory where
  initial : DatabaseState
  final : DatabaseState
  events : List DbEvent
  po : EventId -> EventId -> Prop := fun _ _ => False
  rf : EventId -> EventId -> Prop := fun _ _ => False
  vo : DbObject -> EventId -> EventId -> Prop := fun _ _ _ => False
  rt : EventId -> EventId -> Prop := fun _ _ => False
  txProgram : TxId -> Option TransactionProgram := fun _ => none
  txResult : TxId -> Option TransactionResult := fun _ => none
  txBefore : TxId -> Option DatabaseState := fun _ => none
  txAfter : TxId -> Option DatabaseState := fun _ => none

def DbHistory.hasEvent (history : DbHistory) (id : EventId) : Prop :=
  ∃ event, event ∈ history.events ∧ event.id = id

def DbHistory.eventSatisfies
    (history : DbHistory)
    (id : EventId)
    (predicate : DbEvent -> Prop)
    : Prop :=
  ∃ event, event ∈ history.events ∧ event.id = id ∧ predicate event

def DbHistory.eventIsRead (history : DbHistory) (id : EventId) : Prop :=
  history.eventSatisfies id fun event =>
    ∃ tx stmt object, EventReadsObject event tx stmt object

def DbHistory.eventIsWrite (history : DbHistory) (id : EventId) : Prop :=
  history.eventSatisfies id fun event =>
    ∃ tx object, EventWritesObject event tx object

def DbHistory.eventReadsObject
    (history : DbHistory)
    (id : EventId)
    (tx : TxId)
    (stmt : StmtId)
    (object : DbObject)
    : Prop :=
  history.eventSatisfies id fun event => EventReadsObject event tx stmt object

def DbHistory.eventWritesObject
    (history : DbHistory)
    (id : EventId)
    (tx : TxId)
    (object : DbObject)
    : Prop :=
  history.eventSatisfies id fun event => EventWritesObject event tx object

def DbHistory.transactionBegins (history : DbHistory) (tx : TxId) : Prop :=
  ∃ event, event ∈ history.events ∧ EventBeginsTx event tx

def DbHistory.transactionCommitted (history : DbHistory) (tx : TxId) : Prop :=
  ∃ event, event ∈ history.events ∧ EventCommitsTx event tx

def DbHistory.transactionAborted (history : DbHistory) (tx : TxId) : Prop :=
  ∃ event, event ∈ history.events ∧ EventAbortsTx event tx

def DbHistory.transactionEnded (history : DbHistory) (tx : TxId) : Prop :=
  history.transactionCommitted tx ∨ history.transactionAborted tx

def DbHistory.transactionResultMatchesSemantics
    (history : DbHistory)
    (tx : TxId)
    : Prop :=
  match history.txBefore tx, history.txProgram tx, history.txResult tx, history.txAfter tx with
  | some before, some program, some result, some after =>
      TransactionStep before program result after
  | _, _, _, _ => False

def EventIdsUnique (history : DbHistory) : Prop :=
  (history.events.map fun event => event.id).Nodup

def RelationWithinEvents
    (history : DbHistory)
    (rel : EventId -> EventId -> Prop)
    : Prop :=
  ∀ left right, rel left right -> history.hasEvent left ∧ history.hasEvent right

def IrreflexiveRelation (rel : EventId -> EventId -> Prop) : Prop :=
  ∀ event, ¬ rel event event

def TransitiveRelation (rel : EventId -> EventId -> Prop) : Prop :=
  ∀ a b c, rel a b -> rel b c -> rel a c

def ProgramOrderWellFormed (history : DbHistory) : Prop :=
  RelationWithinEvents history history.po
  ∧ IrreflexiveRelation history.po
  ∧ TransitiveRelation history.po

def RealTimeOrderWellFormed (history : DbHistory) : Prop :=
  RelationWithinEvents history history.rt
  ∧ IrreflexiveRelation history.rt
  ∧ TransitiveRelation history.rt

def ReadsFromWellFormed (history : DbHistory) : Prop :=
  RelationWithinEvents history history.rf
  ∧ ∀ write read, history.rf write read ->
      history.eventIsWrite write ∧ history.eventIsRead read

def VersionOrderWellFormed (history : DbHistory) : Prop :=
  (∀ object, IrreflexiveRelation (history.vo object))
  ∧ (∀ object, TransitiveRelation (history.vo object))
  ∧ (∀ object left right, history.vo object left right ->
      (∃ tx, history.eventWritesObject left tx object)
      ∧ (∃ tx, history.eventWritesObject right tx object))

def TransactionLifecycleWellFormed (history : DbHistory) : Prop :=
  (∀ event, event ∈ history.events ->
    ∀ tx, event.tx? = some tx -> history.transactionBegins tx)
  ∧
  (∀ tx, history.transactionCommitted tx -> ¬ history.transactionAborted tx)

def TransactionSemanticsSound (history : DbHistory) : Prop :=
  ∀ tx, history.transactionEnded tx ->
    history.transactionResultMatchesSemantics tx

def WellFormedDbHistory (history : DbHistory) : Prop :=
  EventIdsUnique history
  ∧ ProgramOrderWellFormed history
  ∧ RealTimeOrderWellFormed history
  ∧ ReadsFromWellFormed history
  ∧ VersionOrderWellFormed history
  ∧ TransactionLifecycleWellFormed history
  ∧ TransactionSemanticsSound history

def SameTransactionPriorWrite
    (history : DbHistory)
    (write read : EventId)
    : Prop :=
  ∃ tx stmt object,
    history.eventWritesObject write tx object
    ∧ history.eventReadsObject read tx stmt object
    ∧ history.po write read

def ExternalWriteCommittedBeforeStatement
    (history : DbHistory)
    (write read : EventId)
    : Prop :=
  ∃ writer reader stmt object writeEvent readStart commitEvent,
    writer ≠ reader
    ∧ history.eventWritesObject write writer object
    ∧ history.eventReadsObject read reader stmt object
    ∧ writeEvent ∈ history.events
    ∧ writeEvent.id = write
    ∧ readStart ∈ history.events
    ∧ EventStartsStmt readStart reader stmt
    ∧ commitEvent ∈ history.events
    ∧ EventCommitsTx commitEvent writer
    ∧ history.rt commitEvent.id readStart.id

def NoDirtyReads (history : DbHistory) : Prop :=
  ∀ write read, history.rf write read ->
    SameTransactionPriorWrite history write read
    ∨ ExternalWriteCommittedBeforeStatement history write read

def StatementSnapshotStable (history : DbHistory) : Prop :=
  ∀ tx stmt object readA readB writeA writeB,
    history.rf writeA readA ->
    history.rf writeB readB ->
    history.eventReadsObject readA tx stmt object ->
    history.eventReadsObject readB tx stmt object ->
    (∃ writer, history.eventWritesObject writeA writer object) ->
    (∃ writer, history.eventWritesObject writeB writer object) ->
    writeA = writeB

def ListOrderedBefore (first second : TxId) (order : List TxId) : Prop :=
  ∃ before middle after,
    order = before ++ first :: middle ++ second :: after

def SameCommittedTransactions (order : List TxId) (history : DbHistory) : Prop :=
  ∀ tx, tx ∈ order ↔ history.transactionCommitted tx

def TxRealTimeBefore (history : DbHistory) (first second : TxId) : Prop :=
  ∃ endEvent beginEvent,
    endEvent ∈ history.events
    ∧ beginEvent ∈ history.events
    ∧ EventEndsTx endEvent first
    ∧ EventBeginsTx beginEvent second
    ∧ history.rt endEvent.id beginEvent.id

def RealTimeOrderPreserved
    (history : DbHistory)
    (order : List TxId)
    : Prop :=
  ∀ first second,
    TxRealTimeBefore history first second ->
    ListOrderedBefore first second order

inductive SerialReplay (history : DbHistory) :
    DatabaseState -> List TxId -> DatabaseState -> Prop where
  | nil (state : DatabaseState) :
      SerialReplay history state [] state
  | cons
      (before middle after : DatabaseState)
      (tx : TxId)
      (rest : List TxId)
      (program : TransactionProgram)
      (result : TransactionResult)
      (programMatches : history.txProgram tx = some program)
      (resultMatches : history.txResult tx = some result)
      (committed : result.status = .committed)
      (step : TransactionStep before program result middle)
      (tail : SerialReplay history middle rest after) :
      SerialReplay history before (tx :: rest) after

def SerializableHistory (history : DbHistory) : Prop :=
  WellFormedDbHistory history
  ∧ ∃ serialOrder,
      serialOrder.Nodup
      ∧ SameCommittedTransactions serialOrder history
      ∧ RealTimeOrderPreserved history serialOrder
      ∧ SerialReplay history history.initial serialOrder history.final

def WriteConflict
    (history : DbHistory)
    (object : DbObject)
    (left right : TxId)
    : Prop :=
  left ≠ right
  ∧ history.transactionCommitted left
  ∧ history.transactionCommitted right
  ∧ (∃ leftWrite, history.eventWritesObject leftWrite left object)
  ∧ (∃ rightWrite, history.eventWritesObject rightWrite right object)

def CommitOrdered
    (history : DbHistory)
    (left right : TxId)
    : Prop :=
  ∃ leftCommit rightCommit,
    leftCommit ∈ history.events
    ∧ rightCommit ∈ history.events
    ∧ EventCommitsTx leftCommit left
    ∧ EventCommitsTx rightCommit right
    ∧ history.rt leftCommit.id rightCommit.id

def FirstCommitterWins (history : DbHistory) : Prop :=
  ∀ object left right,
    WriteConflict history object left right ->
    CommitOrdered history left right ∨ CommitOrdered history right left

def SnapshotIsolationHistory (history : DbHistory) : Prop :=
  WellFormedDbHistory history
  ∧ NoDirtyReads history
  ∧ StatementSnapshotStable history
  ∧ FirstCommitterWins history
  ∧ ∃ commitOrder,
      commitOrder.Nodup
      ∧ SameCommittedTransactions commitOrder history
      ∧ RealTimeOrderPreserved history commitOrder
      ∧ SerialReplay history history.initial commitOrder history.final

def SQLiteDefaultHistory (history : DbHistory) : Prop :=
  SerializableHistory history ∨ SnapshotIsolationHistory history

def SQLiteAllowedHistory
    (isolation : IsolationLevel)
    (history : DbHistory)
    : Prop :=
  match isolation with
  | .serializable => SerializableHistory history
  | .snapshot => SnapshotIsolationHistory history
  | .sqliteDefault => SQLiteDefaultHistory history

end SQLiteFormal
