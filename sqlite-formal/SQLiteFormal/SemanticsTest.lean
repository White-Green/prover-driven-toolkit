import SQLiteFormal.Runtime

open SQLiteFormal

private def fail (label message : String) : IO α :=
  throw <| IO.userError s!"{label}: {message}"

private def expectNull
    (label : String)
    (actual : Except Error Value)
    : IO Unit :=
  match actual with
  | .ok .null => pure ()
  | .ok value => fail label s!"expected NULL, got {repr value}"
  | .error error => fail label s!"unexpected error {repr error}"

private def expectInteger
    (label : String)
    (expected : Int)
    (actual : Except Error Value)
    : IO Unit :=
  match actual with
  | .ok (.integer value) =>
      unless value == expected do
        fail label s!"expected {expected}, got {value}"
  | .ok value => fail label s!"expected INTEGER, got {repr value}"
  | .error error => fail label s!"unexpected error {repr error}"

private def expectBool
    (label : String)
    (expected actual : Bool)
    : IO Unit :=
  unless actual == expected do
    fail label s!"expected {expected}, got {actual}"

private def expectExceptBool
    (label : String)
    (expected : Bool)
    (actual : Except Error Bool)
    : IO Unit :=
  match actual with
  | .ok value => expectBool label expected value
  | .error error => fail label s!"unexpected error {repr error}"

private def expectStatementSucceeded
    (label : String)
    (actual : StatementResult)
    : IO Unit :=
  match actual with
  | .changed _ => pure ()
  | .selected _ _ => fail label "expected a changed-row result"
  | .failed error => fail label s!"SQLite failed with {repr error}"

private def expectSelectedCount
    (label : String)
    (expected : Nat)
    (actual : StatementResult)
    : IO Unit :=
  match actual with
  | .selected _ rows =>
      unless rows.length == expected do
        fail label s!"expected {expected} rows, got {rows.length}"
  | .changed _ => fail label "expected selected rows"
  | .failed error => fail label s!"SQLite failed with {repr error}"

private def expectUnsupported
    (label : String)
    (actual : StatementResult)
    : IO Unit :=
  match actual with
  | .failed (.unsupported _) => pure ()
  | .failed error => fail label s!"expected unsupported, got {repr error}"
  | .selected _ _ => fail label "unsupported statement returned rows"
  | .changed _ => fail label "unsupported statement changed rows"

private def checkIds (label : String) (rows : List Row) (expected : List Int) : IO Unit := do
  let ids ← rows.mapM fun row => do
    match row.cell? "id" with
    | some (.integer n) => pure n
    | _ => fail label "missing id"
  unless ids == expected do fail label s!"expected {expected}, got {ids}"

private def insertId (id : Int) : BoundStatement :=
  { statement := .insert {
      table := "semantic_cases"
      values := [("id", .value (.integer id)), ("nullable", .value .null),
                 ("label", .value (.text "order"))] } }

private def adaptive (commit : Bool) : Transactions.Program String Unit := do
  match ← Transactions.Program.executeRaw (insertId 7) with
  | .changed 1 =>
    if commit then pure () else .abort "cancel"
  | _ => .abort "insert failed"

example (db : DatabaseState) :
    Transactions.Runs (Transactions.Program.abort "cancel" : Transactions.Program String Unit)
      db (.error "cancel") db [] := .abort _ _

private def expectConstraintViolation
    (label : String)
    (actual : StatementResult)
    : IO Unit :=
  match actual with
  | .failed (.constraintViolation _) => pure ()
  | .failed error =>
      fail label s!"expected constraint violation, got {repr error}"
  | .selected _ _ =>
      fail label "constraint-violating statement returned rows"
  | .changed _ =>
      fail label "constraint-violating statement changed rows"

private def runtimeDifferentialChecks : IO Unit := do
  let connection ← Runtime.open (System.FilePath.mk ":memory:")
    { journalMode := .memory }
  Runtime.createSchema connection
    { tables := [
        { name := "semantic_cases"
          columns := [
            { name := "id"
              affinity := .integer
              notNull := true
              primaryKey := true },
            { name := "nullable"
              affinity := .integer },
            { name := "label"
              affinity := .text
              notNull := true }
          ] }
      ] }
  expectStatementSucceeded "insert differential row" <|
    ← Runtime.executeStatement connection
      { statement := .insert
          { table := "semantic_cases"
            values := [
              ("id", .value (.integer 1)),
              ("nullable", .value .null),
              ("label", .value (.text "Todo"))
            ] } }
  expectConstraintViolation "duplicate primary key classification" <|
    ← Runtime.executeStatement connection
      { statement := .insert
          { table := "semantic_cases"
            values := [
              ("id", .value (.integer 1)),
              ("nullable", .value .null),
              ("label", .value (.text "Duplicate"))
            ] } }
  expectSelectedCount "SQLite NULL equality" 0 <|
    ← Runtime.executeStatement connection
      { statement := .select
          { table := "semantic_cases"
            projection := ["id"]
            whereExpr := some <|
              .binary .eq
                (.column { column := "nullable" })
                (.value .null) } }
  expectSelectedCount "SQLite NULL OR true" 1 <|
    ← Runtime.executeStatement connection
      { statement := .select
          { table := "semantic_cases"
            projection := ["id"]
            whereExpr := some <|
              .binary .or
                (.column { column := "nullable" })
                (.value (.integer 1)) } }
  expectSelectedCount "SQLite LIKE wildcard" 1 <|
    ← Runtime.executeStatement connection
      { statement := .select
          { table := "semantic_cases"
            projection := ["id"]
            whereExpr := some <|
              .binary .like
                (.column { column := "label" })
                (.value (.text "t%")) } }
  let ordered : SelectStmt :=
    { table := "semantic_cases"
      projection := ["id"]
      orderBy := [{ expr := .column { column := "id" } }] }
  match ← Runtime.runProgram connection .immediate (adaptive false) with
  | .error "cancel" => pure ()
  | _ => fail "adaptive transaction rollback" "unexpected result"
  expectSelectedCount "adaptive write rolled back" 1 <|
    ← Runtime.executeStatement connection {statement := .select ordered}
  match ← Runtime.runProgram connection .immediate (adaptive true) with
  | .ok () => pure ()
  | _ => fail "adaptive transaction commit" "unexpected result"
  expectStatementSucceeded "negative primary key" <|
    ← Runtime.executeStatement connection (insertId (-4))
  let table : TableState :=
      { schema :=
          { name := "semantic_cases"
            columns := [
              { name := "id"
                affinity := .integer
                notNull := true
                primaryKey := true }
            ] }
        rows := [1, 7, -4].map (fun n => { cells := [("id", .integer n)] }) }
  let latest : SelectStmt := {ordered with
    orderBy := [⟨.column {table := some ordered.table, column := "id"}, false⟩]
    limit := some 1}
  for (stmt, expected) in [(ordered, [-4, 1, 7]), (latest, [7])] do
    match selectRows table [] stmt with
    | .ok rows => checkIds "formal ORDER BY" rows expected
    | .error error => fail "formal ORDER BY" (reprStr error)
    match ← Runtime.executeStatement connection {statement := .select stmt} with
    | .selected _ rows => checkIds "native ORDER BY" rows expected
    | _ => fail "native ORDER BY" "missing rows"
  for invalid in [{ordered with orderBy := [⟨.column {column := "nullable"}, true⟩]},
                  {ordered with orderBy := ordered.orderBy ++ ordered.orderBy}] do
    match selectRows table [] invalid with
    | .error (.unsupported _) => pure ()
    | _ => fail "formal ORDER BY rejection" "expected unsupported"
    expectUnsupported "runtime ORDER BY rejection" <|
      ← Runtime.executeStatement connection {statement := .select invalid}
  for n in [(-9223372036854775808 : Int), 9223372036854775807] do
    expectStatementSucceeded "int64 endpoint" (← Runtime.executeStatement connection (insertId n))
  for n in [(-9223372036854775809 : Int), 9223372036854775808] do
    match ← Runtime.executeStatement connection (insertId n) with
    | .failed (.typeMismatch _) => pure ()
    | _ => fail "out of range" "integer overflow did not report a type mismatch"
  let value := "a\x00日本語\x00b"
  expectStatementSucceeded "embedded NUL insert" (← Runtime.executeStatement connection {
    statement := .insert {
      table := "semantic_cases"
      values := [("id", .value (.integer 42)), ("label", .parameter "text")] }
    parameters := [⟨"text", .text value⟩] })
  match ← Runtime.executeStatement connection { statement := .select {
      table := "semantic_cases", projection := ["label"]
      whereExpr := some (.binary .eq (.column {column := "label"}) (.value (.text value))) } } with
  | .selected _ [{ cells := [("label", .text actual)] }] =>
    unless actual == value do fail "embedded NUL roundtrip" "SQLite text truncated"
  | _ => fail "embedded NUL lookup" "expected exactly one matching TEXT row"
  expectSelectedCount "short text is distinct" 0 <| ← Runtime.executeStatement connection {
    statement := .select {
      table := "semantic_cases", projection := ["id"]
      whereExpr := some (.binary .eq (.column {column := "label"}) (.value (.text "a"))) } }
  let shift := fun (op : BinaryOp) (delta : Int) (whereExpr : Option Expr) =>
    ({ statement := .update {
       table := "semantic_cases"
       assignments := [("id", .binary op (.column {column := "id"}) (.value (.integer delta)))]
       whereExpr } } : BoundStatement)
  expectUnsupported "unit shift without transaction" <|
    ← Runtime.executeStatement connection (shift .add 1 none)
  Runtime.withTransaction connection .immediate fun tx => do
    for op in [BinaryOp.add, .sub] do
      match ← tx.execute (shift op 1 none) with
      | .failed (.typeMismatch _) => pure ()
      | _ => fail "unit shift" "expected guarded overflow on one row to stop the whole statement"
    expectUnsupported "unsupported arithmetic" <| ← tx.execute (shift .add 2 none)
    let byId := fun (id : Int) =>
      some (Expr.binary .eq (.column {column := "id"}) (.value (.integer id)))
    for (op, id) in [(BinaryOp.add, (42 : Int)), (.sub, 43)] do
      match ← tx.execute (shift op 1 (byId id)) with
      | .changed 1 => pure ()
      | _ => fail "unit shift" "the range check must respect the WHERE clause"
    match ← tx.execute {statement := .select ordered} with
    | .selected _ rows =>
      checkIds "unit shifts" rows [-9223372036854775808, -4, 1, 7, 42, 9223372036854775807]
    | _ => fail "unit shifts" "unexpected readback"

private def runtimeConfigurationChecks : IO Unit := do
  let rejected ←
    try
      let _ ← Runtime.open (System.FilePath.mk ":memory:")
      pure false
    catch _ =>
      pure true
  unless rejected do
    fail "runtime configuration verification"
      "accepted WAL although the in-memory database retained MEMORY mode"

def main : IO Unit := do
  expectNull "NULL equality" <| evalBinary .eq .null .null
  expectNull "NULL inequality" <| evalBinary .ne .null (.integer 1)
  expectNull "NOT NULL" <| evalUnary .not .null
  expectInteger "NULL AND false" 0 <|
    evalBinary .and .null (.integer 0)
  expectNull "NULL AND true" <|
    evalBinary .and .null (.integer 1)
  expectInteger "NULL OR true" 1 <|
    evalBinary .or .null (.integer 1)
  expectNull "NULL OR false" <|
    evalBinary .or .null (.integer 0)
  expectInteger "LIKE percent wildcard" 1 <|
    evalBinary .like (.text "pdd-toolkit") (.text "pdd%")
  expectInteger "LIKE underscore wildcard" 1 <|
    evalBinary .like (.text "todo") (.text "t_do")
  expectInteger "LIKE ASCII case folding" 1 <|
    evalBinary .like (.text "Todo") (.text "t%")
  expectExceptBool "WHERE excludes UNKNOWN" false <|
    (rowMatches [] (some (.binary .eq (.value .null) (.value .null)))
      { cells := [] })
  runtimeConfigurationChecks
  runtimeDifferentialChecks
  IO.println "sqlite-formal semantics tests passed"
