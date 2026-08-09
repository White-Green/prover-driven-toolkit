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
  match selectRows
      { schema :=
          { name := "semantic_cases"
            columns := [
              { name := "id"
                affinity := .integer
                notNull := true
                primaryKey := true }
            ] }
        rows := [{ cells := [("id", .integer 1)] }] }
      [] ordered with
  | .error (.unsupported _) => pure ()
  | .error error =>
      fail "formal ORDER BY rejection" s!"expected unsupported, got {repr error}"
  | .ok _ =>
      fail "formal ORDER BY rejection" "unsupported statement returned rows"
  expectUnsupported "runtime ORDER BY rejection" <|
    ← Runtime.executeStatement connection { statement := .select ordered }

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
