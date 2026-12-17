import SQLiteFormal.Semantics

namespace SQLiteFormal.ReleaseV1

/-- The statement vocabulary in the first published SQL AST. -/
def IsOriginal : Statement → Prop
  | .schemaIsEmpty => False
  | .select stmt => stmt.orderBy = []
  | .insert _ | .update _ | .delete _ | .createTable _ | .dropTable _ | .renameTable _ _ => True

/-
The following three declarations are the original rules on the shared
statement and database types. In particular failure refers to the original
successful steps. The frozen-release verification checks the definitions of
their shared SQL predicates against the archived sources.
-/
inductive SuccessfulStatementStep :
    DatabaseState -> BoundStatement -> StatementResult -> DatabaseState -> Prop where
  | selectOk
      (before : DatabaseState)
      (stmt : SelectStmt)
      (parameters : List ParameterBinding)
      (rows : List Row)
      (unordered : stmt.orderBy = [])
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

variable {before after : DatabaseState} {bound : BoundStatement} {observed : StatementResult}

theorem successful_toCurrent (h : SuccessfulStatementStep before bound observed after) :
    SQLiteFormal.SuccessfulStatementStep before bound observed after := by
  cases h <;> constructor <;> assumption

theorem successful_ofCurrent (original : IsOriginal bound.statement)
    (h : SQLiteFormal.SuccessfulStatementStep before bound observed after) :
    SuccessfulStatementStep before bound observed after := by
  cases h with
  | schemaIsEmpty => exact False.elim original
  | selectOk _ _ _ sound => exact .selectOk _ _ _ _ original sound
  | insertOk | updateOk | deleteOk | createTableOk | dropTableOk | renameTableOk =>
    constructor <;> assumption

theorem successfulStep_iff (original : IsOriginal bound.statement) :
    SQLiteFormal.SuccessfulStatementStep before bound observed after ↔
      SuccessfulStatementStep before bound observed after :=
  ⟨successful_ofCurrent original, successful_toCurrent⟩

theorem canSucceed_iff (original : IsOriginal bound.statement) :
    SQLiteFormal.StatementCanSucceed before bound ↔ StatementCanSucceed before bound := by
  constructor
  · rintro ⟨result, after, step⟩
    exact ⟨result, after, successful_ofCurrent original step⟩
  · rintro ⟨result, after, step⟩
    exact ⟨result, after, successful_toCurrent step⟩

/-- Each outcome of every original statement has the same result and physical
successor in both semantics. Failed statements preserve state in both, with
the same admissible error whenever success is impossible. -/
theorem statementStep_iff (original : IsOriginal bound.statement) :
    SQLiteFormal.StatementStep before bound observed after ↔
      StatementStep before bound observed after := by
  constructor
  · intro h
    cases h with
    | succeeded step => exact .succeeded (successful_ofCurrent original step)
    | failedNoChange error impossible =>
      exact .failedNoChange _ _ error (fun h => impossible ((canSucceed_iff original).mpr h))
  · intro h
    cases h with
    | succeeded step => exact .succeeded (successful_toCurrent step)
    | failedNoChange error impossible =>
      exact .failedNoChange _ _ error (fun h => impossible ((canSucceed_iff original).mp h))

end SQLiteFormal.ReleaseV1
