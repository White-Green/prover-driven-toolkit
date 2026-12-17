import SQLiteFormal.Progress
import SQLiteFormal.Transaction

namespace SQLiteFormal.Transactions

/-- The row is present with every cell unchanged, including values the reader
    did not project. This does not depend on SQLite's result ordering. -/
def Present (db : DatabaseState) (name : TableName) (row : Row) : Prop :=
  ∃ t, db.table? name = some t ∧ row ∈ t.rows

/-- The statement does not address this existing row for modification.
    Schema changes require separate migration reasoning. -/
def OutsideWrite (name : TableName) (row : Row) (sql : BoundStatement) : Prop :=
  match sql.statement with
  | .schemaIsEmpty | .select _ | .insert _ => True
  | .update q => q.table ≠ name ∨ rowMatches sql.parameters q.whereExpr row = .ok false
  | .delete q => q.table ≠ name ∨ rowMatches sql.parameters q.whereExpr row = .ok false
  | _ => False

def RowFrame (before after : DatabaseState) (trace : List StatementExecution) : Prop :=
  ∀ name row, Present before name row →
    (∀ step ∈ trace, OutsideWrite name row step.statement) → Present after name row

private theorem updateKeeps {parameters : List ParameterBinding} {q : UpdateStmt}
    {rows out : List Row} {changed : Nat} {row : Row}
    (miss : rowMatches parameters q.whereExpr row = .ok false)
    (run : updateRows parameters q rows = .ok (out, changed))
    (mem : row ∈ rows) : row ∈ out := by
  induction rows generalizing out changed with
  | nil => cases mem
  | cons first rest ih =>
    rw [updateRows] at run
    cases hit : rowMatches parameters q.whereExpr first with
    | error => simp [hit, Bind.bind, Except.bind] at run
    | ok flag =>
      cases tail : updateRows parameters q rest with
      | error => simp [hit, tail, Bind.bind, Except.bind] at run
      | ok pair =>
        obtain ⟨next, count⟩ := pair
        cases flag
        · simp [hit, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at run
          rw [← run.1]
          rcases List.mem_cons.mp mem with same | later
          · exact List.mem_cons.mpr (.inl same)
          · exact List.mem_cons_of_mem _ (ih tail later)
        · have later : row ∈ rest := (List.mem_cons.mp mem).resolve_left (by
            intro same
            rw [same, hit] at miss
            cases miss)
          cases assign : evaluateAssignments parameters q.assignments first <;>
            simp [hit, tail, assign, Bind.bind, Except.bind, Pure.pure, Except.pure] at run
          rw [← run.1]
          exact List.mem_cons_of_mem _ (ih tail later)

private theorem deleteKeeps {parameters : List ParameterBinding} {predicate : Option Expr}
    {rows out : List Row} {changed : Nat} {row : Row}
    (miss : rowMatches parameters predicate row = .ok false)
    (run : deleteRows parameters predicate rows = .ok (out, changed))
    (mem : row ∈ rows) : row ∈ out := by
  induction rows generalizing out changed with
  | nil => cases mem
  | cons first rest ih =>
    rw [deleteRows] at run
    cases hit : rowMatches parameters predicate first with
    | error => simp [hit, Bind.bind, Except.bind] at run
    | ok flag =>
      cases tail : deleteRows parameters predicate rest with
      | error => simp [hit, tail, Bind.bind, Except.bind] at run
      | ok pair =>
        obtain ⟨next, count⟩ := pair
        cases flag <;>
          simp [hit, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at run
        · rw [← run.1]
          rcases List.mem_cons.mp mem with same | later
          · exact List.mem_cons.mpr (.inl same)
          · exact List.mem_cons_of_mem _ (ih tail later)
        · rw [← run.1]
          apply ih tail
          exact (List.mem_cons.mp mem).resolve_left (by
            intro same
            rw [same, hit] at miss
            cases miss)

private theorem replaceKeeps {db : DatabaseState} {key name : TableName}
    {row : Row} {table : TableState} {rows : List Row}
    (found : db.table? key = some table) (present : Present db name row)
    (same : key = name → row ∈ table.rows → row ∈ rows) :
    Present { db with tables := replaceTable db.tables key {table with rows} } name row := by
  obtain ⟨old, lookup, mem⟩ := present
  refine ⟨_, DatabaseState.replacing_lookup lookup, ?_⟩
  split
  · rename_i h
    subst name
    rw [found] at lookup
    cases lookup
    exact same rfl mem
  · exact mem

theorem _root_.SQLiteFormal.StatementStep.preservesRow
    (step : StatementStep db sql observed after)
    (present : Present db name row) (outside : OutsideWrite name row sql) :
    Present after name row := by
  cases step with
  | failedNoChange => exact present
  | succeeded h =>
    cases h with
    | schemaIsEmpty | selectOk => exact present
    | insertOk _ _ _ _ effect =>
      obtain ⟨_, _, found, _, _, _, rfl, _⟩ := effect
      exact replaceKeeps found present fun _ h => List.mem_append.mpr (.inl h)
    | updateOk _ _ _ _ effect =>
      obtain ⟨_, _, found, _, _, _, run, rfl, _⟩ := effect
      exact replaceKeeps found present fun h => updateKeeps (outside.resolve_left (fun neq => neq h)) run
    | deleteOk _ _ _ _ effect =>
      obtain ⟨_, _, found, _, run, rfl, _⟩ := effect
      exact replaceKeeps found present fun h => deleteKeeps (outside.resolve_left (fun neq => neq h)) run
    | createTableOk | dropTableOk | renameTableOk => exact outside.elim

/-- Any adaptive transaction preserves all pre-existing rows outside the
    actual predicates of its issued UPDATE and DELETE statements. -/
theorem Runs.rowFrame (run : Runs program before result after trace) :
    RowFrame before after trace := by
  induction run with
  | pure | abort => exact fun _ _ h _ => h
  | step _ _ _ _ _ _ _ _ step _ ih =>
    intro name row present outside
    exact ih name row (step.preservesRow present (outside _ (List.mem_cons_self ..)))
      fun e h => outside e (List.mem_cons_of_mem _ h)

end SQLiteFormal.Transactions
