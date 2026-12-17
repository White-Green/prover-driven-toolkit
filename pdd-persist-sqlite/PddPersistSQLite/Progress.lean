import PddPersistSQLite.Contracts
import PddPersistSQLite.Format
import SQLiteFormal.Progress

namespace PddPersistSQLite.Service

open SQLiteFormal

variable {α β : Type} {p : TransactionProgram α} {k : α → TransactionProgram β}
  {before middle after : DatabaseState} {a : α} {b : β}

/-- A constructive success path for the actual SQL continuation. The image
    is an input to the judgement. No service or clock assumption is needed. -/
def CanReturn (program : TransactionProgram α) (before : DatabaseState)
    (value : α) (after : DatabaseState) : Prop :=
  ∃ trace, TransactionProgramRuns program before (.ok value) after trace

def CanCommit (program : TransactionProgram α) (before : DatabaseState) : Prop :=
  ∃ value after, CanReturn program before value after

theorem CanReturn.canCommit (h : CanReturn p before a after) : CanCommit p before :=
  ⟨a, after, h⟩

theorem CanReturn.pure (value : α) (db : DatabaseState) :
    CanReturn (.pure value) db value db :=
  ⟨[], .pure value db⟩

theorem CanReturn.step {stmt : BoundStatement} {next : StatementResult → TransactionProgram α}
    {result : StatementResult} (step : StatementStep before stmt result middle)
    (rest : CanReturn (next result) middle a after) :
    CanReturn (.step stmt next) before a after := by
  obtain ⟨tail, run⟩ := rest
  exact ⟨_ :: tail, .step _ _ _ _ _ _ _ _ step run⟩

theorem CanReturn.bind (first : CanReturn p before a middle)
    (rest : CanReturn (k a) middle b after) :
    CanReturn (p >>= k) before b after := by
  obtain ⟨xs, run⟩ := first
  obtain ⟨ys, tail⟩ := rest
  refine ⟨xs ++ ys, ?_⟩
  induction p generalizing before xs with
  | pure => cases run; exact tail
  | abort => cases run
  | step stmt next ih =>
    cases run with
    | step _ _ _ _ _ observed _ _ statement continuation =>
      exact .step _ _ _ _ _ _ _ _ statement (ih observed _ continuation)

theorem CanReturn.bind_iff : CanReturn (p >>= k) before b after ↔
    ∃ a middle, CanReturn p before a middle ∧ CanReturn (k a) middle b after := by
  constructor
  · rintro ⟨_, path⟩
    obtain ⟨x, mid, left, right, first, last, _⟩ := TransactionProgramRuns.splitBind p k path
    exact ⟨x, mid, ⟨left, first⟩, ⟨right, last⟩⟩
  · rintro ⟨_, _, first, last⟩
    exact first.bind last

/-- A per-iteration invariant may depend on the remaining work, accumulator
    and working database. This proves completion of the actual Lean loop. -/
theorem CanReturn.forIn (items : List α) (initial : β)
    (body : α → β → TransactionProgram (ForInStep β))
    (inv : List α → β → DatabaseState → Prop)
    (start : inv items initial before)
    (advance : ∀ x xs acc db, inv (x :: xs) acc db →
      ∃ next image, CanReturn (body x acc) db (.yield next) image ∧ inv xs next image) :
    ∃ final image, CanReturn (ForIn.forIn items initial body) before final image ∧
      inv [] final image := by
  induction items generalizing initial before with
  | nil => exact ⟨_, _, .pure _ _, start⟩
  | cons x xs ih =>
    obtain ⟨next, db, step, more⟩ := advance _ _ _ _ start
    obtain ⟨final, image, tail, finish⟩ := ih next more
    refine ⟨final, image, ?_, finish⟩
    rw [List.forIn_cons, CanReturn.bind_iff]
    exact ⟨_, db, step, tail⟩

theorem CanReturn.execute {stmt : BoundStatement} {result : StatementResult}
    (step : SuccessfulStatementStep before stmt result after)
    (operation : PddPersist.FailureOperation := .execute) :
    CanReturn (TransactionProgram.execute stmt operation) before result after := by
  apply CanReturn.step (.succeeded step)
  cases step <;> exact .pure _ _

theorem CanReturn.committed (h : CanReturn p before a after) (mode : TransactionMode) :
    Committed (.transaction mode p) before a after := by
  obtain ⟨_, run⟩ := h
  exact ⟨_, .transaction _ _ _ _ _ _ run⟩

theorem CanReturn.healthy (h : CanReturn p before a after) {store : StoreModel}
    (laws : DurabilityLaws store) (mode : TransactionMode) :
    store.run (.transaction mode p) before (.ok a) after :=
  laws.healthy (h.committed mode)

theorem CanCommit.healthy (h : CanCommit p before) {store : StoreModel}
    (laws : DurabilityLaws store) (mode : TransactionMode) :
    ∃ value after, store.run (.transaction mode p) before (.ok value) after := by
  obtain ⟨_, _, path⟩ := h
  exact ⟨_, _, path.healthy laws mode⟩

theorem CanCommit.execute_iff (stmt : BoundStatement) (db : DatabaseState)
    (operation : PddPersist.FailureOperation := .execute) :
    CanCommit (TransactionProgram.execute stmt operation) db ↔ StatementCanSucceed db stmt := by
  constructor
  · rintro ⟨_, _, _, run⟩
    cases run with
    | step _ _ _ _ _ _ _ _ step rest =>
      cases step with
      | succeeded h => exact ⟨_, _, h⟩
      | failedNoChange => cases rest
  · rintro ⟨_, _, step⟩
    exact (CanReturn.execute step operation).canCommit

theorem not_canCommit_abort (failure : PddPersist.Failure) (db : DatabaseState) :
    ¬ CanCommit (.abort failure : TransactionProgram α) db := by
  rintro ⟨_, _, _, run⟩
  cases run

theorem CanReturn.createTable {table : TableSchema}
    (valid : DatabaseStateWellFormed before)
    (fresh : table.name ∉ before.schema.tables.map TableSchema.name)
    (columns : (table.columns.map ColumnSchema.name).Nodup)
    (references : ∀ fk ∈ table.foreignKeys,
      ∃ target, before.table? fk.referencedTable = some target)
    (operation : PddPersist.FailureOperation := .migrate) :
    CanReturn (TransactionProgram.execute {statement := .createTable table} operation)
      before (.changed 0) (before.withEmptyTable table) :=
  CanReturn.execute (.createTableOk _ _ _ _
    (DatabaseState.createTable valid fresh columns references)) operation

theorem CanReturn.dropTable {name : TableName} {table : TableState}
    (valid : DatabaseStateWellFormed before) (found : before.table? name = some table)
    (isolated : before.Unreferenced name)
    (operation : PddPersist.FailureOperation := .migrate) :
    CanReturn (TransactionProgram.execute {statement := .dropTable name} operation)
      before (.changed 0) (before.withoutTable name) :=
  CanReturn.execute (.dropTableOk _ _ _ _
    (DatabaseState.dropTable valid found isolated)) operation

theorem CanReturn.selectAll {table : TableSchema} {physical : TableState}
    (valid : DatabaseStateWellFormed before) (found : before.table? table.name = some physical)
    (schema : physical.schema = table) (nonempty : table.columns ≠ [])
    (ordered : ∀ row ∈ physical.rows, row.cells.map Prod.fst = physical.schema.columns.map ColumnSchema.name)
    (operation : PddPersist.FailureOperation := .execute) :
    CanReturn (TransactionProgram.execute {statement := .select (DatabaseState.selectAll table)} operation)
      before (.selected (table.columns.map ColumnSchema.name) physical.rows) before :=
  CanReturn.execute (.selectOk _ _ _ _
    (DatabaseState.readTable valid found schema nonempty ordered)) operation

theorem CanReturn.insertRow {name : TableName} {table : TableState} {row : Row}
    (valid : DatabaseStateWellFormed before) (found : before.table? name = some table)
    (accepted : before.AcceptsRow table row)
    (operation : PddPersist.FailureOperation := .execute) :
    CanReturn (TransactionProgram.execute {statement := .insert (DatabaseState.insertValues name row)} operation)
      before (.changed 1) (before.withRow name table row) :=
  CanReturn.execute (.insertOk _ _ _ _ _
    (DatabaseState.insertRow valid found accepted)) operation

/-- The canonical one-row physical format marker, independent of all
    application tables. More elaborate marker layouts can use `execute`. -/
def formatTable (version : PddPersist.FormatVersion) : TableState :=
  ⟨metadataTable, [⟨[("singleton_id", .integer metadataSingletonId),
                    ("format_version", .integer version)]⟩]⟩

def setFormat (db : DatabaseState) (version : PddPersist.FormatVersion) : DatabaseState :=
  {db with tables := replaceTable db.tables metadataTableName (formatTable version)}

theorem setFormat_lookup {old : PddPersist.FormatVersion}
    (found : before.table? metadataTableName = some (formatTable old))
    (version : PddPersist.FormatVersion) :
    (setFormat before version).table? metadataTableName = some (formatTable version) := by
  simpa [setFormat] using DatabaseState.replacing_lookup (name := metadataTableName)
    (replacement := formatTable version) found

theorem formatTable_valid (version : PddPersist.FormatVersion) :
    TableStateWellFormed (formatTable version) := by
  have distinct : ["singleton_id", "format_version"].Nodup := by decide
  refine ⟨distinct, ?_, ?_⟩
  · intro row mem
    cases List.mem_singleton.mp mem
    refine ⟨distinct, ?_, ?_⟩
    · intro column declared
      simp only [formatTable, metadataTable, List.mem_cons, List.not_mem_nil, or_false] at declared
      rcases declared with rfl | rfl
      · exact ⟨.integer metadataSingletonId, rfl, trivial, by simp⟩
      · exact ⟨.integer version, rfl, trivial, by simp⟩
    · intro cell existsCell
      simp only [List.mem_cons, List.not_mem_nil, or_false] at existsCell
      rcases existsCell with rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · intro column _ _
    exact ⟨by simp, trivial⟩

theorem CanReturn.metadataUpdate {old : PddPersist.FormatVersion}
    (valid : DatabaseStateWellFormed before)
    (found : before.table? metadataTableName = some (formatTable old))
    (isolated : before.Unreferenced metadataTableName)
    (version : PddPersist.FormatVersion)
    (operation : PddPersist.FailureOperation := .migrate) :
    CanReturn (TransactionProgram.execute (PddPersistSQLite.metadataUpdate version) operation)
      before (.changed 1) (setFormat before version) := by
  apply CanReturn.execute
  apply SuccessfulStatementStep.updateOk
  refine ⟨_, (formatTable version).rows, found, by simp, ?_, ?_, rfl, rfl, ?_⟩
  · intro assignment present
    cases List.mem_singleton.mp present
    trivial
  · intro expr eq
    cases eq
    exact ⟨.inl rfl, trivial⟩
  · exact DatabaseState.replaceStandalone valid found rfl (formatTable_valid version) isolated rfl

theorem CanReturn.metadataInsert
    (valid : DatabaseStateWellFormed before)
    (found : before.table? metadataTableName = some ⟨metadataTable, []⟩)
    (isolated : before.Unreferenced metadataTableName)
    (version : PddPersist.FormatVersion)
    (operation : PddPersist.FailureOperation := .initialize) :
    CanReturn (TransactionProgram.execute (PddPersistSQLite.metadataInsert version) operation)
      before (.changed 1) (setFormat before version) := by
  apply CanReturn.execute
  apply SuccessfulStatementStep.insertOk
  let marker : Row := ⟨[("singleton_id", .integer metadataSingletonId),
                         ("format_version", .integer version)]⟩
  refine ⟨_, marker, found, by simp, ?_, rfl, rfl, rfl, ?_⟩
  · intro assignment present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl <;> trivial
  · exact DatabaseState.replaceStandalone valid found rfl (formatTable_valid version) isolated rfl

theorem CanReturn.requireFormat {version : PddPersist.FormatVersion}
    {supported : List PddPersist.FormatVersion}
    (found : before.table? metadataTableName = some (formatTable version))
    (accepted : version ∈ supported) :
    CanReturn (requireFormatProgram supported) before version before := by
  have sound : SelectResultSound before metadataQuery [] (formatTable version).rows := by
    refine ⟨_, found, by decide, ?_, ?_, rfl⟩
    · intro expr eq
      cases eq
      exact ⟨.inl rfl, trivial⟩
    · simp [metadataQuery]
  apply CanReturn.step (.succeeded (.selectOk _ _ _ _ sound))
  change CanReturn (checkFormatResult supported
    (.selected metadataQuery.projection (formatTable version).rows)) before version before
  have decoded : decodeMetadataVersion
      (.selected metadataQuery.projection (formatTable version).rows) = .ok version := by
    simp [decodeMetadataVersion, formatTable, Row.cell?]
  simp only [checkFormatResult, decoded, if_pos accepted]
  exact .pure _ _

end PddPersistSQLite.Service
