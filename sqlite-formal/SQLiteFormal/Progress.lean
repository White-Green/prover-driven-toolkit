import SQLiteFormal.Semantics

namespace SQLiteFormal.DatabaseState

variable {db : DatabaseState} {table : TableSchema} {name : TableName}
  {old replacement : TableState}

/-- The physical successor used by CREATE TABLE. -/
def withEmptyTable (db : DatabaseState) (schema : TableSchema) : DatabaseState :=
  { schema := ⟨db.schema.tables ++ [schema]⟩
    tables := db.tables ++ [(schema.name, ⟨schema, []⟩)] }

theorem lookup_append {value : TableState} (found : db.table? name = some value)
    (extra : TableSchema) : (db.withEmptyTable extra).table? name = some value := by
  unfold table? at *
  rw [withEmptyTable, List.find?_append]
  cases h : db.tables.find? (fun entry => entry.fst == name) <;> simp_all

private theorem appendFresh {xs : List String} (uniq : xs.Nodup) (fresh : name ∉ xs) :
    (xs ++ [name]).Nodup := by
  refine List.nodup_append.mpr ⟨uniq, by simp, ?_⟩
  intro a mem b only same
  have : b = name := List.mem_singleton.mp only
  exact fresh ((same.trans this) ▸ mem)

/-- Construct the whole state transition from facts about the input and
    table definition. No well-formedness premise about the output is needed. -/
theorem createTable (valid : DatabaseStateWellFormed db)
    (fresh : table.name ∉ db.schema.tables.map TableSchema.name)
    (columns : (table.columns.map ColumnSchema.name).Nodup)
    (references : ∀ fk ∈ table.foreignKeys,
      ∃ target, db.table? fk.referencedTable = some target) :
    CreateTableEffect db table (db.withEmptyTable table) := by
  obtain ⟨schemas, names, present, declared, keys⟩ := valid
  have absent : table.name ∉ db.tables.map Prod.fst := by
    intro h
    obtain ⟨⟨n, t⟩, mem, eq⟩ := List.mem_map.mp h
    obtain ⟨same, reg, _⟩ := declared n t mem
    exact fresh (List.mem_map.mpr ⟨_, reg, same.symm.trans eq⟩)
  have missing : db.tables.find? (fun entry => entry.fst == table.name) = none := by
    apply List.find?_eq_none.mpr
    intro e mem same
    exact absent (List.mem_map.mpr ⟨_, mem, beq_iff_eq.mp same⟩)
  have empty : TableStateWellFormed ⟨table, []⟩ :=
    ⟨columns, by simp, fun _ _ _ => trivial⟩
  refine ⟨by simp [table?, missing], ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro sch mem eq
    exact fresh (List.mem_map.mpr ⟨_, mem, eq⟩)
  · simpa [withEmptyTable] using appendFresh schemas fresh
  · simpa [withEmptyTable] using appendFresh names absent
  · intro sch mem
    rcases List.mem_append.mp mem with existed | added
    · obtain ⟨value, found, same, wf⟩ := present sch existed
      exact ⟨_, lookup_append found table, same, wf⟩
    · obtain rfl := List.mem_singleton.mp added
      exact ⟨⟨_, []⟩, by simp [table?, withEmptyTable, List.find?_append, missing], rfl, empty⟩
  · intro n t mem
    rcases List.mem_append.mp mem with existed | added
    · obtain ⟨same, saved, wf⟩ := declared n t existed
      exact ⟨same, List.mem_append_left _ saved, wf⟩
    · cases List.mem_singleton.mp added
      exact ⟨rfl, List.mem_append_right _ (List.mem_singleton_self _), empty⟩
  · intro n t mem fk used
    rcases List.mem_append.mp mem with existed | added
    · obtain ⟨target, found, rows⟩ := keys n t existed fk used
      exact ⟨_, lookup_append found table, rows⟩
    · cases List.mem_singleton.mp added
      obtain ⟨target, found⟩ := references fk used
      exact ⟨_, lookup_append found table, by simp⟩

/-- Metadata may be changed independently of user data when no foreign
    key targets it and its own schema has no outgoing references. -/
def Unreferenced (db : DatabaseState) (name : TableName) : Prop :=
  ∀ schema ∈ db.schema.tables, ∀ fk ∈ schema.foreignKeys, fk.referencedTable ≠ name

theorem Unreferenced.withEmptyTable (h : db.Unreferenced name)
    (safe : ∀ fk ∈ table.foreignKeys, fk.referencedTable ≠ name) :
    (db.withEmptyTable table).Unreferenced name := by
  intro schema registered fk used
  rcases List.mem_append.mp registered with prior | new
  · exact h schema prior fk used
  · cases List.mem_singleton.mp new
    exact safe fk used

theorem replacing_lookup {key : TableName} {value : TableState}
    (found : db.table? key = some value) :
    ({db with tables := replaceTable db.tables name replacement}).table? key =
      some (if key = name then replacement else value) := by
  unfold table? at *
  generalize db.tables = tables at *
  induction tables with
  | nil => simp at found
  | cons e rest ih =>
    obtain ⟨n, t⟩ := e
    by_cases hit : n = key
    · subst n
      simp at found
      subst t
      by_cases same : key = name
      · subst key; simp [replaceTable]
      · simp [replaceTable, same]
    · by_cases same : n = name
      · subst n
        simpa [replaceTable, hit] using ih (by simpa [hit] using found)
      · simpa [replaceTable, same, hit] using ih (by simpa [hit] using found)

theorem mem_of_lookup (found : db.table? name = some old) : (name, old) ∈ db.tables := by
    unfold table? at found
    cases h : db.tables.find? (fun entry => entry.fst == name) with
    | none => simp [h] at found
    | some e =>
      have same : e.fst = name := by simpa using List.find?_some h
      obtain ⟨key, value⟩ := e
      simp at same
      subst key
      simp [h] at found
      subst value
      exact List.mem_of_find?_eq_some h

private theorem replacePreserving (valid : DatabaseStateWellFormed db)
    (found : db.table? name = some old) (compatible : replacement.schema = old.schema)
    (contents : TableStateWellFormed replacement)
    (references : ForeignKeysHold {db with tables := replaceTable db.tables name replacement}) :
    DatabaseStateWellFormed {db with tables := replaceTable db.tables name replacement} := by
  obtain ⟨schemas, names, present, declared, _⟩ := valid
  have mem := mem_of_lookup found
  have unchanged :
      (replaceTable db.tables name replacement).map Prod.fst = db.tables.map Prod.fst := by
    rw [replaceTable, List.map_map]
    apply List.map_congr_left
    intro e _
    by_cases same : e.1 = name <;> simp [Function.comp, same]
  refine ⟨schemas, unchanged.symm ▸ names, ?_, ?_, references⟩
  · intro sch registered
    obtain ⟨t, lookup, same, wf⟩ := present sch registered
    refine ⟨_, replacing_lookup lookup, ?_, ?_⟩
    · split
      · rename_i eq
        rw [eq, found] at lookup
        cases lookup
        exact compatible.trans same
      · exact same
    · split <;> assumption
  · intro n t existsTable
    obtain ⟨entry, h, eq⟩ := List.mem_map.mp existsTable
    split at eq
    · cases eq
      obtain ⟨same, reg, _⟩ := declared _ _ mem
      exact ⟨same.trans (congrArg TableSchema.name compatible.symm), compatible.symm ▸ reg, contents⟩
    · subst entry
      exact declared n t h

theorem replaceStandalone (valid : DatabaseStateWellFormed db)
    (found : db.table? name = some old) (compatible : replacement.schema = old.schema)
    (contents : TableStateWellFormed replacement)
    (noIncoming : db.Unreferenced name) (noOutgoing : replacement.schema.foreignKeys = []) :
    DatabaseStateWellFormed {db with tables := replaceTable db.tables name replacement} := by
  apply replacePreserving valid found compatible contents
  obtain ⟨_, _, _, declared, keys⟩ := valid
  · intro n t existsTable fk used
    obtain ⟨entry, h, eq⟩ := List.mem_map.mp existsTable
    split at eq
    · cases eq
      simp [noOutgoing] at used
    · subst entry
      obtain ⟨target, lookup, rows⟩ := keys n t h fk used
      have distinct := noIncoming t.schema (declared _ _ h).2.1 fk used
      exact ⟨target, by simpa [distinct] using
        replacing_lookup (name := name) (replacement := replacement) lookup, rows⟩

def withoutTable (db : DatabaseState) (name : TableName) : DatabaseState :=
  ⟨⟨removeTableSchema db.schema.tables name⟩, removeTable db.tables name⟩

theorem lookup_remove {key : TableName} (different : key ≠ name) :
    (db.withoutTable name).table? key = db.table? key := by
  simp only [table?, withoutTable, removeTable, List.find?_filter]
  have same : (fun e : TableName × TableState => decide ((e.fst != name) = true ∧ (e.fst == key) = true)) =
      (fun e => e.fst == key) := by
    funext e
    by_cases h : e.fst = key <;> simp [h, different]
  rw [same]

/-- Drop a leaf in the foreign-key graph. Repeating this in reverse
    dependency order preserves all remaining tables and their constraints. -/
theorem dropTable (valid : DatabaseStateWellFormed db) (found : db.table? name = some old)
    (isolated : db.Unreferenced name) :
    DropTableEffect db name (db.withoutTable name) := by
  obtain ⟨schemas, names, present, declared, keys⟩ := valid
  refine ⟨by simp [hasTable, found], rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact schemas.sublist (List.filter_sublist.map _)
  · exact names.sublist (List.filter_sublist.map _)
  · intro sch mem
    obtain ⟨saved, distinct⟩ := List.mem_filter.mp mem
    obtain ⟨t, seen, same, ok⟩ := present sch saved
    have other : sch.name ≠ name := by simpa using distinct
    exact ⟨t, (lookup_remove other).trans seen, same, ok⟩
  · intro n t mem
    obtain ⟨saved, different⟩ := List.mem_filter.mp mem
    obtain ⟨same, reg, ok⟩ := declared n t saved
    exact ⟨same, List.mem_filter.mpr ⟨reg, by simpa [same] using different⟩, ok⟩
  · intro n t mem fk used
    have saved := (List.mem_filter.mp mem).1
    obtain ⟨target, seen, rows⟩ := keys n t saved fk used
    have other := isolated _ (declared n t saved).2.1 fk used
    exact ⟨_, (lookup_remove other).trans seen, rows⟩

private theorem cellOfMem {cells : List (ColumnName × Value)}
    (distinct : (cells.map Prod.fst).Nodup) {pair} (mem : pair ∈ cells) :
    (Row.mk cells).cell? pair.1 = some pair.2 := by
  induction cells with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨unique, rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | later
    · simp [Row.cell?]
    · have other : x.1 ≠ pair.1 := fun eq =>
        unique (List.mem_map.mpr ⟨_, later, eq.symm⟩)
      simpa [Row.cell?, other] using ih rest later

private theorem projectSame (row : Row) (cells : List (ColumnName × Value))
    (read : ∀ pair ∈ cells, row.cell? pair.1 = some pair.2) :
    projectRow (cells.map Prod.fst) row = .ok ⟨cells⟩ := by
  unfold projectRow
  suffices h : (cells.map Prod.fst).mapM (m := Except Error) (fun column =>
      match row.cell? column with
      | some value => pure (column, value)
      | none => throw (.unknownColumn "" column)) = .ok cells by
    exact congrArg (fun r : Except Error (List (ColumnName × Value)) => do
      let fields ← r
      pure (Row.mk fields)) h
  induction cells with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.mapM_cons, read x List.mem_cons_self,
      ih (fun _ h => read _ (List.mem_cons_of_mem _ h))]
    rfl

def selectAll (schema : TableSchema) : SelectStmt :=
  {table := schema.name, projection := schema.columns.map ColumnSchema.name}

/-- Full-row reads in schema order. No assumption about the order of rows
    across executions is made. The witness is for this particular image. -/
theorem readTable (valid : DatabaseStateWellFormed db)
    (found : db.table? table.name = some old) (schema : old.schema = table)
    (columns : table.columns ≠ [])
    (ordered : ∀ row ∈ old.rows, row.cells.map Prod.fst = old.schema.columns.map ColumnSchema.name) :
    SelectResultSound db (selectAll table) [] old.rows := by
  rw [schema] at ordered
  have well := (valid.2.2.2.1 _ _ (mem_of_lookup found)).2.2
  have nonempty : (selectAll table).projection ≠ [] := by simp [selectAll, columns]
  refine ⟨old, found, nonempty, by simp [selectAll], by simp [selectAll], ?_⟩
  have aux (xs acc : List Row) :
      List.filterAuxM (rowMatches [] none) xs acc = .ok (xs.reverse ++ acc) := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      change List.filterAuxM (rowMatches [] none) xs (x :: acc) = _
      simp [ih]
  have filter (xs : List Row) : xs.filterM (rowMatches [] none) = .ok xs := by
    unfold List.filterM
    rw [aux, List.append_nil]
    change Except.ok xs.reverse.reverse = Except.ok (ε := Error) xs
    rw [List.reverse_reverse]
  have projected (xs : List Row) (sub : xs ⊆ old.rows) :
      xs.mapM (projectRow (selectAll table).projection) = .ok xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have mem : x ∈ old.rows := sub List.mem_cons_self
      have matched : projectRow (selectAll table).projection x = .ok x := by
        rw [show (selectAll table).projection = x.cells.map Prod.fst from (ordered x mem).symm]
        exact projectSame x x.cells fun _ h => cellOfMem (well.2.1 x mem).1 h
      rw [List.mapM_cons, matched, ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
      rfl
  unfold selectRows
  simp only [List.isEmpty_iff, nonempty, if_false]
  rw [show (selectAll table).whereExpr = none from rfl, filter]
  change (do
    let rows ← old.rows.mapM (projectRow (selectAll table).projection)
    pure rows) = Except.ok old.rows
  rw [projected _ (List.Subset.refl _)]
  rfl

/-- Input-side checks for inserting a row of literals. Foreign keys refer
    to rows that already exist, including earlier inserts in the transaction. -/
structure AcceptsRow (db : DatabaseState) (table : TableState) (row : Row) : Prop where
  nonempty : row.cells ≠ []
  names : (row.cells.map Prod.fst).Nodup
  conforms : ∀ column ∈ table.schema.columns, CellConforms row column
  declared : ∀ cell ∈ row.cells, ∃ column ∈ table.schema.columns, column.name = cell.fst
  distinct : ∀ column ∈ table.schema.columns,
    (column.primaryKey = true ∨ column.unique = true) →
    ∀ other ∈ table.rows, ∀ left right,
      other.cell? column.name = some left → row.cell? column.name = some right → left ≠ right
  references : ∀ fk ∈ table.schema.foreignKeys,
    ∃ target, db.table? fk.referencedTable = some target ∧
      ∃ witness ∈ target.rows, RowsMatchColumns row fk.columns witness fk.referencedColumns

def withRow (db : DatabaseState) (name : TableName) (table : TableState) (row : Row) : DatabaseState :=
  {db with tables := replaceTable db.tables name {table with rows := table.rows ++ [row]}}

def insertValues (name : TableName) (row : Row) : InsertStmt :=
  {table := name, values := row.cells.map fun cell => (cell.1, .value cell.2)}

variable {row : Row}

private theorem distinct_append {column : ColumnName} {rows : List Row}
    (previous : ValuesDistinctForColumn column rows)
    (fresh : ∀ other ∈ rows, ∀ left right,
      other.cell? column = some left → row.cell? column = some right → left ≠ right) :
    ValuesDistinctForColumn column (rows ++ [row]) := by
  induction rows with
  | nil => exact ⟨by simp, trivial⟩
  | cons x xs ih =>
    refine ⟨?_, ih previous.2 (fun _ h => fresh _ (List.mem_cons_of_mem _ h))⟩
    intro other membership
    rcases List.mem_append.mp membership with earlier | last
    · exact previous.1 other earlier
    · cases List.mem_singleton.mp last
      exact fresh x List.mem_cons_self

theorem AcceptsRow.preserves (accepted : db.AcceptsRow old row)
    (valid : DatabaseStateWellFormed db) (found : db.table? name = some old) :
    DatabaseStateWellFormed (db.withRow name old row) := by
  let appended := {old with rows := old.rows ++ [row]}
  have membership := mem_of_lookup found
  have well := (valid.2.2.2.1 _ _ membership).2.2
  have keys := valid.2.2.2.2
  have kept {key : TableName} {target : TableState} (seen : db.table? key = some target) :
      ∃ t, (db.withRow name old row).table? key = some t ∧ target.rows ⊆ t.rows := by
    refine ⟨_, replacing_lookup (name := name) (replacement := appended) seen, ?_⟩
    by_cases h : key = name
    · subst key
      rw [found] at seen
      cases seen
      simp only [if_true]
      exact fun _ member => List.mem_append_left _ member
    · simp [h]
  apply replacePreserving (replacement := appended) valid found rfl
  · refine ⟨well.1, ?_, ?_⟩
    · intro r mem
      rcases List.mem_append.mp mem with earlier | added
      · exact well.2.1 _ earlier
      · cases List.mem_singleton.mp added
        exact ⟨accepted.names, accepted.conforms, accepted.declared⟩
    · intro column present constrained
      exact distinct_append (well.2.2 _ present constrained) (accepted.distinct _ present constrained)
  · intro n t existsTable fk used
    obtain ⟨entry, h, eq⟩ := List.mem_map.mp existsTable
    split at eq
    · cases eq
      obtain ⟨target, seen, links⟩ := keys name old membership fk used
      obtain ⟨_, now, subset⟩ := kept seen
      refine ⟨_, now, ?_⟩
      intro src mem
      rcases List.mem_append.mp mem with earlier | added
      · obtain ⟨_, witness, matched⟩ := links src earlier
        exact ⟨_, subset witness, matched⟩
      · cases List.mem_singleton.mp added
        obtain ⟨_, targetSeen, _, witness, matched⟩ := accepted.references _ used
        rw [seen] at targetSeen
        cases targetSeen
        exact ⟨_, subset witness, matched⟩
    · subst entry
      obtain ⟨_, seen, links⟩ := keys n t h fk used
      obtain ⟨_, now, subset⟩ := kept seen
      refine ⟨_, now, ?_⟩
      intro src mem
      obtain ⟨_, witness, matched⟩ := links src mem
      exact ⟨_, subset witness, matched⟩

theorem insertRow (valid : DatabaseStateWellFormed db) (found : db.table? name = some old)
    (accepted : db.AcceptsRow old row) :
    InsertEffect db (insertValues name row) [] 1 (db.withRow name old row) := by
  refine ⟨old, row, found, ?_, ?_, ?_, rfl, rfl, accepted.preserves valid found⟩
  · simp [insertValues, accepted.nonempty]
  · intro assignment mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    trivial
  · unfold insertValues
    induction row.cells with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.mapM_cons, ih]
      rfl

end SQLiteFormal.DatabaseState
