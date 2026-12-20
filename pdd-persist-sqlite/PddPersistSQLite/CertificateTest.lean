import PddPersistSQLite.Trusted
import PddPersistSQLite.Setup
import PddPersistSQLite.ReleaseV1
import PddPersistSQLite.Progress
import PddCore.Trust

namespace PddPersistSQLite.CertificateTest


-- A pending write can commit before its reply is lost. Both cases refer to
-- the specific submitted operation and the same physical database.
example {op : Service.Effect α} {before after : DatabaseState} {value : α}
    (error : PddPersist.Failure) (h : Service.Committed op before value after) :
    Service.referenceModel.run op before (.error error) after :=
  Service.TransactionOutcome.lostReply error h

example (store : Service.StoreModel) (laws : Service.DurabilityLaws store)
    {op : Service.Effect α} {before after : DatabaseState} {value : α}
    (h : store.run op before (.ok value) after) : Service.Committed op before value after :=
  laws.acknowledged h

#pdd_check_trust [Service.referenceModel, Service.referenceDurability,
  Service.storeProtocol, Service.storeProtocol_step_iff,
  Service.storeProtocol_failed_iff, Service.storeProtocol_recover_iff]
  allowing [propext, Classical.choice, Quot.sound]

#pdd_check_trust [Service.durabilityModelExists, Service.DurabilityLaws.uncertain,
  Service.CanReturn.healthy, Service.CanReturn.forIn, Service.CanCommit.execute_iff,
  Service.CanReturn.createTable, Service.CanReturn.requireFormat, Service.CanReturn.metadataUpdate,
  Service.CanReturn.metadataInsert, Service.CanReturn.insertRow, Service.CanReturn.selectAll,
  Service.CanReturn.dropTable,
  SQLiteFormal.ReleaseV1.statementStep_iff, Service.ReleaseV1.transactionRuns_iff]
  allowing [propext, Classical.choice, Quot.sound]

private def probe : Service.TransactionProgram Unit := do
  let _ ← Service.TransactionProgram.execute { statement := .schemaIsEmpty }
  pure ()

example (db : DatabaseState) (store : Service.StoreModel) (laws : Service.DurabilityLaws store) :
    store.run (.transaction .exclusive probe) db (.ok ()) db := by
  apply Service.CanReturn.healthy _ laws
  unfold probe
  rw [Service.CanReturn.bind_iff]
  exact ⟨_, db, Service.CanReturn.execute (.schemaIsEmpty db []), .pure _ _⟩

example (db : DatabaseState) (stmt : BoundStatement)
    (impossible : ¬SQLiteFormal.StatementCanSucceed db stmt) :
    ¬ Service.CanCommit (Service.TransactionProgram.execute stmt) db :=
  fun h => impossible ((Service.CanCommit.execute_iff stmt db).mp h)

example (db : DatabaseState) (failure : PddPersist.Failure) :
    ¬ Service.CanCommit (do
      let _ ← probe
      .abort failure : Service.TransactionProgram Unit) db := by
  rintro ⟨_, _, path⟩
  obtain ⟨_, next, _, abort⟩ := Service.CanReturn.bind_iff.mp path
  exact Service.not_canCommit_abort failure next abort.canCommit

private def flags : TableSchema :=
  {name := "flags", columns := [{name := "id", affinity := .integer, primaryKey := true}]}

private def empty : DatabaseState := ⟨⟨[]⟩, []⟩

private def flagRow : Row := ⟨[("id", .integer 7)]⟩

private def insertFlag : BoundStatement :=
  {statement := .insert (SQLiteFormal.DatabaseState.insertValues flags.name flagRow)}

private def insertReadDrop : Service.TransactionProgram StatementResult := do
  let _ ← Service.TransactionProgram.execute insertFlag
  let observed ← Service.TransactionProgram.execute
    {statement := .select (SQLiteFormal.DatabaseState.selectAll flags)}
  let _ ← Service.TransactionProgram.execute {statement := .dropTable flags.name} .migrate
  pure observed

private theorem emptyValid : SQLiteFormal.DatabaseStateWellFormed empty := by
  simp [SQLiteFormal.DatabaseStateWellFormed, SQLiteFormal.ForeignKeysHold, empty]

private def ready := empty.withEmptyTable flags
private def stored := ready.withRow flags.name ⟨flags, []⟩ flagRow

-- Physical statement traces do not become application events. A lost
-- acknowledgment can leave the table present; a rollback leaves it absent.
private def createFlags : Service.Effect StatementResult :=
  .transaction .exclusive (Service.TransactionProgram.execute {statement := .createTable flags} .migrate)

example (ctx : PddCore.InvocationMeta) :
    Service.storeProtocol.ops.Event = Empty ∧
    Service.storeProtocol.ops.step ctx createFlags emptyDatabase (.changed 0) ready [] ∧
    Service.storeProtocol.failed ctx createFlags emptyDatabase ready [] ∧
    Service.storeProtocol.failed ctx createFlags emptyDatabase emptyDatabase [] := by
  have run : Service.Committed createFlags emptyDatabase (.changed 0) ready :=
    (Service.CanReturn.createTable (table := flags) emptyValid
      (by simp [empty]) (by decide) (by simp [flags])).committed .exclusive
  exact ⟨rfl, Service.storeProtocol_step_iff.mpr ⟨run, rfl⟩,
    Service.storeProtocol_failed_iff.mpr ⟨.inr ⟨_, run⟩, rfl⟩,
    Service.storeProtocol_failed_iff.mpr ⟨.inl rfl, rfl⟩⟩

example (ctx : PddCore.InvocationMeta) (error : PddPersist.Failure) :
    ¬ Service.storeProtocol.failed ctx
      (.transaction .exclusive (.abort error : Service.TransactionProgram Unit)) emptyDatabase ready [] := by
  intro failed
  rcases (Service.storeProtocol_failed_iff.mp failed).1 with changed | ⟨_, _, step⟩
  · cases changed
  · cases step with
    | transaction _ _ _ _ _ _ run => cases run

example (actor : PddCore.ActorId) :
    Service.storeProtocol.recover actor ready ready ∧
    ¬ Service.storeProtocol.recover actor ready emptyDatabase := by
  exact ⟨Service.storeProtocol_recover_iff.mpr rfl,
    fun h => by cases Service.storeProtocol_recover_iff.mp h⟩

example : Service.CanReturn insertReadDrop ready (.selected ["id"] [flagRow]) empty := by
  have free : flags.name ∉ empty.schema.tables.map SQLiteFormal.TableSchema.name := by simp [empty]
  have valid : SQLiteFormal.DatabaseStateWellFormed ready :=
    (SQLiteFormal.DatabaseState.createTable emptyValid free (by decide) (by simp [flags])).2.2.2
  have accepts : ready.AcceptsRow ⟨flags, []⟩ flagRow := by
    refine ⟨by simp [flagRow], by decide, ?_, ?_, by simp, by simp [flags]⟩
    · intro column mem
      cases List.mem_singleton.mp mem
      exact ⟨.integer 7, rfl, trivial, by simp⟩
    · intro c mem
      cases List.mem_singleton.mp mem
      exact ⟨_, List.mem_cons_self, rfl⟩
  have found : ready.table? flags.name = some ⟨flags, []⟩ := rfl
  have rows : stored.table? flags.name = some ⟨flags, [flagRow]⟩ := rfl
  have saved : SQLiteFormal.DatabaseStateWellFormed stored := accepts.preserves valid found
  have order : ∀ row ∈ [flagRow], row.cells.map Prod.fst = flags.columns.map SQLiteFormal.ColumnSchema.name := by
    simp [flags, flagRow]
  have isolated : stored.Unreferenced flags.name := by
    simp [SQLiteFormal.DatabaseState.Unreferenced, stored, ready, SQLiteFormal.DatabaseState.withEmptyTable,
      SQLiteFormal.DatabaseState.withRow, empty, flags]
  unfold insertReadDrop
  rw [Service.CanReturn.bind_iff]
  refine ⟨_, stored, Service.CanReturn.insertRow valid found accepts, ?_⟩
  rw [Service.CanReturn.bind_iff]
  refine ⟨_, stored, Service.CanReturn.selectAll (table := flags) saved rows rfl (by simp [flags]) order, ?_⟩
  rw [Service.CanReturn.bind_iff]
  exact ⟨_, _, Service.CanReturn.dropTable saved rows isolated, .pure _ _⟩

example : ¬ Service.CanCommit (Service.TransactionProgram.execute insertFlag) stored := by
  intro claimed
  obtain ⟨_, _, step⟩ := (Service.CanCommit.execute_iff _ _).mp claimed
  cases step with
  | insertOk _ _ _ _ effect =>
    obtain ⟨t, row, found, _, _, cells, rfl, _, valid⟩ := effect
    have table : t = ⟨flags, [flagRow]⟩ := Option.some.inj found.symm
    subst t
    have values : flagRow.cells = row.cells := Except.ok.inj cells
    have same : row = flagRow := by cases row; cases values; rfl
    subst row
    have unique := (valid.2.2.2.1 flags.name ⟨flags, [flagRow, flagRow]⟩ List.mem_cons_self).2.2.2.2
      _ List.mem_cons_self (.inl rfl)
    exact unique.1 flagRow List.mem_cons_self (.integer 7) (.integer 7) rfl rfl rfl

private def bootstrapFormat : Service.TransactionProgram StatementResult := do
  let _ ← Service.TransactionProgram.execute {statement := .createTable metadataTable} .initialize
  Service.TransactionProgram.execute (metadataInsert 1) .initialize

example : Service.CanCommit bootstrapFormat empty := by
  have fresh : metadataTable.name ∉ empty.schema.tables.map SQLiteFormal.TableSchema.name := by
    simp [empty]
  have columns : (metadataTable.columns.map SQLiteFormal.ColumnSchema.name).Nodup := by decide
  have refs : ∀ fk ∈ metadataTable.foreignKeys, ∃ t, empty.table? fk.referencedTable = some t := by
    simp [metadataTable]
  have schema := (SQLiteFormal.DatabaseState.createTable emptyValid fresh columns refs).2.2.2
  have safe : (empty.withEmptyTable metadataTable).Unreferenced metadataTableName := by
    simp [SQLiteFormal.DatabaseState.Unreferenced, SQLiteFormal.DatabaseState.withEmptyTable,
      empty, metadataTable]
  refine ⟨.changed 1, Service.setFormat (empty.withEmptyTable metadataTable) 1, ?_⟩
  unfold bootstrapFormat
  rw [Service.CanReturn.bind_iff]
  exact ⟨_, _, Service.CanReturn.createTable emptyValid fresh columns refs .initialize,
    Service.CanReturn.metadataInsert schema rfl safe 1⟩

private def migrate : Service.TransactionProgram Nat := do
  let _ ← requireFormatProgram [1]
  let _ ← Service.TransactionProgram.execute {statement := .createTable flags} .migrate
  let _ ← Service.TransactionProgram.execute (metadataUpdate 2) .migrate
  requireFormatProgram [2]

/-- No successful write or target decoder is assumed here. The inputs are
    source-schema facts. The concrete transaction executes all four steps. -/
example (db : DatabaseState)
    (wf : SQLiteFormal.DatabaseStateWellFormed db)
    (free : flags.name ∉ db.schema.tables.map SQLiteFormal.TableSchema.name)
    (found : db.table? metadataTableName = some (Service.formatTable 1))
    (isolated : db.Unreferenced metadataTableName) :
    Service.CanReturn migrate db 2 (Service.setFormat (db.withEmptyTable flags) 2) := by
  have columns : (flags.columns.map SQLiteFormal.ColumnSchema.name).Nodup := by decide
  have refs : ∀ fk ∈ flags.foreignKeys, ∃ t, db.table? fk.referencedTable = some t := by simp [flags]
  have created := (SQLiteFormal.DatabaseState.createTable wf free columns refs).2.2.2
  have read := SQLiteFormal.DatabaseState.lookup_append found flags
  have safe : (db.withEmptyTable flags).Unreferenced metadataTableName :=
    isolated.withEmptyTable (by simp [flags])
  unfold migrate
  rw [Service.CanReturn.bind_iff]
  refine ⟨1, db, Service.CanReturn.requireFormat found (by simp), ?_⟩
  rw [Service.CanReturn.bind_iff]
  refine ⟨_, _, Service.CanReturn.createTable wf free columns refs, ?_⟩
  rw [Service.CanReturn.bind_iff]
  exact ⟨_, _, Service.CanReturn.metadataUpdate created read safe 2,
    Service.CanReturn.requireFormat (Service.setFormat_lookup read 2) (by simp)⟩

private def guardedSmoke (path : System.FilePath) : IO Unit := do
  let policy := schemaPolicy [
    {version := 1, schema := {tables := []}},
    {version := 2, schema := {tables := [flags]}, indexes := [⟨"flag_id", "flags", ["id"]⟩]}]
  let config : Service.Config := {schemaPolicy := some policy}
  let .ok db ← Service.Interpreter.openResult path config
    | throw <| IO.userError "failed to admit an empty store"
  let .ok (.changed 1) ← db.fallibleHandler.run (.transaction .exclusive bootstrapFormat)
    | throw <| IO.userError "managed bootstrap failed"
  if let .ok _ ← db.fallibleHandler.run
      (.transaction .exclusive (Service.TransactionProgram.execute (metadataUpdate 2))) then
    throw <| IO.userError "mismatched target schema was committed"
  let .ok 2 ← db.fallibleHandler.run (.transaction .exclusive migrate)
    | throw <| IO.userError "approved migration failed after rollback"
  let .ok reopened ← Service.Interpreter.openResult path config
    | throw <| IO.userError "new format or its declared index was not recognized"
  let external ← SQLite.open path 5000
  let index ← external.prepare "SELECT name FROM sqlite_schema WHERE type='index' AND name='flag_id'"
  unless (← index.step) && !(← index.step) do throw <| IO.userError "missing declared index"
  external.exec "CREATE TABLE unrelated(f INTEGER REFERENCES flags(id))"
  if let .ok _ ← reopened.fallibleHandler.run (.transaction .immediate (requireFormatProgram [2])) then
    throw <| IO.userError "new reference to managed data was accepted"
  external.exec "DROP TABLE unrelated; ALTER TABLE flags ADD COLUMN manual TEXT"
  if let .ok _ ← Service.Interpreter.openResult path config then
    throw <| IO.userError "out-of-band schema change was accepted"
  IO.println "verified guarded SQLite migration, rollback, indexes and schema drift"

private def app : PddPersist.Config where
  state := Nat
  invariant := fun _ => True
  drivers := [PddPersistSqlite.driver]

example : driver ∉ ({ state := Nat, invariant := fun _ => True } : PddPersist.Config).drivers := by
  exact List.not_mem_nil

private def startupSmoke (path : System.FilePath) : IO Unit := do
  let setup := PddPersistSQLite.setup (cfg := app) (.head _) path
  let code ← setup.run (fun handler args => do
    unless args == ["8080"] do throw <| IO.userError "lost HTTP startup arguments"
    let .ok () ← handler.run (.transaction .deferred probe)
      | throw <| IO.userError "HTTP did not receive a working SQLite handler"
    return 0) ["8080"]
  unless code == 0 do throw <| IO.userError "HTTP setup did not start"
  -- The parent directory does not exist. No handler may be published on failure.
  let invalid := PddPersistSQLite.setup (cfg := app) (.head _) (path / "missing.sqlite3")
  let code ← invalid.run (fun _ _ => throw <| IO.userError "started with no database") []
  unless code != 0 do throw <| IO.userError "SQLite initialization failure ignored"

private def storeStartupSmoke (path : System.FilePath) : IO Unit := do
  let start := PddPersistSQLite.withStore (cfg := app) (.head _) path {}
  let code ← start (fun (store : PddCore.StoreHandler Service.storeProtocol PddPersist.Failure) args => do
    unless args == ["8081"] do throw <| IO.userError "lost server arguments"
    let .ok (.changed 0) ← store.handler.run createFlags
      | throw <| IO.userError "could not create table through the protocol handler"
    return 7) ["8081"]
  unless code == 7 do throw <| IO.userError "server exit code not propagated"
  -- Opening an existing file must preserve the committed image.
  let code ← start (fun store _ => do
    let .ok (.selected ["id"] [{cells := [("id", .integer 7)]}]) ←
        store.handler.run (.transaction .immediate insertReadDrop)
      | throw <| IO.userError "reopening the store did not preserve a usable schema"
    return 0) []
  unless code == 0 do throw <| IO.userError "could not reopen the store"
  let code ← PddPersistSQLite.withStore (cfg := app) (.head _) (path / "missing.sqlite3") {}
    (fun _ _ => throw <| IO.userError "published a protocol handler after setup failure") []
  unless code != 0 do throw <| IO.userError "store setup failure ignored"

def smoke : IO Unit := IO.FS.withTempDir fun directory => do
  startupSmoke (directory / "startup.sqlite3")
  storeStartupSmoke (directory / "store.sqlite3")
  guardedSmoke (directory / "guarded.sqlite3")
  let .ok db ← Service.Interpreter.openResult (directory / "service.sqlite3")
    | throw <| IO.userError "failed to open SQLite"
  let create : TableSchema := { name := "flags", columns := [
    { name := "id", affinity := .integer, primaryKey := true, notNull := true }] }
  let result ← db.fallibleHandler.run (.transaction .immediate (do
    let _ ← Service.TransactionProgram.execute { statement := .createTable create }
    let _ ← Service.TransactionProgram.execute
      { statement := .insert { table := "flags", values := [("id", .value (.integer 1))] } }
    Service.TransactionProgram.execute { statement := .select { table := "flags", projection := ["id"] } }))
  match result with
  | .ok (.selected ["id"] [{cells := [("id", .integer 1)]}]) => pure ()
  | _ => throw <| IO.userError "SQLite did not run the submitted transaction"

end PddPersistSQLite.CertificateTest

def main : IO Unit := PddPersistSQLite.CertificateTest.smoke
