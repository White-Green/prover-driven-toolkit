import PddPersistSQLite.Configuration
import PddPersistSQLite.Transaction
import SQLiteFormal.Runtime

namespace PddPersistSQLite

namespace Runtime

def Config.validate (config : Config) : Except String Unit := do
  if config.busyTimeoutMs < 0 then
    throw "SQLite busy timeout must not be negative"

private def JournalMode.toSQLiteFormal :
    JournalMode -> SQLiteFormal.Runtime.JournalMode
  | .delete => .delete
  | .wal => .wal

private def SynchronousMode.toSQLiteFormal :
    SynchronousMode -> SQLiteFormal.Runtime.SynchronousMode
  | .full => .full
  | .extra => .extra

private def Config.toSQLiteFormal
    (config : Config)
    : SQLiteFormal.Runtime.Config :=
  { foreignKeys := true
    journalMode := config.journalMode.toSQLiteFormal
    synchronousMode := config.synchronousMode.toSQLiteFormal
    readUncommitted := false
    busyTimeoutMs := config.busyTimeoutMs }

/--
A single SQLite connection whose transaction boundary is serialized inside the
adapter. Applications depend on this API, so a connection pool can replace the
implementation without changing endpoint code.
-/
structure Database where
  private mk ::
  private connection : Std.Mutex SQLiteFormal.Runtime.Connection
  private policy : Option SQLiteFormal.Runtime.SchemaPolicy

def Database.open
    (filename : System.FilePath)
    (config : Config := {})
    (policy : Option SQLiteFormal.Runtime.SchemaPolicy := none)
    : IO Database := do
  match config.validate with
  | .error message => throw <| IO.userError message
  | .ok () => pure ()
  let connection ← SQLiteFormal.Runtime.open filename config.toSQLiteFormal policy
  pure { connection := ← Std.Mutex.new connection, policy }

def Database.runTransactionProgram
    (database : Database)
    (mode : TransactionMode)
    (program : Service.TransactionProgram α)
    : IO (Except PddPersist.Failure α) :=
  database.connection.atomically do
    let connection ← get
    SQLiteFormal.Runtime.runProgram connection mode program database.policy

end Runtime

end PddPersistSQLite
