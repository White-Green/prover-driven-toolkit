import PddPersistSQLite.Transaction
import SQLiteFormal.Runtime

namespace PddPersistSQLite

namespace Runtime

inductive JournalMode where
  | delete
  | wal
deriving DecidableEq, Repr

inductive SynchronousMode where
  | full
  | extra
deriving DecidableEq, Repr

/--
The adapter exposes only configurations covered by its history and durability
contract. Unsafe SQLite switches remain private implementation details.
-/
structure Config where
  journalMode : JournalMode := .wal
  synchronousMode : SynchronousMode := .full
  busyTimeoutMs : Int32 := 0
deriving Repr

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

def Database.open
    (filename : System.FilePath)
    (config : Config := {})
    : IO Database := do
  match config.validate with
  | .error message => throw <| IO.userError message
  | .ok () => pure ()
  let connection ← SQLiteFormal.Runtime.open filename config.toSQLiteFormal
  pure { connection := ← Std.Mutex.new connection }

/--
Interpret the exact reified transaction used by the formal service semantics.
Body failures trigger rollback and remain data; only native SQLite/OS failures
use the `IO.Error` channel.
-/
private partial def interpretTransactionProgram
    (transaction : SQLiteFormal.Runtime.Transaction) :
    Service.TransactionProgram α -> IO (Except PddPersist.Failure α)
  | .pure value => pure (.ok value)
  | .abort failure => pure (.error failure)
  | .step statement next => do
      let observed ← transaction.execute statement
      interpretTransactionProgram transaction (next observed)

def Database.runTransactionProgram
    (database : Database)
    (mode : TransactionMode)
    (program : Service.TransactionProgram α)
    : IO (Except PddPersist.Failure α) :=
  database.connection.atomically do
    let connection ← get
    SQLiteFormal.Runtime.withTransactionExcept connection mode fun transaction =>
      interpretTransactionProgram transaction program

end Runtime

end PddPersistSQLite
