namespace PddPersistSQLite.Runtime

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

end PddPersistSQLite.Runtime
