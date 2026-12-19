import PddCore.Effect
import PddPersist.Config
import PddPersistSQLite.Configuration
import PddPersistSQLite.Transaction

namespace PddPersistSQLite.Service

/--
The sole public database operation.  Applications provide a reified program;
they never receive a native connection, callback, or raw-SQL capability.
-/
inductive Effect : Type -> Type where
  | transaction
      (mode : TransactionMode)
      (program : TransactionProgram result) :
      Effect result

abbrev M := PddCore.EffectProgram Effect

def transaction
    (mode : TransactionMode)
    (program : TransactionProgram result) : M result :=
  PddCore.EffectProgram.perform (.transaction mode program)

end PddPersistSQLite.Service

/-- Available from human-owned specifications without importing the SQLite FFI. -/
def PddPersistSQLite.driver : PddPersist.Driver :=
  ⟨"sqlite", PddPersistSQLite.Service.Effect⟩

namespace PddPersistSqlite
abbrev driver := PddPersistSQLite.driver
abbrev Config := PddPersistSQLite.Runtime.Config
end PddPersistSqlite
