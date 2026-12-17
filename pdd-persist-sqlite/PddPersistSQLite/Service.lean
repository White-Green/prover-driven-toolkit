import PddCore.Runtime
import PddPersist.Failure
import PddPersistSQLite.Runtime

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

abbrev SchemaPolicy := SQLiteFormal.Runtime.SchemaPolicy
abbrev ManagedFormat := SQLiteFormal.Runtime.ManagedFormat
abbrev SecondaryIndex := SQLiteFormal.Runtime.SecondaryIndex

structure Config where
  sqlite : Runtime.Config := {}
  /-- Existing databases are inspected before journal changes and again
      inside each submitted transaction, including migration and repair. -/
  schemaPolicy : Option SchemaPolicy := none

structure Interpreter where
  private mk ::
  private database : Runtime.Database

private def classifyNativeFailure
    (operation : PddPersist.FailureOperation)
    (error : IO.Error) : PddPersist.Failure :=
  let formal := SQLiteFormal.Runtime.errorFromIOError error
  { operation := operation
    kind :=
      match operation with
      | .connect => .connection
      | _ => TransactionProgram.failureKind formal
    detail := TransactionProgram.failureDetail formal }

private def runTransaction
    (database : Runtime.Database)
    (mode : TransactionMode)
    (program : TransactionProgram result)
    (failureOperation : PddPersist.FailureOperation := .execute) :
    IO (Except PddPersist.Failure result) := do
  try
    database.runTransactionProgram mode program
  catch error =>
    pure (.error (classifyNativeFailure failureOperation error))

def Interpreter.openResult
    (filename : System.FilePath)
    (config : Config := {}) :
    IO (Except PddPersist.Failure Interpreter) := do
  try
    let database <- Runtime.Database.open filename config.sqlite config.schemaPolicy
    pure (.ok ⟨database⟩)
  catch error =>
    pure (.error (classifyNativeFailure .connect error))

private def Interpreter.runResult
    (interpreter : Interpreter) :
    {result : Type} -> Effect result -> IO (Except PddPersist.Failure result)
  | _, .transaction mode program =>
      runTransaction interpreter.database mode program

def Interpreter.prepareResult
    (interpreter : Interpreter)
    (program : TransactionProgram Unit)
    (mode : TransactionMode := .exclusive)
    (failureOperation : PddPersist.FailureOperation := .initialize) :
    IO (Except PddPersist.Failure Unit) :=
  runTransaction interpreter.database mode program failureOperation

/--
Open a database and run a reified bootstrap/validation/migration program before
publishing the interpreter.  No native callback or untracked startup statement
is accepted.
-/
def Interpreter.openPreparedResult
    (filename : System.FilePath)
    (config : Config)
    (program : TransactionProgram Unit)
    (mode : TransactionMode := .exclusive)
    (failureOperation : PddPersist.FailureOperation := .initialize) :
    IO (Except PddPersist.Failure Interpreter) := do
  match <- Interpreter.openResult filename config with
  | .error failure => pure (.error failure)
  | .ok interpreter =>
      match <- interpreter.prepareResult program mode failureOperation with
      | .error failure => pure (.error failure)
      | .ok () => pure (.ok interpreter)

def Interpreter.fallibleHandler
    (interpreter : Interpreter) :
    PddCore.FallibleEffectHandler Effect PddPersist.Failure where
  run := interpreter.runResult

end PddPersistSQLite.Service
