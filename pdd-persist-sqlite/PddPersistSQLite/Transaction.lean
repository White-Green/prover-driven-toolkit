import PddPersist.Failure
import PddPersistSQLite.AST

namespace PddPersistSQLite.Service

/--
A reified, result-dependent SQLite transaction. `abort` is interpreted while
the native transaction is active, so no continuation can commit after a
classified statement or codec failure.
-/
inductive TransactionProgram (result : Type) : Type where
  | pure (value : result)
  | abort (failure : PddPersist.Failure)
  | step
      (statement : BoundStatement)
      (next : StatementResult -> TransactionProgram result)

namespace TransactionProgram

def bind
    (program : TransactionProgram alpha)
    (next : alpha -> TransactionProgram beta)
    : TransactionProgram beta :=
  match program with
  | .pure value => next value
  | .abort failure => .abort failure
  | .step statement continueWith =>
      .step statement fun observed =>
        bind (continueWith observed) next

instance : Monad TransactionProgram where
  pure := .pure
  bind := bind

def throw (failure : PddPersist.Failure) : TransactionProgram alpha :=
  .abort failure

def executeRaw
    (statement : BoundStatement) : TransactionProgram StatementResult :=
  .step statement .pure

def failureKind : SQLiteFormal.Error -> PddPersist.FailureKind
  | .busy => .busy
  | .constraintViolation _ => .constraint
  | .unknownTable _
  | .unknownColumn _ _
  | .typeMismatch _
  | .unsupported _ => .backend

def failureDetail : SQLiteFormal.Error -> String
  | .unknownTable table => s!"missing SQLite table `{table}`"
  | .unknownColumn table column =>
      s!"missing SQLite column `{table}`.`{column}`"
  | .typeMismatch message => s!"SQLite type mismatch: {message}"
  | .constraintViolation message => s!"SQLite constraint violation: {message}"
  | .busy => "SQLite database is busy"
  | .unsupported message => message

def statementFailure
    (operation : PddPersist.FailureOperation)
    (error : SQLiteFormal.Error) : PddPersist.Failure :=
  { operation := operation
    kind := failureKind error
    detail := failureDetail error }

/-- Execute a statement and abort the transaction on every SQLite failure. -/
def execute
    (statement : BoundStatement)
    (operation : PddPersist.FailureOperation := .execute) :
    TransactionProgram StatementResult :=
  .step statement fun observed =>
    match observed with
    | .failed error => .abort (statementFailure operation error)
    | result => .pure result

def codecFailure
    (operation : PddPersist.FailureOperation)
    (detail : String) : PddPersist.Failure :=
  { operation := operation, kind := .codec, detail := detail }

def incompatibleFormat
    (operation : PddPersist.FailureOperation)
    (detail : String) : PddPersist.Failure :=
  { operation := operation, kind := .incompatibleFormat, detail := detail }

end TransactionProgram

end PddPersistSQLite.Service
