import PddPersist.Failure
import PddPersistSQLite.AST
import SQLiteFormal.Transaction

namespace PddPersistSQLite.Service

/-- The SQLite program specialized to PDD's classified failure channel. -/
abbrev TransactionProgram := SQLiteFormal.Transactions.Program PddPersist.Failure

namespace TransactionProgram

export SQLiteFormal.Transactions.Program (pure abort step bind executeRaw)

def throw (failure : PddPersist.Failure) : TransactionProgram alpha :=
  .abort failure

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
