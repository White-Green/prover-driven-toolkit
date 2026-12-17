import SQLiteFormal.Semantics

namespace SQLiteFormal.Transactions

/-- An adaptive transaction over the same bound statements as the static
    batch API. The application chooses the type of a rollback reason. -/
inductive Program (Failure Result : Type) where
  | pure (value : Result)
  | abort (failure : Failure)
  | step (statement : BoundStatement) (next : StatementResult → Program Failure Result)

variable {Failure α β : Type}

namespace Program

def bind (program : Program Failure α) (next : α → Program Failure β) : Program Failure β :=
  match program with
  | .pure value => next value
  | .abort failure => .abort failure
  | .step statement continueWith =>
    .step statement fun observed => bind (continueWith observed) next

instance : Monad (Program Failure) where
  pure := .pure
  bind := bind

def executeRaw (statement : BoundStatement) : Program Failure StatementResult :=
  .step statement .pure

/-- Execute the typed program with a supplied statement interpreter. The
    outer transaction owner decides commit or rollback from the result. -/
def interpret [Monad m] (execute : BoundStatement → m StatementResult) :
    Program Failure α → m (Except Failure α)
  | .pure value => Pure.pure (.ok value)
  | .abort failure => Pure.pure (.error failure)
  | .step statement next => do
    let observed ← execute statement
    interpret execute (next observed)

end Program

structure StatementExecution where
  statement : BoundStatement
  result : StatementResult

/-- The final state is the transaction's working image, discarded on abort.
    A step branches on exactly the result recorded in the trace. -/
inductive Runs : Program Failure α → DatabaseState → Except Failure α →
    DatabaseState → List StatementExecution → Prop where
  | pure (value : α) (state : DatabaseState) :
      Runs (.pure value) state (.ok value) state []
  | abort (failure : Failure) (state : DatabaseState) :
      Runs (.abort failure) state (.error failure) state []
  | step (statement : BoundStatement) (next : StatementResult → Program Failure α)
      (before middle after : DatabaseState) (observed : StatementResult)
      (outcome : Except Failure α) (tail : List StatementExecution)
      (statementRuns : StatementStep before statement observed middle)
      (continuationRuns : Runs (next observed) middle outcome after tail) :
      Runs (.step statement next) before outcome after (⟨statement, observed⟩ :: tail)

end SQLiteFormal.Transactions
