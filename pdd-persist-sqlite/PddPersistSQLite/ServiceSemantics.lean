import PddCore.Application
import PddPersist.Backend
import PddPersistSQLite.Service

namespace PddPersistSQLite.Service

open SQLiteFormal

structure StatementExecution where
  statement : BoundStatement
  result : StatementResult

/-- Formal execution of the exact continuation consumed by the native runtime. -/
inductive TransactionProgramRuns :
    TransactionProgram result ->
    DatabaseState ->
    Except PddPersist.Failure result ->
    DatabaseState ->
    List StatementExecution ->
    Prop where
  | pure
      (value : result)
      (state : DatabaseState) :
      TransactionProgramRuns (.pure value) state (.ok value) state []
  | abort
      (failure : PddPersist.Failure)
      (state : DatabaseState) :
      TransactionProgramRuns (.abort failure) state (.error failure) state []
  | step
      (statement : BoundStatement)
      (next : StatementResult -> TransactionProgram result)
      (before middle after : DatabaseState)
      (observed : StatementResult)
      (outcome : Except PddPersist.Failure result)
      (tail : List StatementExecution)
      (statementRuns :
        StatementStep before statement observed middle)
      (continuationRuns :
        TransactionProgramRuns (next observed) middle outcome after tail) :
      TransactionProgramRuns
        (.step statement next)
        before outcome after
        ({ statement := statement, result := observed } :: tail)

def SuccessfulTransactionRuns
    (program : TransactionProgram result)
    (before : DatabaseState)
    (value : result)
    (after : DatabaseState)
    (events : List StatementExecution) : Prop :=
  TransactionProgramRuns program before (.ok value) after events

/-- A body failure rolls the committed database back to `before`. -/
def FailedTransactionRuns
    (program : TransactionProgram result)
    (before : DatabaseState)
    (failure : PddPersist.Failure)
    (events : List StatementExecution) : Prop :=
  ∃ working,
    TransactionProgramRuns program before (.error failure) working events

inductive Event where
  | began (mode : TransactionMode)
  | statement (execution : StatementExecution)
  | committed

inductive OperationStep :
    {result : Type} ->
    Effect result ->
    DatabaseState ->
    result ->
    DatabaseState ->
    List Event ->
    Prop where
  | transaction
      (mode : TransactionMode)
      (program : TransactionProgram result)
      (before after : DatabaseState)
      (value : result)
      (statements : List StatementExecution)
      (runs : SuccessfulTransactionRuns program before value after statements) :
      OperationStep
        (.transaction mode program)
        before value after
        ([.began mode] ++ statements.map Event.statement ++ [.committed])

def effectSemantics : PddCore.EffectSemantics Effect where
  State := DatabaseState
  Event := Event
  step := OperationStep

def protocolSemantics : PddCore.ProtocolSemantics Effect where
  State := DatabaseState
  Event := Event
  step := fun _ operation before observed after events =>
    OperationStep operation before observed after events

abbrev OperationalHistory :=
  PddCore.ProtocolHistory protocolSemantics

abbrev OperationalEnvelope :=
  PddCore.ProtocolEventEnvelope protocolSemantics

/--
Associates each emitted service event with the SQLite transaction represented
by that event. One logical invocation may own several transactions, so the
invocation id alone is not a transaction id.
-/
abbrev TransactionOfEvent := PddCore.EventId -> Option TxId

def transactionStatements
    (history : OperationalHistory)
    (transactionOf : TransactionOfEvent)
    (transaction : TxId) : List BoundStatement :=
  history.events.filterMap fun envelope =>
    if transactionOf envelope.id = some transaction then
      match envelope.payload with
      | .effect (.statement execution) => some execution.statement
      | _ => none
    else
      none

def transactionResults
    (history : OperationalHistory)
    (transactionOf : TransactionOfEvent)
    (transaction : TxId) : List StatementResult :=
  history.events.filterMap fun envelope =>
    if transactionOf envelope.id = some transaction then
      match envelope.payload with
      | .effect (.statement execution) => some execution.result
      | _ => none
    else
      none

def DbEventMatchesServiceEvent
    (transactionOf : TransactionOfEvent)
    (event : DbEvent)
    (envelope : OperationalEnvelope) : Prop :=
  event.actor = some envelope.invocation.actor
  ∧ match envelope.payload, transactionOf envelope.id, event.kind with
    | .effect (.began mode), some transaction,
        .beginTx actual actualMode =>
        event.id = envelope.id
        ∧ actual = transaction
        ∧ actualMode = mode
    | .effect (.statement execution), some transaction,
        .stmtStart actual statementId statement =>
        event.id = envelope.id
        ∧ actual = transaction
        ∧ statementId = envelope.id
        ∧ statement = execution.statement
    | .effect (.statement _), some transaction,
        .read actual statementId _ _ =>
        actual = transaction ∧ statementId = envelope.id
    | .effect (.statement _), some transaction,
        .predicateRead actual statementId _ _ =>
        actual = transaction ∧ statementId = envelope.id
    | .effect (.statement _), some transaction,
        .write actual statementId _ _ =>
        actual = transaction ∧ statementId = envelope.id
    | .effect .committed, some transaction, .commit actual =>
        event.id = envelope.id ∧ actual = transaction
    | _, _, _ => False

def DbEventOwnedByServiceEvent
    (history : OperationalHistory)
    (transactionOf : TransactionOfEvent)
    (event : DbEvent) : Prop :=
  ∃ envelope,
    envelope ∈ history.events
    ∧ DbEventMatchesServiceEvent transactionOf event envelope

def ServiceEventProjected
    (history : DbHistory)
    (transactionOf : TransactionOfEvent)
    (envelope : OperationalEnvelope) : Prop :=
  match envelope.payload with
  | .invoked | .returned => True
  | .effect (.began mode) =>
      ∃ transaction event,
        transactionOf envelope.id = some transaction
        ∧ event ∈ history.events
        ∧ event.id = envelope.id
        ∧ event.actor = some envelope.invocation.actor
        ∧ EventBeginsTx event transaction
        ∧ ∃ program,
            history.txProgram transaction = some program
            ∧ program.mode = mode
  | .effect (.statement execution) =>
      ∃ transaction event,
        transactionOf envelope.id = some transaction
        ∧ event ∈ history.events
        ∧ event.id = envelope.id
        ∧ event.actor = some envelope.invocation.actor
        ∧ EventStartsStmt event transaction envelope.id
        ∧ match event.kind with
          | .stmtStart _ _ statement => statement = execution.statement
          | _ => False
  | .effect .committed =>
      ∃ transaction,
        transactionOf envelope.id = some transaction
        ∧ history.eventSatisfies envelope.id fun event =>
            event.actor = some envelope.invocation.actor
            ∧ EventCommitsTx event transaction

def TransactionServiceSummaryAgrees
    (operations : OperationalHistory)
    (history : DbHistory)
    (transactionOf : TransactionOfEvent)
    (transaction : TxId) : Prop :=
  ∃ mode began,
    began ∈ operations.events
    ∧ began.payload = .effect (.began mode)
    ∧ transactionOf began.id = some transaction
    ∧ history.txProgram transaction = some
        { mode := mode
          statements := transactionStatements operations transactionOf transaction }
    ∧ history.txResult transaction = some
        { status := .committed
          statementResults := transactionResults operations transactionOf transaction }

def ServiceInvocationRealTimePreserved
    (operations : OperationalHistory)
    (history : DbHistory)
    (transactionOf : TransactionOfEvent) : Prop :=
  ∀ first second,
    PddCore.ProtocolInvocationReturnedBeforeInvoked
        operations first second ->
    ∀ left right leftEnvelope rightEnvelope,
      left ∈ history.events ->
      right ∈ history.events ->
      leftEnvelope ∈ operations.events ->
      rightEnvelope ∈ operations.events ->
      leftEnvelope.invocation.id = first ->
      rightEnvelope.invocation.id = second ->
      DbEventMatchesServiceEvent transactionOf left leftEnvelope ->
      DbEventMatchesServiceEvent transactionOf right rightEnvelope ->
      history.rt left.id right.id

/--
The exact relation between atomic service events and the detailed SQLite
history used for isolation reasoning. Extra read/write events are permitted,
but every database event must be owned by the statement that caused it.
-/
def ServiceHistoryProjectsToDbHistory
    (operations : OperationalHistory)
    (history : DbHistory)
    (transactionOf : TransactionOfEvent) : Prop :=
  history.initial = operations.initial
  ∧ history.final = operations.final
  ∧ (operations.events.map fun event => event.id).Nodup
  ∧ (∀ envelope, envelope ∈ operations.events ->
      ServiceEventProjected history transactionOf envelope)
  ∧ (∀ event, event ∈ history.events ->
      DbEventOwnedByServiceEvent operations transactionOf event)
  ∧ (∀ transaction,
      history.transactionBegins transaction ->
      TransactionServiceSummaryAgrees operations history transactionOf
        transaction)
  ∧ ServiceInvocationRealTimePreserved operations history transactionOf

structure GlobalHistory where
  operations : OperationalHistory
  database : DbHistory
  transactionOf : TransactionOfEvent

/--
Backend used by the relational compiler. A concrete execution is admitted only
when its service-level schedule projects to a detailed SQLite history allowed
by the selected isolation profile.
-/
def backend
    (isolation : IsolationLevel := .serializable) :
    PddPersist.Backend Effect where
  PhysicalState := DatabaseState
  History := GlobalHistory
  concurrentRuns := fun invocations before after history =>
    history.operations.invocations = invocations
    ∧ history.operations.initial = before
    ∧ history.operations.final = after
    ∧ PddCore.ProtocolConcurrentRuns protocolSemantics
        history.operations
    ∧ ServiceHistoryProjectsToDbHistory history.operations history.database
        history.transactionOf
    ∧ SQLiteAllowedHistory isolation history.database
  completions := fun history => history.operations.completed
  invocationRealTime := fun history =>
    PddCore.ProtocolInvocationReturnedBeforeInvoked history.operations

abbrev Backend := backend .serializable

structure TransactionContract (result : Type) where
  pre : DatabaseState -> Prop := fun _ => True
  post :
    DatabaseState ->
    result ->
    DatabaseState ->
    List StatementExecution ->
    Prop

def TransactionSatisfies
    (program : TransactionProgram result)
    (contract : TransactionContract result) : Prop :=
  ∀ before value after events,
    contract.pre before ->
    SuccessfulTransactionRuns program before value after events ->
    contract.post before value after events

structure TransactionCertificate
    (program : TransactionProgram result)
    (contract : TransactionContract result) : Prop where
  satisfies : TransactionSatisfies program contract

theorem transaction_satisfies
    (certificate : TransactionCertificate program contract) :
    TransactionSatisfies program contract :=
  certificate.satisfies

end PddPersistSQLite.Service
