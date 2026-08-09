import PddPersistSQLite.RelationalService

namespace PddPersistSQLite.Trusted

abbrev NativeWorld := Void IO.RealWorld

abbrev StoreSnapshot := Option PddPersistSQLite.DatabaseState

abbrev WorldRepresentation :=
  System.FilePath -> NativeWorld -> StoreSnapshot -> Prop

abbrev InterpreterStore :=
  PddPersistSQLite.Service.Interpreter -> System.FilePath -> Prop

def emptyDatabase : PddPersistSQLite.DatabaseState :=
  { schema := { tables := [] }, tables := [] }

/-- Zero or more successfully committed service transactions. -/
inductive CommittedProgress :
    PddPersistSQLite.DatabaseState ->
    PddPersistSQLite.DatabaseState -> Prop where
  | refl (state : PddPersistSQLite.DatabaseState) :
      CommittedProgress state state
  | step
      (operation : PddPersistSQLite.Service.Effect result)
      (before after : PddPersistSQLite.DatabaseState)
      (value : result)
      (events : List PddPersistSQLite.Service.Event)
      (runs : PddPersistSQLite.Service.OperationStep
        operation before value after events) :
      CommittedProgress before after
  | tail
      (first : CommittedProgress before middle)
      (rest : CommittedProgress middle after) :
      CommittedProgress before after

/--
Contract for the exact generic `Service.Interpreter` IO functions.  It says
nothing about an application's logical state, schema representation, compiler,
or migration; those remain ordinary Lean proof obligations.

An error may be a known rollback or an indeterminate commit result.  Therefore
the represented state either remains unchanged or advances through the same
successful operation.  This avoids the unsound promise that every commit-time
I/O error implies rollback.
-/
def ServiceRuntimeRefinesBackend : Prop :=
  ∃ represents : WorldRepresentation,
  ∃ storeOf : InterpreterStore,
    (∀ filename world, ∃ snapshot, represents filename world snapshot)
    ∧ (∀ filename world left right,
      represents filename world left ->
      represents filename world right ->
      left = right)
    ∧ (∀ interpreter left right,
      storeOf interpreter left ->
      storeOf interpreter right ->
      left = right)
    ∧ (∀
        (filename : System.FilePath)
        (config : PddPersistSQLite.Service.Config)
        (world : NativeWorld)
        (beforeSnapshot : StoreSnapshot)
        (interpreter : PddPersistSQLite.Service.Interpreter)
        (world' : NativeWorld),
      represents filename world beforeSnapshot ->
      PddPersistSQLite.Service.Interpreter.openResult filename config world =
        EST.Out.ok (Except.ok interpreter) world' ->
      storeOf interpreter filename
      ∧ represents filename world'
          (match beforeSnapshot with
          | none => some emptyDatabase
          | some state => some state)
      ∧ ∀ other snapshot,
          other ≠ filename ->
          represents other world snapshot ->
          represents other world' snapshot)
    ∧ (∀
        (interpreter : PddPersistSQLite.Service.Interpreter)
        (filename : System.FilePath)
        {result : Type}
        (operation : PddPersistSQLite.Service.Effect result)
        (world : NativeWorld)
        (before : PddPersistSQLite.DatabaseState),
      storeOf interpreter filename ->
      represents filename world (some before) ->
      match interpreter.fallibleHandler.run operation world with
      | EST.Out.ok (Except.ok observed) world' =>
          ∃ after events,
            represents filename world' (some after)
            ∧ PddPersistSQLite.Service.OperationStep
                operation before observed after events
            ∧ ∀ other snapshot,
                other ≠ filename ->
                represents other world snapshot ->
                represents other world' snapshot
      | EST.Out.ok (Except.error _) world' =>
          ∃ after,
            represents filename world' (some after)
            ∧ CommittedProgress before after
            ∧ ∀ other snapshot,
                other ≠ filename ->
                represents other world snapshot ->
                represents other world' snapshot
      | EST.Out.error _ world' =>
          ∃ after,
            represents filename world' (some after)
            ∧ CommittedProgress before after
            ∧ ∀ other snapshot,
                other ≠ filename ->
                represents other world snapshot ->
                represents other world' snapshot)

/-- Explicit SQLite/OS/FFI boundary for the generic reified service. -/
axiom service_runtime_refines_backend : ServiceRuntimeRefinesBackend

/--
Reviewed generic compiler boundary. The premise fixes a decodable fresh image;
the compiler's proof-carrying equality checks reject every non-round-tripping
next state before commit. Successful transaction schedules therefore refine
the logical action history, while ordinary failures remain explicit.
-/
axiom relational_compiler_refines
    [DecidableEq spec.State]
    (layout : PddPersistSQLite.RelationalService.Layout spec.State)
    (executor : PddPersistSQLite.RelationalService.Executor spec)
    (initialRoundTrips : layout.initialRoundTrips) :
    PddPersistSQLite.RelationalService.SuccessfulRefinementCertificate
      layout executor

/--
The exact native service boundary and the formal relational compiler share one
certificate. Consumers cannot claim logical refinement while omitting the
`Service.Interpreter`/`IO.RealWorld` boundary used by the executable handler.
-/
structure RelationalRuntimeRefinementCertificate
    [DecidableEq spec.State]
    (layout : PddPersistSQLite.RelationalService.Layout spec.State)
    (executor : PddPersistSQLite.RelationalService.Executor spec) : Prop where
  nativeRuntime : ServiceRuntimeRefinesBackend
  logicalRefinement :
    PddPersistSQLite.RelationalService.SuccessfulRefinementCertificate
      layout executor

theorem relational_runtime_refines
    [DecidableEq spec.State]
    (layout : PddPersistSQLite.RelationalService.Layout spec.State)
    (executor : PddPersistSQLite.RelationalService.Executor spec)
    (initialRoundTrips : layout.initialRoundTrips) :
    RelationalRuntimeRefinementCertificate layout executor :=
  { nativeRuntime := service_runtime_refines_backend
    logicalRefinement :=
      relational_compiler_refines layout executor initialRoundTrips }

/--
SQLite's committed-state recovery and the relational compiler refine the
logical lifecycle. This is the package-level SQLite/OS/FFI durability boundary,
not an application-supplied assumption.
-/
axiom relational_crash_durability
    [DecidableEq spec.State]
    (layout : PddPersistSQLite.RelationalService.Layout spec.State)
    (executor : PddPersistSQLite.RelationalService.Executor spec)
    (logical : PddPersist.DurabilitySpec spec.State)
    (initialRoundTrips : layout.initialRoundTrips)
    (initialFresh : logical.fresh layout.initial) :
    PddPersistSQLite.RelationalService.DurabilityCertificate
      layout executor logical

/--
Safety boundary for the package-generated relational migration compiler.  The
application supplies the pure logical migration proof; this axiom covers the
generated SQLite rebuild program, transactional DDL, and FFI correspondence.
It deliberately does not claim that migration cannot return a classified
failure.
-/
axiom relational_migration_refines
    [DecidableEq sourceSpec.State]
    [DecidableEq targetSpec.State]
    (migration :
      PddPersistSQLite.RelationalService.Migration sourceSpec targetSpec)
    (logical :
      ∀ source,
        migration.logicalRelation source (migration.migrate source)) :
    PddPersistSQLite.RelationalService.MigrationSafetyCertificate migration

end PddPersistSQLite.Trusted
