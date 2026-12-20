# pdd-persist-sqlite

The PDD SQLite adapter exposes one physical effect, a typed SQLite
transaction. Applications submit a `Service.TransactionProgram α` through
`Service.Interpreter`. This type specializes
[`SQLiteFormal.Transactions.Program`](../sqlite-formal/SQLiteFormal/Transaction.lean)
to the classified `PddPersist.Failure` channel. The native connection stays
inside the interpreter. [The SQLite runtime](../sqlite-formal/SQLiteFormal/Runtime.lean)
evaluates the program, commits a successful result and rolls back an abort.

## Serving with a configured store

Import `PddPersistSQLite.Driver` in a reviewed configuration to include
`PddPersistSQLite.driver` without importing the native interpreter. In the
entrypoint import `PddPersistSQLite.Setup`. For a driver at the head of
`storage.drivers`, and a server that takes a handler followed by command-line
arguments, the entrypoint can be

```lean
def main := (PddPersistSQLite.setup (cfg := storage) (.head _) "app.sqlite3").run serve
```

The server receives a `PddCore.FallibleEffectHandler
PddPersistSQLite.Service.Effect PddPersist.Failure` once opening succeeds.
Pass `Service.Config` after the path to specify SQLite or schema settings.
Opening a store does not run a schema migration.

For a certified HTTP service use `withStore` in the reviewed entrypoint.
It passes a `PddCore.StoreHandler Service.storeProtocol PddPersist.Failure`
to the callback. The application supplies its program and proof. Only the
adapter chooses the interpreter and its protocol.

```lean
def main := PddPersistSQLite.withStore (cfg := storage) (.head _) "app.sqlite3" {} fun h =>
  PddHttp.EntryPoint.runShared app (h.mapFailure fun failure => reprStr failure.kind)
```

Import [PddPersistSQLite.Driver.Protocol](PddPersistSQLite/Driver/Protocol.lean)
in proofs to use the same `ops`, `failed` and `recover` fields in the shared
model. Success commits the submitted operation. Failure either preserves the
database or loses the reply to that operation after commit. Recovery preserves
the committed image. SQL traces witness the commit internally and emit no
public application events. The native correspondence remains a trust
assumption. A new file starts at `PddPersistSQLite.emptyDatabase`. Existing
files require a separate argument about their history.

## Writing operations

Use `Service.TransactionProgram.execute` with a bound statement. A statement
failure aborts the transaction. Use `executeRaw` only to branch on an expected
SQLite error, for example a missing application table during initialization.
Codec errors can abort the same transaction. The application chooses its
tables, parameterized SQL, transaction scopes, retry records, backups and
migration program. The service executes those statements directly. Include
the relevant application representation and preservation of unrelated state
in the proofs. If row order matters, choose a supported ordering explicitly.

## Admitting a managed database

Set `Service.Config.schemaPolicy` to `some (schemaPolicy formats)` to protect
existing application tables. Supply a `Service.ManagedFormat` for each
accepted version. Include every table name reserved for the migration in
the registered layouts. Set `allowEmpty := false` to require a pre-existing
format marker. The default service configuration leaves schema selection to
the submitted program.

Admission compares the stored CREATE TABLE text with the DDL emitted by the
typed renderer. Even equivalent hand-written DDL can fail this strict check.
Non-unique secondary indexes may be declared per format and missing ones are
installed in the same write transaction as bootstrap or migration. Extra
columns, unknown triggers and indexes, conflicting reserved names and foreign
keys from auxiliary tables into managed tables stop a guarded operation.
Independent auxiliary tables are allowed. Native admission failures use the
existing failure channel and make no claim of progress for a modified store.

## Commit and recovery

`Service.DurabilityLaws` constrains each submitted operation. Success
corresponds to a commit of that operation. A reported error can leave the
previous committed image intact or follow a commit whose acknowledgement
was lost. Recovery preserves the last committed image. The healthy case
allows each formally successful transaction to run successfully.
`Service.referenceDurability` supplies a joint witness for the laws.
`Trusted.ServiceRuntimeRefinesBackend` states the optional correspondence
assumption for the selected native runtime and store identity.

[Progress.lean](PddPersistSQLite/Progress.lean) gives constructive proof
rules. For every database reachable at a deployment cut, build a
`Service.CanReturn` witness for the program with `execute`, `step`, `bind`
and `forIn`. Use `CanReturn.healthy` to lift that witness to any lawful
store. `CanCommit` leaves the successful result and final image existential.
An abort or a statement with no valid SQL transition cannot produce a
success witness.

For an application migration, `CanReturn.dropTable` can remove tables
in reverse dependency order. `CanReturn.createTable` and
`CanReturn.insertRow` work in dependency order. Supply the input row's
constraints using `SQLiteFormal.DatabaseState.AcceptsRow`.
`CanReturn.selectAll` reads the full projection in schema column order.
The `metadataInsert`, `metadataUpdate` and `requireFormat` rules use a
canonical single-row format table. Applications with additional control
rows can use the general statement rule for their own layouts.
[CertificateTest.lean](PddPersistSQLite/CertificateTest.lean) composes
these rules and rejects an insertion with an existing primary key.

## Historical verification

Each application retains the versioned opaque provider and its laws in
the release directory. The TODO example imports that exact source in both
Lake and the isolated replay. Its historical adapter proves that each
current SQLite outcome is allowed by the archived contract for the
submitted commit relation.

`SQLiteFormal.ReleaseV1.statementStep_iff` proves preservation of old
statements, excluding later additions such as the schema-emptiness query
and ordered SELECT. `Service.ReleaseV1.transactionRuns_iff` lifts that
correspondence to adaptive transactions with result-dependent branches.

The application can pass `sqliteHistory` to the toolkit in its Lake
configuration. This adds the archived `PddPersistSQLite.History.V1` source
to the SQLite package's import root without copying it into the library.
See the [sample configuration](../../todo-sample/lakefile.lean).

Run `lake test` here for the service model and native transaction tests.
The [sample's tests](../../todo-sample/tests/) check the historical bridge
and rejection of a different provider's law.
