# pdd-persist-sqlite

SQLite-specific persistence backend for `pdd-persist`.

`PddPersistSQLite.Service.Interpreter` owns the native connection. Its only
public database effect is a transaction containing a reified, typed
`Service.TransactionProgram`; applications cannot obtain a connection, issue
raw SQL, or run an `IO` callback inside the transaction. Statement failures and
codec failures abort before commit and are returned as classified
`PddPersist.Failure` values.

`RelationalService.Layout` maps a logical Lean state to normalized table rows
and decodes those rows back to the logical state. The generic compiler:

- loads the declared tables in one `BEGIN IMMEDIATE` transaction;
- runs one proof-carrying pure action executor;
- checks the target encode/decode round trip;
- emits row-level `INSERT`, `UPDATE`, and `DELETE` statements by primary key;
- commits only after the resulting relational state has been validated.

No singleton application-state blob or application JSON codec is part of this
package.

`RelationalService.Migration` contains source and target layouts plus one pure
logical migration function. The package generates the physical migration: it
decodes the source, applies that exact function once, validates the target,
rebuilds the application tables, and publishes the new format marker in the
same exclusive transaction. `prepareMigrationProgram` implements the
single-owner migrate-on-open protocol and rejects unknown versions. Shared
stores instead use the staged rollout obligations in `pdd-persist`.

`sqlite-formal` supplies the statement AST and formal semantics. The runtime
renderer accepts only that supported AST; unsupported syntax fails explicitly.
The native SQLite/OS/FFI correspondence remains visible in
`PddPersistSQLite.Trusted`. Applications must explicitly allow the exact
native service, relational compiler, durability, and migration axioms they
use. Logical action correctness and logical migration correctness remain
ordinary application proof obligations. The ordinary `PddPersistSQLite`
import root intentionally does not import `PddPersistSQLite.Trusted`; reviewed
trust bindings must import that module explicitly.
