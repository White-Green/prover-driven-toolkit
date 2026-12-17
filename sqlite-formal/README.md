# sqlite-formal

`sqlite-formal` is an independent Lean package for a formal SQLite boundary.
It is intentionally not named with a `pdd-` prefix: the package exposes a
formal SQLite-flavored AST, transaction semantics, and a runtime wrapper over
`leansqlite`. It deliberately does not assert an FFI refinement axiom; a
consumer defines that boundary for the exact runtime it selects.

The public sqlite-formal API does not provide raw SQL string execution. Callers
describe work through `SQLiteFormal.BoundStatement` and
`SQLiteFormal.TransactionProgram`; the runtime module renders the AST to
prepared statements internally and binds values through `leansqlite`.
For transactions that branch on earlier results, use
`SQLiteFormal.Transactions.Program Failure Result`. The execution relation
`Transactions.Runs` records each statement and its result, including the
working image on abort. `Runtime.runProgram` commits a successful program
and rolls back a typed failure. Applications supply their own failure type.

The runtime supports UTF-8 databases. It checks integer parameters, defaults
and limits against the signed 64-bit range before execution. For TEXT values
containing U+0000 it binds length-delimited bytes and casts them to TEXT.
TEXT results are decoded from their complete UTF-8 bytes. SQL identifiers,
DDL defaults and paths containing U+0000 are rejected.

Inside an explicit transaction a single assignment may adjust its own
INTEGER column by one. Before the UPDATE the interpreter checks every
matching row for non-integer values and overflow using the same WHERE
clause and bindings. Other arithmetic remains outside the native subset.

When selecting a managed schema, pass the same `Runtime.SchemaPolicy` to
`Runtime.open` and `Runtime.runProgram`. Opening inspects the existing layout
before setting a persistent journal mode. The adaptive transaction rechecks it
under its own lock, then verifies the final layout before a write commits.
The low-level statement API remains available independently of this policy.

Ordered queries support one integer primary key, ascending or descending,
with an optional limit. The formal interpreter sorts matching rows before
projection and limiting. The native interpreter checks the key against
schema metadata and delegates the ordered query to SQLite. Both reject
multi-key ordering and ordering by a non-key column.

[Progress.lean](SQLiteFormal/Progress.lean) contains constructive SQL
proofs. `DatabaseState.createTable` adds a fresh table whose foreign keys
refer to existing tables. `dropTable` removes an unreferenced table.
`insertRow` preserves the constraints when the input row has a valid shape,
fresh keys and existing reference targets. `readTable` projects all columns
from rows stored in schema order. Each proof constructs the transition
from facts about its inputs.

Parameter bindings remain in the formal `TransactionProgram`; they are not
dropped at the runtime/semantics boundary. Successful statement semantics
compute SELECT results and exact INSERT/UPDATE/DELETE state changes, and require
row/schema, NOT NULL, uniqueness/primary-key, and foreign-key invariants.
Failed transactions restore the transaction's initial state.

`SQLiteFormal.Semantics`
models database execution as a `DbHistory` containing events, program order,
reads-from, version order, and real-time order. Isolation guarantees are stated
as predicates such as `SerializableHistory`, `SnapshotIsolationHistory`, and
`SQLiteAllowedHistory`. The package intentionally contains no axiom that claims
its FFI implements those semantics. A consumer must place that native claim at
an exact, reviewed runtime boundary.

`pdd-persist-sqlite` supplies that boundary for its private, package-produced
runtime observations. Applications approve the higher-level
`PddPersistSQLite.Trusted` declarations only where needed; importing
`sqlite-formal` does not silently add trusted assumptions.

Crash recovery remains separate. `CrashRecoveryRefines` states that a
supported file-backed configuration recovers the last durable database state.
It requires a durable journal mode and `FULL` or `EXTRA` synchronization.
The consuming runtime boundary must keep filesystem, operating-system, and
power-loss durability assumptions separate from ordinary execution semantics.

## Build

The pure formal layers can be checked independently:

```bash
lake build SQLiteFormal.AST SQLiteFormal.Semantics SQLiteFormal.Transaction SQLiteFormal.Progress
```

The aggregate `lake build` also builds the native FFI. This package pins an
upstream `leanprover/leansqlite` Git revision through Lake. SQLite source and
native compiler selection are owned by that external package rather than this
repository.
