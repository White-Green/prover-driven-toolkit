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
Continuation-based transaction programs that branch on statement results are
provided by the separate `pdd-persist-sqlite` adapter.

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
lake build SQLiteFormal.AST SQLiteFormal.Semantics
```

The aggregate `lake build` also builds the native FFI. This package pins an
upstream `leanprover/leansqlite` Git revision through Lake. SQLite source and
native compiler selection are owned by that external package rather than this
repository.
