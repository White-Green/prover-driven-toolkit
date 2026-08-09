# pdd-persist-filesystem

Formal filesystem persistence model for locally owned files.

This package does not currently provide an OS interpreter and must not be
treated as an executable filesystem backend. It specifies the observable
protocol expected from a future runtime package: acquire an invocation-owned
exclusive lock, reject unknown future formats, stage and flush a replacement,
atomically publish it, and release the lock. The scheduler supplies the
invocation ID, so application code cannot claim another invocation's lock.

`filesystemModelBackend` exposes that relational model to `pdd-persist`.
`MigrationCertificate` keeps migration correctness separate from the protocol.
A future runtime package must implement locking, temporary files, flush and
atomic replacement, then expose an explicit reviewed refinement boundary in
the same way as `pdd-persist-sqlite`.
