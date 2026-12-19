# pdd-persist-filesystem

Formal filesystem persistence model for locally owned files.

Import `PddPersistFilesystem.Driver` to include
`PddPersistFilesystem.driver` in a reviewed `PddPersist.Config.drivers` list.
The permission authorizes the typed `FileEffect` vocabulary.

This package does not currently provide an OS interpreter and must not be
treated as an executable filesystem backend. It specifies the observable
protocol expected from a future runtime package: acquire an invocation-owned
exclusive lock, reject unknown future formats, stage and flush a replacement,
atomically publish it, and release the lock. The scheduler supplies the
invocation ID, so application code cannot claim another invocation's lock.

`filesystemModelBackend` exposes that relational model to `pdd-persist`.
`MigrationCertificate` keeps migration correctness separate from the protocol.
A released CLI can use `MigrationImplementation.release` and `deploymentModel`
to share this storage model with other processes and releases. The model gives
each process its archived migrate-on-open code, invocation-scoped locks and
temporary replacements. A crash discards unpublished replacements and keeps
the files already published. A single-actor interruption preserves the locks
and stages of surviving actors.

Run `lake test` to check concurrent opens of the same path. The old release
continues its pending migration after retirement, the competing call receives
`busy`, and crash cuts before and after publication recover the old and new
records respectively.

`PddPersistFilesystem.Client.model` also tracks which binary each process
is running and whether the user currently permits replacing a file. A change
of consent after staging takes effect at the atomic publish step. Its test
checks that refusal releases the caller's staged file and preserves the
original image.

A future runtime package must implement locking, temporary files, flush and
atomic replacement, then expose an explicit reviewed refinement boundary in
the same way as `pdd-persist-sqlite`.
