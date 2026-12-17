# pdd-persist

`pdd-persist` is the storage-media-independent persistence layer for PDD.

## Checking a partial read

[`ObservedCommit`](PddPersist/ObservedCommit.lean) ties the response and both
observations to one action and one selection of keys. Define the selection
from the request and pre-state in reviewed code. Independently specify which
rows the two observations must account for. Otherwise an implementation
could skip the query and validate its empty result against the same empty
input. The TODO sample uses this rule for the bridge and current drivers,
including the owner filter for listing tasks.

State exactly what the observation covers. Check preservation of omitted
rows and append-only data separately. A proof for selected rows alone does
not imply refinement of the entire database. Use
[`AllConcreteExecutionsRefine`](PddPersist/Refinement.lean) when the claim
is about whole histories and representations.

## Deployment and stored state

`PddPersist.Deployment.Reach` describes every finite execution prefix from a
declared initial store. Each admitted input runs the program in its archived
release. The configuration retains the plan node, shared world and typed pending
frames. A rollout changes admission while existing calls keep their original
inputs and continuations. A process failure may lose a reply after a durable
write, and an actor crash can leave other actors running.

To extend an existing deployment use `Model.following` with the preceding
system, approved cut predicate and revision, phase and world relations.
`PhysicalCarry` preserves each pending call's identity, actor, release,
input and residual program, together with the allocator's next ID.
`PhysicalCarry.drained` requires that the preceding queue was empty when
the successor starts empty. [DeploymentTest.lean](PddPersist/DeploymentTest.lean)
follows a request admitted under A, completed after B retires that entry,
and still visible to C despite all three sharing one schema.

Use `Reach.invariant` to prove safety at arbitrary cuts and `Reach.simulate` to
embed the old graph in an extended deployment. `Step.protocolStep` connects
admission, successful effects and return values to the core protocol scheduler.
`Deployment.Certificate` pairs a joint witness for all library laws with a
theorem for every interpretation satisfying them.

For a rolling release, register an independent admission predicate on the
last and next configurations in `rollover.continuity.admission`. It takes
the same provider arguments as the epoch and handoff. Put it in a reviewed
module. The registered `coverage` theorem must prove
`(handoff ...).Certified (admission ...)`. This checks that every outgoing
cut has a successor and that **every** proposed successor satisfies the
approved activation policy. The policy can permit a phase change or require
the previous phase. [DeploymentTest.lean](PddPersist/DeploymentTest.lean)
exercises both choices against the same total adapter.

`PddPersist.Evolution` starts a controller at any reachable deployment cut,
including all pending version-specific continuations. Ordinary application
and recovery turns retain their deployment semantics. A controller operation
that changes admission must provide its own trace of permitted deployment
steps. `controllerPrefix` maps the complete interleaving and its observations
back into the deployment history, including operations whose reply was lost.

`OneShot.Valid` ties each commit event to its admitted entry and the change in
its durable receipt. Its trace theorems establish at most one commit per key,
and exactly one from a clear receipt to a confirmed receipt, including retries
and lost replies. `PddPersist.Maintenance` implements atomic snapshot capture,
restore, format changes and same-format repairs over a generic payload. A
restore request has an immutable snapshot reference and advances the store
generation. Its receipt and the snapshot catalog must survive restoring the
image. An adapter implementing this protocol must provide this publication and
recovery boundary.

Run `lake test` in this package to check the one-shot retry and restore examples.

## Single-release storage and adapters

- `StoreM` reifies typed logical storage effects.
- Core's `ProtocolSchedulerStep` interleaves live continuations over one shared
  state. It does not shuffle traces obtained by running requests independently.
- Invocation start, logical effects, and invocation return are one globally
  numbered event sequence, allowing linearization and real-time constraints.
- `Backend` delegates physical states and global histories to media packages.
- `StatePred World` is a predicate on an external state. A
  `Representation Surface World` selects one such predicate per surface value.
  The refinement, recovery and migration certificates apply it as
  `represents logical world`. Independent stores can use the existing
  `EffectSemantics.sum` to interleave their operations.
- A project can fix its observed state to `Representation.ofReader model (serve .read)`
  and give the implementation ownership of `serve`. The project registers the
  available effects and their execution model. The implementation picks the
  storage layout and may read several stores. A represented value has at least
  one successful read, and every successful read at that cut returns that value
  with the same physical state. `none` represents an unavailable read. An update
  proves the relation between the preceding edition's served read and the new
  edition's served read across the actual migration. The two-store regression
  exercises a cut between copying a value and retiring the old copy.
  [Store relocation example](PddPersist/StoreRelocationTest.lean)
- Every backend exposes the values returned by completed invocations in
  externally visible completion order.
- `ObservableHistoryRefines` is framework-defined. It requires identical
  invocation context, dependent return values, completion order, and real-time
  order; applications cannot replace it with a weaker custom history relation.
- Internal backend events are not required to match logical events one for one.
  Extra representation-preserving reads, transactions, caches, and similar
  work may be logical stuttering steps.
- `RefinementCertificate` requires nonempty initial states, uniqueness,
  reachability, compiled-execution existence, operation, invariant, fixed
  observable-history, and whole-execution refinement proofs.
- `AllConcreteExecutionsRefine` does not accept a representation relation as a
  caller assumption; a logical explanation must be produced for every compiled
  concrete run from a reviewed initial physical state.
- `BackendExecutionWitness` keeps the concrete backend history existentially
  inside `Prop`. `runtime_execution_refines` derives the logical state and
  observable completions without requiring an executable interpreter to emit
  or retain a proof trace.
- `Failure` classifies connection, busy, constraint, codec, corrupt-data,
  incompatible-format, and backend failures without erasing them into strings.
  A concrete backend must construct these values at its reviewed runtime
  boundary before an HTTP or CLI adapter selects an externally visible result.
- `LogicalExecutionPrefix` and `OperationExecutionPrefix` may stop with live
  invocations, so a crash is not restricted to request boundaries.
- `DurabilitySpec` is a human-owned projection from logical state to the data
  that must survive process loss.
- `PhysicalDurabilitySpec` is backend-owned and requires every recovery
  relation to preserve its physical durable projection.
- `DurabilityCertificate` uses a fixed epoch-by-epoch refinement: fresh boot,
  stop/crash, restart, completion values, real-time order, representation, and
  durable projection must all agree.
- A stopped epoch must be quiescent. A crashed epoch may retain pending
  invocations; effects that occurred before the crash remain visible after
  recovery even when their response was lost.
- A physical migration relates the logical states defined by its source and
  target action specifications. Format versions identify the stored
  representations during a mixed-release rollout.
  `PddPersistFilesystem.MigrationCertificate` states the obligations for
  locked, crash-recoverable migration of a local file on open.

Physical layouts may be generated and proved by an LLM, fixed by a human, or
imported as an externally pinned baseline. Baseline immutability is enforced by
the outer repository/release system rather than by hashes inside PDD.

Application-specific persistence obligations are generated by the owning
application toolchain from `PddCore.ActionSpec`. `pdd-persist` deliberately
does not contain templates that assume endpoint, request, response, or logical
state names.
