# prover-driven-toolkit

**[日本語の開発ガイド](docs/README.md)** · [新規作成](docs/getting-started.md) · [SQLite での保存](docs/sqlite-quickstart.md) · [永続化の実装](docs/persistence.md) · [状態の版管理](docs/history.md) · [仕様変更](docs/changes.md) · [リリース](docs/releases.md) · [CI](docs/ci.md)

This repository contains the Prover Driven Development core, adapter and
persistence packages, and the formal boundaries used by those packages.
The repository root is a Lake umbrella package; component packages retain
their own `lakefile.lean` and module boundaries.

The working TODO application is maintained in a separate companion repository.

## Packages

- `pdd-core`: contracts for effectful Lean functions, project/adaptor
  composition, artifact policy, deterministic generation, verification, and
  the shared Lake command workflow.
- `pdd-cli`: deterministic one-shot executable entrypoints, no-argument
  validation, and CLI project contributions for `pdd-core`.
- `pdd-http`: a `Std.Http`/OpenAPI adapter for `pdd-core`. It owns YAML parsing,
  HTTP request/response obligation generation, JSON codecs, routing, and HTTP
  server generation.
- `crypto-formal`: non-PDD-specific credential provenance, security-game, and
  negligible-advantage definitions.
- `pdd-crypto`: opaque credential effects, functional origin contracts,
  HS256/RS256, JWS/JWT/JWK key management, runtime profiles, and PDD project
  integration. Computational certificates use the separate interfaces in
  `crypto-formal` and are not implemented yet.
- `pdd-clock`: a stateful clock effect, serialized monotonic runtime,
  resolution/error profiles, and explicit native-refinement and UTC-accuracy
  trust boundaries.
- [pdd-evolution](pdd-evolution/README.md) models executable updates,
  historical cuts, safety and conditional progress under concurrent traffic.
  Its project contribution binds an update executable to its checked candidate.
- `pdd-persist`: storage-media-independent typed effects, shared-state
  concurrent execution, representation/history refinement certificates, and
  deployment/migration obligations.
- [pdd-persist-sqlite](pdd-persist-sqlite/README.md) connects typed SQLite
  transactions to PDD effects, classified failures, recovery and the
  versioned commit contract.
- `pdd-persist-filesystem`: a formal exclusive-lock, atomic-replace,
  migrate-on-open model for locally owned files. It does not yet include an OS
  interpreter.
- [sqlite-formal](sqlite-formal/README.md) supplies the SQL AST, statement
  semantics, result-dependent transactions and native SQLite interpreter.
  The consuming adapter states its native correspondence assumptions.

The root `PddToolkit` library imports every public package. Consumers can pin
one toolkit revision while continuing to import individual package modules.

## Architecture

`pdd-core` verifies Lean-level programs. A `PddCore.Program` is an effectful
Lean function with dependent request/response types. `ExecutionModel`,
`ProgramSpec`, and `ProgramSatisfies` state what its executions must satisfy,
including state transitions and emitted events.

`PddCore.EffectProgram` reifies result-dependent effects. `pdd-persist`
specializes it to a human-owned `ActionSpec`. Concurrent execution steps live
continuations over one shared state; it never runs calls independently and
shuffles completed traces. Invocation start, primitive effects, and invocation
return share one scheduler-assigned event sequence.

Adapters are `PddCore.Contribution` values. A contribution may add generated
files, typed operation contracts, import-root fragments, checked declarations,
policy checks, verification targets, and runtime targets. `PddCore.Project`
aggregates those fragments into one generated application interface,
obligation structure, contract root, verified root, and trust check. A project
also declares an artifact-role source policy. Core derives the generated-file
classification from actual contribution output and enforces role-level import
and capability rules without application-maintained declaration-name
allowlists. Core combines one domain contribution and any number of adapter
contributions in a single `PddCore.Project`. Consequently an HTTP server and a CLI executable can
share the same domain functions, be checked by one command, and be selected as
different runtime targets.

Concrete application execution uses a closed `EffectProgram`.
`PddPersistSQLite.Service`, `PddCrypto.Service`, and
`PddClock.Runtime` own its interpreters. The application chooses which
SQL statements belong to each transaction. Runtime targets can also register
a generated executable root; every generation/check overwrites it before
launch. The TODO executable therefore does not call an LLM-owned `IO` handler
or effect wrapper. Its reviewed `RuntimeWiring` composition root selects the
package interpreters. The TODO sample's effect vocabulary and orchestration are
LLM-owned, policy-restricted Lean code whose certificate proves that every
primitive operation and result-dependent branch refines the reviewed
application specification.
`PddCore.EffectSemantics` and `EffectProgramRuns` provide the relational
state/event semantics used to state contracts over complete effect histories.

`pdd-http` contributes three deterministic artifacts for an OpenAPI document:

- HTTP routing/projection/refinement obligations;
- OpenAPI-derived request/response structures, JSON instances, and property
  statements;
- a real `Std.Http.Server` entrypoint that decodes JSON or URL-encoded forms,
  invokes the configured Core-level function, and encodes JSON or textual
  responses.

The generated server accepts an adapter-independent invocation and receives an
`ApplicationResult` from the Core-level program. It maps configured releases
to headers, optionally manages credential cookies, and maps the domain response
to HTTP. Authentication is an explicit application-supplied capability rather
than a required application shape. The application program does not construct
`Std.Http` requests, responses, or headers.

Generated JSON decoders enforce supported OpenAPI integer, string-length, and
array-length constraints. Unsupported validation forms fail generation instead
of being silently ignored. String enum codecs preserve the original wire
values independently of sanitized Lean constructor names.
Authorization and cookie inputs reject duplicates and ambiguous simultaneous
credentials. OpenAPI HTTP Basic, bearer, and cookie schemes can be projected as
source-preserving credential presentations. Redirect helpers implement query,
fragment, and `form_post` response modes with canonical parameter encoding.

The TODO sample supplies domain-specific specifications, physical
implementation/proof slots, OpenAPI statements, and adapter configuration.
HTTP/JSON
implementation source is generated by `pdd-http` and is not an LLM-owned
artifact.

The TODO sample owns its physical layout, SQL operations, data codecs,
transaction boundaries and migration procedure. The reviewed state and
logical actions constrain their observable results. The common SQLite
interpreter executes the submitted statements and their continuations.
The application proves how the physical database relates to its logical
state. [SQLite progress rules](pdd-persist-sqlite/PddPersistSQLite/Progress.lean)
help construct successful transaction paths from facts about the input
database and the values to be written.

Persistence lifecycles are modeled as process epochs that may stop or crash
with live invocations. A human-owned durable projection fixes which logical
data must survive. A quiescent global restart preserves that projection, while
unreturned operations may be reflected only when their logical effect had
already occurred. In the SQLite model a native error can follow rollback
or loss of the reply to the submitted transaction after commit. Separate
steps describe other writers. A provider's native correspondence remains
an explicit assumption.

`pdd-crypto` reifies random-carrier generation, digest and HS256/RS256 signing
and verification, opaque signing-key generation, password hashing and
verification, and carrier-verifier derivation. Its JOSE layer supplies compact
JWS, RSA JWK/JWK Sets, retained-key rotation, and registered JWT claim
validation with explicit issuer, audience, algorithm, lifetime, skew, and age
requirements. Applications can persist
verifiers while releasing the bearer carrier only through an adapter-owned
boundary. Functional native refinement, runtime-profile acceptance, and
computational security are separate claims. A profile records algorithms and
work factors; it is not itself a computational-security proof. Such a proof
additionally requires a reviewed adversary cost/admissibility model and a
concrete advantage certificate.

## Ownership

Human-reviewed files include Lake/toolchain configuration, the declarative
project manifest, OpenAPI and Lean specifications, and explicit trust grants.
Final acceptance roots and binding wrappers are deterministic generated
artifacts. Human-file integrity
is enforced outside PDD, for example by snapshotting before LLM work and
reviewing every diff.

The specification gate compares the expected generated files with the
checkout and reports stale inputs. LLM-owned
implementation and proof files are policy-restricted but are not trusted merely
because they compile. Full acceptance requires every generated property to be
bound into the final verified artifact and checked with `lean --trust=0`.

The TODO sample constructs one model for the SQLite, crypto, and clock laws.
Native correspondence is an explicit premise for claims about installed
providers. The acceptance gate rejects raw project and library axioms throughout
the import closure and checks the transitive foundation dependencies of exported
proofs. See [released implementations](pdd-core/PddCore/README.md#released-implementations)
for saving application specs, implementations, drivers and proofs, then checking
them against their versioned provider interfaces.

Imported historical schemas may instead be classified as externally pinned
baselines. PDD records that ownership class but does not hash-lock the files;
immutability belongs to repository, CI, and release controls outside PDD.

## Specification and release checks

Use [the state and release commands](pdd-core/PddCore/README.md#released-implementations)
to seal state definitions and their parent migrations, check a specification
without the next implementation, and prepare a deployment from two approved
Git commits. Fetch the full repository history first. Each implementation
release introduces a new execution interval even when the surface state is
unchanged. Changes to the state between deployments compose in order.

The generated [update binding](pdd-evolution/PddEvolution/Project.lean)
checks the shipped candidate against its reviewed model. Atomicity concerns
the whole update, including lost replies, outstanding requests and retries.
The deployment check separately compares each active process role, launch
mode and binary hash with the build records selected for the rollout phase.

## Commands

Build every public toolkit package from the repository root:

```bash
lake build
```

Component packages can still be built and tested independently from their own
directories. `pdd-core`, `pdd-http`, `pdd-crypto`, `pdd-clock`, `pdd-persist`,
and `sqlite-formal` currently provide package-local `lake test`
drivers.

For a new HTTP service, follow the [Lake setup guide](docs/getting-started.md).
The application defines its own `PddCore.Project` and exposes
`PddCore.Command.dispatch` through a Lean executable. The `pdd.*` scripts
are defined by the consuming project's Lake file. The starter includes
`pdd.generate` and `pdd.check`.

The companion TODO repository demonstrates the complete generation, policy,
full verification, HTTP runtime, and restart-durability workflow.

Native SQLite execution is supplied by the upstream `leanprover/leansqlite`
package pinned by `sqlite-formal`. SQLite and its native build configuration
are therefore external dependencies rather than toolkit-owned source.

## Trust Boundary

The toolkit does not prove the Lean compiler, Lake configuration, CI machine,
`Std.Http`, cryptographic primitives, OS storage stack, or native SQLite
implementation from first principles. Those components remain in the external
TCB. PDD gives SQLite history and crash recovery separate explicit assumptions
and checks that application proofs do not silently add other axioms.
