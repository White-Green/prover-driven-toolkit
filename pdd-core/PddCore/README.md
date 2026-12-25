# PddCore

`PddCore` is independent of HTTP, CLI conventions, and application domains.

It provides:

- `Program`, `ExecutionModel`, `ProgramSpec`, and `ProgramSatisfies` for
  contracts over effectful Lean functions;
- `EffectProgram` for typed result-dependent primitive operations and
  `EffectSum` for combining several adapter vocabularies;
- package-owned `EffectHandler` composition for independently supplied effects;
- generalized execution traces for adapter-owned effect semantics;
- `Contribution` and `Project` for combining one domain with multiple adapters;
- deterministic generation, ownership/import/syntax policy, Lake build, and
  `lean --trust=0` checks;
- declaration-scoped external-axiom policies audited by a fixed checker for
  every full verification target;
- deterministic executable-root generation and runtime target selection after
  the target's configured verification scope has passed;
- one adapter-independent executable-root configuration shared by HTTP, CLI,
  and future adapters;
- the generic command dispatcher used by a consumer-owned `PddProjectTool`
  executable (`init`, `generate`, `policy`, `check`, `targets`, and `run`).

Artifact classes are exclusive. Besides human-owned, deterministic generated,
and untrusted LLM-owned files, Core supports externally pinned baselines whose
immutability is enforced by the outer repository/release system.

Run `lake exe pdd.ci --help` in a pinned `pdd-core` checkout for the standalone
[CI verifier](Ci.lean). The workflow supplies the base and candidate commit
IDs and, for a release, the approved specification commit.
For a specification PR it runs the consumer's `lake run pdd.check --no-llm`.
For a release it checks the approved Git tree or prepared edition, then runs
`lake run pdd.check`, `lake build` and `lake test`. See the
[HTTP example](../../docs/ci.md) for the checkout layout.

Source checks classify every Lean file by one artifact-root role, enforce the
transitive role dependency graph for project imports, including generated
intermediates, and apply reviewed allow/deny prefixes to external modules.
Generated files do not grant their consumers additional import authority.
Every verification root must be a classified project module. Each non-LLM root is
separately checked for any reachable
LLM-owned module. Lean syntax trees distinguish declarations, attributes,
identifiers, literal text, and expressions inside string interpolations.
The checker uses the pinned standard parser environment plus explicitly
reviewed package grammars in `reviewedSyntaxModules`; application modules cannot
be registered as parser providers. It never loads an application's elaborators
to inspect its source. Reviewed tooling can use
custom syntax, whose final validation remains the ordinary Lean build.

The forbidden-identifier list is an error-catching lint, not a capability or
security boundary: inferred types and aliases can avoid spelling an identifier.
Security claims must instead follow from import facets, inaccessible
constructors, fixed obligation types, and the final handler-composition proof.

A consumer provides `PddProject/Main.lean`, imports `PddCore.Command`, and
dispatches a concrete `PddCore.Project`. Adapter packages only construct
contributions; Core owns their composition and the shared development gate.
The tooling executable must set `supportInterpreter := true` in Lake so the
pinned standard Lean parser extensions are available to the AST checker.
Runtime targets may register a `RuntimeEntrypoint`; generation and every check
overwrite that exact executable root before it can be built or launched.
Artifact locations must be canonical project-relative paths. Ownership and
duplicate checks run before the first write, and existing path components
must not redirect through symlinks, junctions, or filesystem aliases.
Outputs are written to exclusive temporary files in the destination directory
and renamed into place, so an existing hard link cannot overwrite reviewed input.
Generation-only configurations are supported, but cannot pass a verification
gate without a source policy and verification targets. Full verification
requires a full-scope target covering the generated verified root and every
generated public certificate.

## External assumptions

A full `VerificationTarget` must provide an `AssumptionCheck`. Each
`AssumptionRule` names the public declarations to inspect and the exact
foundational axioms they may depend on. The maximum set is `propext`,
`Classical.choice`, and `Quot.sound`. An empty list requires axiom-free proofs.

Core renders an informational audit manifest deterministically. The full gate
calls the compiled `AssumptionCheck.audit` directly, loading the verified root
as declaration data with extension loading disabled. It traverses declaration
types and values without invoking imported command elaborators, attributes,
initializers, or persistent-extension hooks. It also rejects raw axioms declared
outside the resolved Lean distribution throughout the import closure, including
unused declarations. Provider guarantees are local hypotheses with a joint
model witness checked under the same foundations.

## Released implementations

Use `PddHistoryTool spec next` and `spec seal` to record a surface state and its
reviewed migration from the previous state. CI runs `spec check --base <commit>`
on the specification branch. On the implementation branch, `release prepare
--base <released-commit> --spec <approved-commit>` archives the running version
and composes the state changes. After committing the implementation and its
proofs, run `release check` with the same two commits. The TODO sample exposes
these commands through `lake run pdd.spec` and `lake run pdd.release`.
See [state history](../../docs/history.md), [release preparation](../../docs/releases.md)
and the [design notes](../SpecHistoryDesign.md).

For projects with versioned modules, point the default Lake build at
`ReleaseHistory.Current` using the single-module glob `.one`. Preparation
imports the edition's `verificationModules` and runtime drivers there. List
test programs such as `tests.RollingStore` under `edition.testModules`
and use `ReleaseHistory.Current.tests.RollingStore` as their Lake executable
root. For the initial adoption, the root imports `tests.RollingStore`.
Subsequent preparations generate it from the same test source, qualify
edition-local imports, and include test-only dependencies in the candidate.
Use ordinary, relative application names in those tests. An explicit
`_root_` reference always selects a global declaration.

`spec next` starts a successor with aliases for the public names declared in
`state/config.json`. Replace the declarations you change and fill in the
migration relation. `spec seal` reports names added or removed since drafting,
and `spec check --base` compares the list with the base commit.
The first node lists the names to define. Running
`spec next` again resumes the same draft, fills missing files after an
interruption and leaves existing edits intact. If the draft record was lost,
only an unchanged template can be recovered automatically. Review edited
orphan sources and use `spec seal --node NAME` to validate their parent.
`spec seal` checks their ownership and compiles a temporary copy of the new
public alias module before changing the node manifest or head. An invalid
alias leaves the draft available for corrections. If `release.config.json`
registers a `projectTool`, `spec check` asks it to render the project in memory,
compares the result to the checked-in generated files, and compiles its
`nonLlm` verification roots. Regenerate stale artifacts with the project's
`generate` command. The new implementation and proofs can remain unfinished.

Fetch the full Git history before both release preparation and verification.
A shallow boundary would be mistaken for a repository root in the archive.

For a reproducible adjacent dependency, set `dependencies` in
`release.config.json` to entries such as
`{"path":"../pdd","commit":"<full git commit ID>"}`. Keep the old and new
objects available locally. The release tool reads the old pins from the base
commit. It captures the old application first, then uses the approved
specification commit's pins, `lean-toolchain` and `lake-manifest.json` in a
fresh workspace when they change. The archive records the old dependencies
and `release.lock` records the new ones. A change to another configuration
field requires a separate release policy change. Local `sha256` pins from
`release pin-dependency <path>` include untracked, nonignored files and
require the matching working tree to remain available.

If a release supplies a storage reader, register its protected declaration
in `rollover.storage` as a `module` and `name`. The next edition imports
the shipped value as `PreviousRelease.storage` and the composed state path
as `PreviousRelease.migrate`. The first adoption supplies the legacy reader.
For later preparations the kernel compares both aliases against the archived
declaration and the generated migration relation. A storage-only release
has an equality relation, even when its reader and schema change.

The compiler named in a sealed state manifest records its provenance.
Checks recompile the original sources with the selected compatible toolchain
and keep the existing state head and ancestor hashes.

For deployment checks, register the `deployment.roles` and `deployment.phases`
objects in the destination's `release.config.json`. A role names an artifact,
launch mode and source commit (`base` or `target`). Each phase lists the exact
active roles. The protected build job records its binaries with `record-build`.
Pass `--base` and `--target` to `check-environment` to identify the transition.
Use one `--build` per active commit, even when several roles run the same binary.
At adoption both commit IDs refer to the adopted commit. A baseline role can
specify `adoptionArtifact` for a separate historical executable recorded in
that build. On subsequent transitions it uses the baseline's ordinary `artifact`.
Once the old release retires, it still identifies the baseline but no longer
needs a build in the active set. See the [TODO configuration](../../../todo-sample/release.config.json)
and [example observations](../../../todo-sample/state/README.md).

Lake runs the Lean tools in [Archive](Archive). [Release.lean](Archive/Release.lean)
captures and verifies the source inventory, and [History.lean](Archive/History.lean)
recompiles the selected modules and invokes the proof auditor.
[Update.lean](Archive/Update.lean) builds, checks and applies a native update.

From the application package, freeze a proof history under an archive root.
The command prints the generated revision ID and the full manifest SHA-256,
separated by a space. Use those values for `REVISION` and `SHA256` below,
and register them with the resulting path in `Project.releaseArchives`.

```sh
lake exe PddProjectTool freeze releases --policy releases/history-policy.json
lake run pdd_core/releaseArchive verify "$REVISION" "releases/$REVISION" "$SHA256" --linked
```

A history directory contains ordinary Lean files under their import names and
a `release.json` inventory. The directory name has the form
`vYYYYMMDDHHmmSSZ-<16 hex digits>`. The timestamp is the UTC time of capture,
recorded to whole seconds in `archivedAt`. The suffix consists of the first
16 digits of the SHA-256 of the final manifest bytes. Verification uses the
full digest. The `parents` field records ancestry, including branches.
The policy selects the versioned application
modules that define the spec, implementation, driver, and proofs, and names
the public declarations to check. The driver determines the operations the
old HTTP server, CLI, or other adapter could submit. Give each edition distinct
module and declaration names so old and new theorems can coexist in Lean.
A consumer can point a Lake library's `srcDir` at the release directory to
import its proofs directly. Preserve source bytes and line endings on checkout.

The optional sections of the policy are:

| Field | Meaning |
| --- | --- |
| `contracts` | Standalone, edition-qualified public interface modules. Each lists its opaque `operations`, proved `laws`, and other public `symbols`. A checked inhabitant of the provider's law-carrying type witnesses joint satisfiability. |
| `foundationModules` | Shared modeling vocabulary available on the verifier. The history pins the elaborated declarations it actually uses, including their transitive dependencies in this vocabulary. Editing an unrelated definition does not change the pin. |
| `statements`, `statementSources` | Local expanded predicates and optional named claims in a specification library. At capture, the checker compares the expanded definition with the named claim in Lean. Replay uses the saved predicate. Any application theorem about it needs a proof. |
| `historicalModules` | Modules whose declarations come from a previous checked history. Pass its directory with `--parent "releases/$REVISION"` when freezing its successor. The manifest binds the path and digest. |

Verification checks the file inventory, rebuilds the saved
Lean sources in a separate module search path and audits their declarations.
It follows references in types, implementations and proofs. Unsupported
imports, private provider internals and new axioms fail verification. Ordinary
`verify` replays the archive even if the application's working copy has changed.
`--linked` also checks the source bytes that the consumer's Lake workspace
actually resolves. The normal project check uses this mode. Keep parent
directories at the recorded application-relative paths or supply them with
`--parent` during verification.

The archive carries the used shared definitions as Lean source in
`interfaces/`. Replay compiles them with the active compiler and compares
the resulting public declarations to the saved terms. The shipping check
separately audits what the live application imports.

Keep provider modules version-qualified. When removing an old API module
from the current library, expose its saved module to Lake in the package
owning that namespace. Use the archive root for a saved contract, or the
archive's `interfaces/` directory for a saved foundation. The
`ArchivedSQLiteContracts` library and `tests/HistoryArchive.lean` show
both cases. Distinct meanings cannot share a Lean declaration name in a
single build. Give the new provider its own name and prove any necessary
correspondence between the two state types.

Capture records supported Lake elaboration options per module. These include
`autoImplicit`, `relaxedAutoImplicit`, `warningAsError`, `debugAssertions`,
`maxHeartbeats`, `maxRecDepth`, `synthInstance.maxHeartbeats` and
`synthInstance.maxSize`. The verifier reapplies them when compiling frozen
sources. A workspace with an unsupported compiler switch or plugin gets a
capture error. A statement source can belong to a Lake package or to the
pinned Lean distribution.

## Shipping a proof-carrying native update

Run these commands from the application package. Place the outputs outside the
source tree. The TODO sample supplies `releases/update-mixed23.json`; its
recorded predecessor is `releases/v20260801090000Z-249402b74fc8b1ae`.

```text
lake run pdd_core/releaseArchive build-source todo-mixed23 ../mixed23-source --entry PddTodo.Generated.EvolutionBinding:PddTodo.Trusted.shippedUpdate
lake run pdd_core/updateArchive freeze releases/update-mixed23.json ../mixed23-source <MANIFEST_SHA256> ../mixed23.pdd-update --parent releases/v20260801090000Z-249402b74fc8b1ae
lake run pdd_core/updateArchive check ../mixed23.pdd-update <UPDATE_SHA256> --target target.json
lake run pdd_core/updateArchive apply ../mixed23.pdd-update <UPDATE_SHA256> --target target.json --receipt ./attempt-001
```

The first two commands print their respective SHA-256 values. Publish the
update digest through the deployment's existing trusted release channel. A
digest computed from an untrusted download does not authenticate the publisher.
For explicit approval of a particular native image, pass
`--expect-runner-sha256 HEX` to `check` or `apply`. Both commands print the
verified native digest and the canonical JSON digest of the full target
configuration. Supply `--expect-target-sha256 HEX` when applying a previously
approved configuration to detect a changed database path or argument list.
A native rebuild on another host or at another time
may produce different executable bytes; a frozen archive preserves the exact
image produced by its builder.

When freezing a prepared release, use the generated
`ReleaseHistory/Current/PddTodoUpdate.plan.json` and the entry and identity
from that plan. The verifier checks the reconstructed workspace against the
build-source inventory and runs the same edition, executable and migration
checks using its Lake package overrides. It needs no Git checkout at that point.

The sample deployment uses an existing local SQLite database. Use its
absolute path because each run starts in a fresh extraction directory.
The runner receives literal arguments without a shell. The TODO update
accepts only an empty argument list and completes in one invocation.

```json
{
  "baseline": {
    "release": "v20260801090000Z-249402b74fc8b1ae",
    "sha256": "249402b74fc8b1ae38d4e7f8c17e35d29f092e9af417a60d1760c31cfa17a1a2"
  },
  "environment": "todo-sqlite-wal-v1",
  "args": [],
  "env": { "PDD_TODO_DB": "/data/todos.sqlite3" }
}
```

Each update plan specifies the following inputs.

Store the JSON plan in the destination application's source tree before
freezing its source release. Freeze and check compare the complete plan with
that immutable copy, including its project gate and native configuration.

- `before` and ordered `intermediate` entries identify previously distributed
  source releases by release name and manifest digest. Supply every such directory
  with `--parent`, together with any other predecessor directories referenced by
  the destination snapshot. A predecessor can be source-only. `after` is the
  name of the destination source release. Its digest is supplied separately
  to avoid making the archived source depend on its own hash.
- `environment` identifies the reviewed external execution contract, including
  the meaning of the target-specific live-state guards. `runtimeEnv` lists
  application variables with the `PDD_` prefix. The target must supply
  exactly those values. Applications can pass other configuration via
  `args`. Relative paths resolve in a private temporary working directory.
- `binding` names `module`, `interface`, `program`, `proof`, `checked`,
  `mainModule`, and the Lake executable `target`. The generated entry point
  must call `PddEvolution.CheckedUpdate.run` on that checked program. Set
  `projectTool` to the application verification executable. Freeze first runs
  `generate --check` against the frozen bytes, then the full `check`,
  including the project's source policy, in the staged workspace.
- `companions` maps required shared library or helper names to reviewed SHA-256
  digests. Supply each file with `--companion FILE` to embed it alongside the
  executable. Each name must be unique. `apply` extracts and checks this
  inventory and restricts the search path to the sealed directory and system
  tools. The platform ABI, system libraries and any external services remain
  part of the reviewed operating environment. Configure all non-system native
  dependencies at freeze time.

Freeze verifies and restores the source inventory and its local package
overrides into a fresh directory. It discards archived build caches, checks
Lake's resolved directories and target root, and builds the native target
offline. The archived core axiom checker and the Lake target resolver must
match the builder's installed pdd-core sources. The fixed gate checks the
source main, the typed candidate and its
obligations, and definitional equalities tying the reviewed identity and actual
entry point to that candidate. A trust-level-zero check and the fixed axiom
audit cover the generated gate. This process trusts the pinned build scripts,
native providers, compiler and release builder. The compiler version, commit,
target triple and Lean/Lake executable digests are retained in the manifest.

The update contains the files from the source and historical directories, the generated binding,
the exact native runner and any supplied companions. `check` verifies the
approved package bytes, all member digests, the provenance inventory, the
native platform and the target configuration without executing the update.
`apply` repeats those checks on its own private copy and launches precisely
the extracted image. It returns the runner's exit code. The baseline in the
target file declares the operator's expectation. The provider must check the
actual state, coordinate concurrent writers and checkpoint or reject retries
under the same transaction or equivalent guard as the state change. Neither
command records a per-operation history.

Use a fresh `--receipt DIRECTORY` on durable local storage when a deployment
needs evidence of an attempt. Its parent directory must exist. Before launch,
the tool exclusively reserves the attempt directory and durably publishes
`submitted.json` with a fresh attempt ID, timestamp, revision identities,
environment contract, archive, runner and target digests. Arguments, database
paths and environment values are omitted. After the child returns, the tool
atomically publishes `returned.json` with its exit code and the digest of
the submitted event. A nonzero or checkpoint exit is recorded as returned.
A submitted event with no return event has an unknown outcome. Inspect the
provider's durable state before resuming and choose a new receipt directory.
A reservation without a submitted event did not reach the launch step. Reusing
any existing receipt directory fails before execution. The receipt records
the local launcher's observations and relies on the integrity of its storage.
