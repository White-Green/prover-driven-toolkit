# pdd-evolution

An update is an executable participant in a running system. A reviewed
`UpdateInterface` selects its capabilities, interpreter, archive identities
and proof obligations. A `CheckedUpdate` packages the exact candidate with
its proof. The project contribution generates an executable that runs this
value, and registers the binding and theorem in the project's axiom audit.
An optional `ProjectConfig.composition?` adds a reviewed predicate over
the same program after the new application's dispatch and storage handlers
are available. The contract-only build can run before candidate code exists.

`ProjectConfig.atomic` supplies a module and a definition of type
`policy.Program → AtomicFamily`. The generated binding requires the policy
proof, any composition proof and the family's certificate for the shipped
program. It audits `shipped_update_atomic` alongside the regular theorem.
Use `AtomicFamily.single` for a single model. With external providers use a
nonempty context of lawful interpretations. All of them must pass.

## Choosing the state and the cut

The application chooses the world. Include the state that can affect a later
observation, such as an old tab, an in-flight write, an unapplied provider
request or a durable receipt. A `Boundary` relates complete old executions
to possible concrete configurations and their representations in the new
world. Its coverage obligation quantifies over every possible configuration
at each cut. `HistoricalSafety` exposes the public events on both sides.
The paths are mathematical inputs to the proofs. A running application
does not have to record every event.

Use `System.continueFrom previous cut carry step` recursively, once per
deployment, even if the schema stays the same. The roots contain each
representable handoff from an eligible reachable predecessor.
`System.CoversCut` requires a handoff for every such predecessor.
`System.reachable_continueFrom` exposes the preceding and current walks.
Specification-only revisions contribute to the composed migration relation.

## Whole-update atomicity

In [Atomic.lean](PddEvolution/Atomic.lean), `AtomicSpec` fixes the reviewed
ordinary operations, public observations, state correspondence, migration,
completion, healthy service and fairness conditions. Include request and
response identity, administrative effects and durable outcomes in the
observations and the represented states. Each concrete walk has a single
explanation, including across crashes. Its abstract state can switch from
old to new only once. A success reports a completed switch, a definite
non-application reports no switch so far, and a lost reply permits both.
`AtomicSafety.ofSteps` provides a local simulation proof rule.

`AtomicUpdate` requires a healthy success report from every root, a healthy
completion from every reachable configuration, a fair continuation of each
prefix, and eventual stable completion under fairness. No custom start
precondition or early exit can weaken those checks. See
[AtomicTest.lean](PddEvolution/AtomicTest.lean) for a staged publication and
rejected duplicate, omitted and permanently failed updates.

## Running and proving an update

- A controller tick may submit a typed operation, yield or stop. A
  `Platform` interleaves these turns with application and environment turns.
  A handler may lose its reply after modifying the world. Its interruption
  semantics retains that world when the supervisor restarts the controller.
  `Controller.tickIO_refines` states the native adapter obligation for both
  returned values and exceptions.
- `Safety` checks every finite prefix. `Progress` considers both finite
  deadlocks and fair infinite runs. `StableProgress` requires a suffix on
  which the target or a permitted exit holds throughout. `Nonvacuous`
  requires an admitted start and a fair maximal continuation of every
  admitted finite prefix. State the scheduler, provider and user assumptions
  in the reviewed policy.
- Use a `Simulation` to transfer observational safety from a smaller model.
  A `TurnMap` additionally accounts for every turn and concrete deadlock
  when transferring progress. A `Hypercontract` can compare coupled runs
  with distinct secrets and a common public input.
- A `Fleet` schedules controllers sharing one world. `Journal` transfers
  pending keys and checkpoints between updater generations. Translation must
  accept the live checkpoint and all pending replies, and old worker epochs
  cannot acknowledge the new owner's work.

## Adapters and verification

`Adapters.Distribution` distinguishes publication, installation, selection
and running instances. `Adapters.Routing` dispatches and decodes actual
requests from a pinned client through a selected backend.
`Adapters.ReplicatedConfig` separates submission, acknowledgement and
per-replica application, including stale reads and lost replies. These are
executable models for adapter authors. An application's native integration
must supply the matching provider contract.

Run `lake build` and `lake test` here. The tests include an old write delivered
after cutover, a continuously scheduled controller that always yields, stable
retirement, a pinned browser tab and concurrent updater handoff. For a
packaged native update, see the update archive commands in
[pdd-core](../pdd-core/PddCore/README.md).
