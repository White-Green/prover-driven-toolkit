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
- declaration-scoped external-axiom policies whose Lean checks are generated
  deterministically and executed for every full verification target;
- deterministic executable-root generation and runtime target selection after
  the target's configured verification scope has passed;
- one adapter-independent executable-root configuration shared by HTTP, CLI,
  and future adapters;
- the generic command dispatcher used by a consumer-owned `PddProjectTool`
  executable (`init`, `generate`, `policy`, `check`, `targets`, and `run`).

Artifact classes are exclusive. Besides human-owned, deterministic generated,
and untrusted LLM-owned files, Core supports externally pinned baselines whose
immutability is enforced by the outer repository/release system.

Source checks classify every Lean file by one artifact-root role, enforce the
role dependency graph for project imports, and apply reviewed allow/deny
prefixes to external modules. Lean's parser and lexer provide module imports
and syntax tokens without treating comments or string contents as code. The
check intentionally does not elaborate arbitrary imported macros before the
policy gate.

The forbidden-identifier list is an error-catching lint, not a capability or
security boundary: inferred types and aliases can avoid spelling an identifier.
Security claims must instead follow from import facets, inaccessible
constructors, fixed obligation types, and the final handler-composition proof.

A consumer provides `PddProject/Main.lean`, imports `PddCore.Command`, and
dispatches a concrete `PddCore.Project`. Adapter packages only construct
contributions; Core owns their composition and the shared development gate.
Runtime targets may register a `RuntimeEntrypoint`; generation and every check
overwrite that exact executable root before it can be built or launched.

## External assumptions

A full `VerificationTarget` must provide an `AssumptionCheck`. Each
`AssumptionRule` names the public declarations to inspect and the exact
`TrustedAxiom` names they may depend on, together with a nonempty human review
reason. An empty allowlist means the declarations must be axiom-free.

Core renders this configuration as a generated Lean source file containing
`#pdd_check_trust` commands. The consumer project's `PddProjectTool generate`
and every `PddProjectTool check` overwrite the
file; the full gate imports the verified root, computes transitive dependencies
with `Lean.collectAxioms`, and rejects every dependency not listed for that
rule. Registering an axiom for one rule does not grant it to other rules.
