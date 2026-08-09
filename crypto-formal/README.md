# crypto-formal

`crypto-formal` defines implementation-independent vocabulary for future
computational-security proofs. It separates:

- functional credential provenance, including an earlier authorization event
  from the composed application history,
- explicit leak and key-compromise incidents,
- forgery events,
- security games and negligible advantage certificates.

Every game must define an admissibility predicate for adversaries. A concrete
cost semantics is responsible for showing that this predicate captures the
intended probabilistic polynomial-time restriction. Selecting a provider or
algorithm alone is not a computational-security proof.

It contains no trusted theorem about a concrete cryptographic library. A
backend package must provide such a theorem, and a PDD application must
explicitly allow any FFI or external proof assumption it imports.
