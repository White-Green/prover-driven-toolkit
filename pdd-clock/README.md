# PddClock

`PddClock` provides a closed clock effect and a package-owned runtime.

- every clock read is represented in the shared PDD effect history;
- concurrent reads are serialized and host-clock rollback is clamped;
- the logical semantics therefore exposes nondecreasing observations;
- resolution and absolute UTC error are distinct profile fields;
- UTC accuracy is an explicit trusted deployment assumption and is not silently
  inferred from `Timestamp.now`.

`Runtime.ConfiguredInterpreter config` retains a type-level link to the exact
reviewed runtime profile, preventing dependency wiring from substituting an
interpreter opened under a different profile. `PddClock.Trusted.Laws` ties
the reading to the rollback clamp and the configured bound. `reference_laws`
supplies a model. `native_refines` derives monotone readings and the accuracy
bound for the installed interpreter under its explicit `Realizes` premise.

Applications that depend only on ordering can omit an accuracy assumption.
Applications that use expiry, `iat`, `auth_time`, or `max_age` select a maximum
absolute error and include it in the joint model for their deployment.
