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
interpreter opened under a different profile. The mutex and rollback clamp are
covered by `service_runtime_refines_semantics`; `system_utc_accuracy config`
is a separate, config-specific deployment assumption.

Applications that depend only on ordering can omit an accuracy assumption.
Applications that use expiry, `iat`, `auth_time`, or `max_age` select a maximum
absolute error and must explicitly allow `PddClock.Trusted.system_utc_accuracy`
at their final trust root.
