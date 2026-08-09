# PddHttpProfile

`PddHttpProfile` adapts Core-level effectful Lean functions to `Std.Http`.
It remains independent of any concrete application.

The package provides:

- duplicate-aware Authorization/cookie credential selection and secure
  `Set-Cookie` construction;
- JSON parsing/rendering and a `Std.Http.Server` wrapper;
- OpenAPI parsing through a commit-pinned Lean `L4YAML` dependency;
- strict OpenAPI schema traversal that rejects unsupported generation forms;
- deterministic request/response structures and JSON instances;
- deterministic aggregate application request/response/status types derived
  from the same OpenAPI document, with checked field normalization and explicit
  exclusion of runtime-failure responses;
- generated checks for integer ranges, string lengths, and array lengths;
- string-enum codecs that preserve the original OpenAPI values even when Lean
  constructor names must be sanitized;
- operation, response-status, and inline `x-pdd` theorem statement generation;
- route, body/query decoding, response encoding, and HTTP server generation;
- adaptation of a closed `EffectProgram` through package-owned handlers, so an
  application runtime need not expose an arbitrary `IO` callback;
- generation of the executable `main` that invokes a reviewed runtime
  configuration module;
- `OpenApiApplicationConfig`, which standardizes generated artifact locations
  while requiring the application to supply its projection, proof context,
  failure mapping, and certificate statement explicitly;
- `OpenApiAdapterConfig.contribution`, which exposes all HTTP-generated files,
  policy checks, verification targets, and runtime targets to `PddCore.Project`.

Application-specific logical state types and projection expressions are
configuration inputs. `ApplicationRequestRenderConfig` and
`ApplicationResponseRenderConfig` derive normalized boundary aggregates from
OpenAPI; excluded fields, type normalization, defaults, and status constructor
names are explicit checked configuration. The HTTP and JSON implementation
templates themselves remain in this package rather than in LLM-owned source.

OpenAPI bearer/cookie extraction is an optional `OpenApiSecurityRenderConfig`.
Applications without authentication do not need credential types or request
fields. When an operation declares supported OpenAPI security, generation
fails unless the application explicitly connects the extracted carrier to its
request type. Credential-cookie release is independently enabled by supplying
a release projection and the operations that set or clear it.

Runtime failures are typed effect results rather than unconditionally caught
as HTTP 500. A response that may handle such a failure declares the condition
under its normal OpenAPI response entry:

```yaml
responses:
  '503':
    description: persistence unavailable
    x-pdd:
      failure:
        when: App.RuntimeFailure.IsPersistenceConnection failure
```

The generator emits `RuntimeFailureResponsePolicy` for the application's
status-selection function. Selecting an undeclared status, or selecting a
status whose `when` condition does not hold, cannot be certified. An endpoint
with no `x-pdd.failure.when` response generates `False` for its failure branch,
so an inhabited runtime failure type makes the required proof impossible.
Every declared 5xx response must have a nonempty condition.

Validation keywords that are not implemented are generation errors unless an
explicit `x-pdd.leanType` owns that boundary. `additionalProperties` is also
rejected until generated unknown-field handling is available; it is never
silently treated as enforced.
