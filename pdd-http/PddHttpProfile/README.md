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
- `PddHttp.include_openapi_spec`, which elaborates the selected OpenAPI
  document inside the importing module. Register the document as a Lake
  input and keep the executable's short `main` in `Entrypoint/`.

Use `PddHttp.spec_recommended` or a list of checks for a standard service.
Applications that need their own request projection, credential release,
or failure mapping can supply an imported `OpenApiApplicationConfig` with
`using` and select the parts to elaborate in each module. The application
then supplies its own contract and verification targets. Release preparation
captures the expanded declarations of both forms.

Application-specific logical state types and projection expressions are
configuration inputs. `ApplicationRequestRenderConfig` and
`ApplicationResponseRenderConfig` derive normalized boundary aggregates from
OpenAPI; excluded fields, type normalization, defaults, and status constructor
names are explicit checked configuration. The HTTP and JSON implementation
templates themselves remain in this package rather than in LLM-owned source.

In an operation's `x-pdd.leanStatement.statement`, `req` has the domain payload
type for that operation. Path and query parameters included in the payload
are available by their generated Lean field names, such as `todoId`. Use
`req.<field>` when a parameter name overlaps a contract binder. The local
`request` is the corresponding tagged domain request for shared functions
such as authorization. The generated dispatcher selects the operation once
and passes its payload to the contract.

With `OpenApiPropertyObligationsRenderConfig.wire?`, the public properties
live in the generated `OpenApiProperties.Http` namespace. In a property,
`httpReq.body` has the type selected by `requestBody.content`. Under
`responses.<status>`, `httpResp.body` has that response's schema type.
For example, a property for a TODO creation can compare
`httpReq.body.title` with a field of `httpResp.body`. A message with no
declared content has body type `Unit` in this view. At operation scope,
an operation with content-bearing responses exposes a sum with one
constructor per such status and an `empty` case.

Both typed HTTP records retain the request or response line, including its
headers. The generated theorem relates these values to the successful decode,
application step and response encoding. It proves that the request decoder
read the typed body and that serializing the response body produces the
bytes the adapter sends. A property of `GET /todos/{todoId}` can also refer
directly to the `todoId` parsed from the request URI.

An input that fails schema validation never reaches those typed properties.
Put each such condition under `x-pdd.leanStatement.rejections`. Its `when`
expression uses the buffered `raw : Std.Http.Request String`. The generator
adds the operation's route and requires a proof that the handler takes its
rejection branch and serializes an HTTP 400 reply before dispatch.

```yaml
rejections:
  - id: empty-title
    when: |
      ∃ object, PddHttpProfile.Json.objectOrEmpty raw.body = .ok (.obj object) ∧
        object.get? "title" = some (.str "")
```

The certificate also requires `responseEncodable`. For each completed
application step it proves the existence of a concrete encoded reply.
Use `WirePropertyConfig.executionInput` for facts established before that
step, such as a preserved state invariant or the output contract of a
cryptographic service. Its default is `True`. The TODO example proves that
stored identifiers remain positive and credentials can be carried by the
declared headers. Changes to an output schema can invalidate this proof.

OpenAPI bearer/cookie extraction is an optional `OpenApiSecurityRenderConfig`.
Applications without authentication do not need credential types or request
fields. A wire-verified adapter declares an extra invocation field with
`condition := .acceptsCredential` and `fromHttpCredential`, a function from
`Credential.Presentation` to that field's type. The generated constructor
keeps the decoded path, query, and body fields and initializes the additional
field from the request headers. Set `x-pdd.credential` to `issue` on the response header that
carries a new credential. For `Set-Cookie`, the adapter supplies the value
using `credentialCookieValueFromReleaseExpr`. Use `clear` on the response
that expires the cookie. For an ordinary header such as `X-API-Key`,
`credentialHeaderValueFromReleaseExpr` supplies the value and OpenAPI supplies
the header name. Each response can issue one ordinary credential header.
The server emits each credential header only for the declared operation and status.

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

Validation keywords that are not implemented are generation errors.
Nested object schemas must be component references: inline objects are rejected,
including those with `x-pdd.leanType`, because a type override alone cannot enforce
their nested fields. Component objects retain their generated schema codecs when
using a reviewed type override. `additionalProperties` is also
rejected until generated unknown-field handling is available; it is never
silently treated as enforced.

Theorem `properties` must be YAML sequences. A missing collection or an empty
sequence contributes no properties; an explicitly malformed collection is an
error. Generated fields retain required, optional, and defaulted presence
independently of their Lean type spelling. An optional query parameter with
`x-pdd.defaultExpr` uses that expression only when absent, while malformed or
duplicate values remain errors. A domain field with `useSchemaDefault := true`
gets its default from the OpenAPI schema. Generation exposes the value as a Lean
abbreviation used by the request projection and available to theorems. The
wire decoder still records whether the client supplied the optional field.

Path templates separate parameter holes from literal URI segments. `Std.Http`
parses literal segments and preserves empty segments and percent encoding;
parameters are decoded once and encoded once when constructing a target.
