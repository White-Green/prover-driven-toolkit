import PddHttpProfile.OpenApiModel
import PddHttpProfile.Credential
import PddHttpProfile.Form
import PddHttpProfile.JsonServer
import PddHttpProfile.Project
import PddHttpProfile.Redirect

namespace PddHttpProfile.OpenApiTest

open PddHttpProfile.OpenApi

def fail (message : String) : IO α :=
  throw <| IO.userError message

def expectContains (source expected label : String) : IO Unit :=
  unless source.contains expected do
    fail s!"{label}: generated source does not contain `{expected}`"

def expectNotContains (source unexpected label : String) : IO Unit :=
  if source.contains unexpected then
    fail s!"{label}: generated source unexpectedly contains `{unexpected}`"
  else
    pure ()

def testApplicationConfig : IO Unit := do
  let layout := PddCore.ApplicationModuleLayout.forRoot "Example"
  let properties : OpenApiPropertyObligationsRenderConfig :=
    { imports := []
      namespaceName := "Example.Generated.Properties"
      bodyRenderConfig :=
        { httpRequestType := "Transport.Request"
          responseType := "Domain.Result" }
      operationBindingConfig :=
        { generatedNamespace := "Example.Generated.Properties"
          httpRequestExpr := "request"
          responseExpr := "result" }
      responseStatusToNatExpr := "statusCode" }
  let server : OpenApiHttpServerRenderConfig :=
    { imports := []
      namespaceName := "Example.Generated.Server"
      openApiPropertiesNamespace := "Example.Generated.Properties"
      runtimePropertiesRefinementType := "Example.RuntimeRefinesProperties"
      httpRequestBodyType := "Application.Input"
      httpRequestType := "Transport.Request"
      httpResponseType := "Transport.Response"
      applicationRequestType := "Application.Input"
      domainResponseType := "Domain.Result"
      releaseType := "Application.Release"
      applicationRequestFromHttpRequestExpr :=
        "fun _ request => pure (requestInput request)"
      applicationRequestToHttpRequestBodyExpr := "id"
      unroutedHttpRequestBodyExpr := "emptyRequestInput"
      encodeResponseExpr := "encode"
      routeNotFoundResponseExpr := "notFound"
      headersFromReleaseExpr := "releaseHeaders"
      runtimeFailureType := "Application.Failure"
      failureResponseFromStatusExpr := "failureResponse"
      applicationFailureFromMessageExpr := "applicationFailure"
      unexpectedFailureFromMessageExpr := "unexpectedFailure"
      runtimeFailureMessageExpr := "failureMessage"
      endpointIdType := "Application.OperationId"
      effectType := "Application.Effect" }
  let binding : PddCore.CertificateBindingRenderConfig :=
    { path := layout.filePath "TransportBinding"
      moduleName := layout.moduleName "TransportBinding"
      imports := ["Example.Proofs.Transport"]
      namespaceName := "Example.Trusted"
      theoremName := "transport_refines_application"
      statement := "Example.Contract"
      certificateValue := "Example.Proofs.transport" }
  let config : OpenApiApplicationConfig :=
    { layout
      sourcePath := "api/openapi.yaml"
      propertyObligations := properties
      server
      certificateBindings := [binding]
      contractImports := ["Example.Generated.Contract"] }
  let adapter := config.adapterConfig
  unless adapter.server.security?.isNone do
    fail "application HTTP config introduced an authentication requirement"
  unless adapter.contractImports = ["Example.Generated.Contract"] do
    fail "application HTTP config did not preserve explicit contract imports"
  unless adapter.verifiedBindings.map
      PddCore.CertificateBindingRenderConfig.verifiedDeclaration =
        [binding.verifiedDeclaration] do
    fail "application HTTP config did not register its certificate binding"
  expectContains binding.file.snd "Example.Proofs.transport"
    "application HTTP binding"

def headers (values : List (String × String)) : Std.Http.Headers :=
  Std.Http.Headers.ofList <| values.map fun (name, value) =>
    (Std.Http.Header.Name.ofString! name,
      Std.Http.Header.Value.ofString! value)

def expectCredentialPresentation
    (label : String)
    (actual expected : PddHttpProfile.Credential.Presentation) :
    IO Unit := do
  unless decide (actual = expected) do
    fail s!"{label}: expected {repr expected}, got {repr actual}"

def expectValueRejected (label : String) (actual : Except String α) : IO Unit :=
  match actual with
  | .error _ => pure ()
  | .ok _ => fail s!"{label}: unexpectedly accepted invalid input"

def testCredentialSourceParsing : IO Unit := do
  expectCredentialPresentation
    "bearer whitespace"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken", .cookie "sessionAuth" "session"]
      (headers [("Authorization", "  BeArEr   carrier  ")]))
    (.present "accessToken" (.bearer "carrier"))
  expectCredentialPresentation
    "bearer token padding"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken"]
      (headers [("Authorization", "Bearer token+/==")]))
    (.present "accessToken" (.bearer "token+/=="))
  expectCredentialPresentation
    "bearer tab separator"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken"]
      (headers [("Authorization", "Bearer\tcarrier")]))
    .malformed
  expectCredentialPresentation
    "bearer invalid token character"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken"]
      (headers [("Authorization", "Bearer token,other")]))
    .malformed
  expectCredentialPresentation
    "bearer non-trailing padding"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken"]
      (headers [("Authorization", "Bearer token=other")]))
    .malformed
  expectCredentialPresentation
    "multiple credential sources are malformed"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken", .cookie "sessionAuth" "session"]
      (headers [
        ("Authorization", "Bearer header-carrier"),
        ("Cookie", "session=cookie-carrier")
      ]))
    .malformed
  expectCredentialPresentation
    "malformed bearer does not fall back"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken", .cookie "sessionAuth" "session"]
      (headers [
        ("Authorization", "Basic value"),
        ("Cookie", "session=cookie-carrier")
      ]))
    .malformed
  expectCredentialPresentation
    "bearer-only does not read cookies"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken"]
      (headers [("Cookie", "session=cookie-carrier")]))
    .absent
  expectCredentialPresentation
    "cookie-only does not read bearer"
    (PddHttpProfile.Credential.fromSchemes
      [.cookie "sessionAuth" "session"]
      (headers [
        ("Authorization", "Bearer header-carrier"),
        ("Cookie", "session=cookie-carrier")
      ]))
    (.present "sessionAuth" (.cookie "session" "cookie-carrier"))
  expectCredentialPresentation
    "Basic credentials preserve their OpenAPI scheme"
    (PddHttpProfile.Credential.fromSchemes
      [.basic "clientAuth"]
      (headers [("Authorization", "Basic Y2xpZW50OnNlY3JldA==")]))
    (.present "clientAuth" (.basic "client" "secret"))
  expectCredentialPresentation
    "unsupported Basic credentials are malformed"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken"]
      (headers [("Authorization", "Basic Y2xpZW50OnNlY3JldA==")]))
    .malformed
  expectCredentialPresentation
    "multiple credential sources are malformed"
    (PddHttpProfile.Credential.fromSchemes
      [.basic "clientAuth", .cookie "sessionAuth" "session"]
      (headers [
        ("Authorization", "Basic Y2xpZW50OnNlY3JldA=="),
        ("Cookie", "session=carrier")]))
    .malformed
  expectCredentialPresentation
    "non-canonical Basic credentials are malformed"
    (PddHttpProfile.Credential.fromSchemes
      [.basic "clientAuth"]
      (headers [("Authorization", "Basic AB==")]))
    .malformed

def testFormAndRedirectBoundaries : IO Unit := do
  let fields : List PddHttpProfile.Form.Field := [
    { name := "name", kind := .string },
    { name := "count", kind := .integer },
    { name := "active", kind := .boolean }
  ]
  match PddHttpProfile.Form.objectJson
      "name=hello+world&count=2&active=true" fields with
  | .error message => fail s!"valid form was rejected: {message}"
  | .ok json =>
      unless PddHttpProfile.Json.render json ==
          "{\"active\":true,\"count\":2,\"name\":\"hello world\"}" do
        fail s!"form decoded to an unexpected JSON value: {PddHttpProfile.Json.render json}"
  expectValueRejected "duplicate form field" <|
    PddHttpProfile.Form.objectJson "name=first&name=second" fields
  expectValueRejected "unknown form field" <|
    PddHttpProfile.Form.objectJson "unknown=value" fields
  expectValueRejected "invalid scalar form field" <|
    PddHttpProfile.Form.objectJson "active=truthy" fields
  match PddHttpProfile.Redirect.queryLocation
      "https://client.example/callback?existing=1"
      [("state", "a b"), ("code", "x+y")] with
  | .error message => fail s!"valid query redirect was rejected: {message}"
  | .ok location =>
      unless location ==
          "https://client.example/callback?existing=1&state=a+b&code=x%2By" do
        fail s!"query redirect was encoded unexpectedly: {location}"
  expectValueRejected "redirect parameter collision" <|
    PddHttpProfile.Redirect.queryLocation
      "https://client.example/callback?state=existing" [("state", "new")]
  match PddHttpProfile.Redirect.formPostDocument
      "https://client.example/callback"
      [("code", "<signed&value>")] with
  | .error message => fail s!"valid form_post redirect was rejected: {message}"
  | .ok html =>
      unless html.contains "value=\"&lt;signed&amp;value&gt;\"" do
        fail "form_post response did not HTML-escape its value"

def expectPort
    (label : String)
    (actual : Except String UInt16)
    (expected : UInt16) :
    IO Unit := do
  match actual with
  | .ok port =>
      unless port == expected do
        fail s!"{label}: expected {expected.toNat}, got {port.toNat}"
  | .error message =>
      fail s!"{label}: unexpectedly rejected the port: {message}"

def expectPortRejected
    (label : String)
    (actual : Except String UInt16) :
    IO Unit := do
  match actual with
  | .error _ => pure ()
  | .ok port =>
      fail s!"{label}: unexpectedly accepted port {port.toNat}"

def testPortParsing : IO Unit := do
  expectPort "default HTTP port"
    (PddHttpProfile.Server.parsePort []) 8080
  expectPort "ephemeral HTTP port"
    (PddHttpProfile.Server.parsePort ["0"]) 0
  expectPortRejected "non-numeric HTTP port"
    (PddHttpProfile.Server.parsePort ["invalid"])
  expectPortRejected "out-of-range HTTP port"
    (PddHttpProfile.Server.parsePort ["65536"])
  expectPortRejected "extra HTTP server arguments"
    (PddHttpProfile.Server.parsePort ["8080", "extra"])
  expectCredentialPresentation
    "duplicate bearer headers"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken", .cookie "sessionAuth" "session"]
      (headers [
        ("Authorization", "Bearer first"),
        ("Authorization", "Bearer second")
      ]))
    .malformed
  expectCredentialPresentation
    "duplicate authentication cookies"
    (PddHttpProfile.Credential.fromSchemes
      [.bearer "accessToken", .cookie "sessionAuth" "session"]
      (headers [("Cookie", "session=first; session=second")]))
    .malformed

def expectModelRejected
    (yaml expected label : String) :
    IO Unit := do
  let document ← readOpenApiYamlDocument yaml
  match Model.parse "test-openapi.yaml" document with
  | .ok _ => fail s!"{label}: unsupported OpenAPI input was accepted"
  | .error message =>
      unless message.contains expected do
        fail s!"{label}: rejection did not mention `{expected}`"

def failurePolicyConfig : OpenApiPropertyObligationsRenderConfig :=
  { imports := []
    namespaceName := "Generated"
    bodyRenderConfig :=
      { httpRequestType := "Request"
        responseType := "Response" }
    operationBindingConfig :=
      { generatedNamespace := "Generated"
        httpRequestExpr := "request"
        responseExpr := "response" }
    responseStatusToNatExpr := "response.status"
    runtimeFailureType := some "AppFailure" }

def generatePropertySupport (yaml : String) : IO String := do
  let raw ← readOpenApiYamlDocument yaml
  let document ←
    match Model.parse "test-openapi.yaml" raw with
    | .ok document => pure document
    | .error message =>
        fail s!"typed OpenAPI parsing failed: {message}"
  match
      Model.openApiPropertyObligationsLean
        "test-openapi.yaml" failurePolicyConfig document with
  | .ok generated => pure generated
  | .error message =>
      fail s!"typed OpenAPI generation failed: {message}"

def httpSecurityConfig : OpenApiSecurityRenderConfig :=
  { requestBodyWithPresentationExpr := "attachCredentialPresentation"
    credentialCookieValueFromReleaseExpr := some "cookieValue" }

def httpServerConfig : OpenApiHttpServerRenderConfig :=
  { imports := ["Generated.OpenApiProperties"]
    namespaceName := "Generated.HttpServer"
    openApiPropertiesNamespace := "Generated.OpenApiProperties"
    runtimePropertiesRefinementType := "RuntimeRefinesProperties"
    httpRequestBodyType := "RequestBody"
    httpRequestType := "HttpRequest"
    httpResponseType := "HttpResponse"
    applicationRequestType := "ApplicationRequest"
    domainResponseType := "DomainResponse"
    releaseType := "Release"
    applicationRequestFromHttpRequestExpr :=
      "fun _ request => request.body.toExcept `missing routed request`"
    applicationRequestToHttpRequestBodyExpr := "some"
    unroutedHttpRequestBodyExpr := "none"
    encodeResponseExpr := "encodeResponse"
    routeNotFoundResponseExpr := "routeNotFound"
    headersFromReleaseExpr := "releaseHeaders"
    runtimeFailureType := "RuntimeFailure"
    failureResponseFromStatusExpr := "failureResponse"
    applicationFailureFromMessageExpr := "applicationFailure"
    unexpectedFailureFromMessageExpr := "unexpectedFailure"
    runtimeFailureMessageExpr := "failureMessage"
    effectType := "Effect"
    requireTransportBadRequestResponse := false
    security? := some httpSecurityConfig }

def generateHttpServerWith
    (config : OpenApiHttpServerRenderConfig)
    (yaml : String) : IO String := do
  let raw ← readOpenApiYamlDocument yaml
  let document ←
    match Model.parse "test-openapi.yaml" raw with
    | .ok document => pure document
    | .error message =>
        fail s!"typed OpenAPI parsing failed: {message}"
  match Model.openApiHttpServerLean
      "test-openapi.yaml" config document with
  | .ok generated => pure generated
  | .error message =>
      fail s!"typed HTTP server generation failed: {message}"

def generateHttpServer (yaml : String) : IO String :=
  generateHttpServerWith httpServerConfig yaml

def expectHttpServerGenerationRejected
    (yaml : String)
    (config : OpenApiHttpServerRenderConfig)
    (expected label : String) :
    IO Unit := do
  let raw ← readOpenApiYamlDocument yaml
  let document ←
    match Model.parse "test-openapi.yaml" raw with
    | .ok document => pure document
    | .error message =>
        fail s!"{label}: typed OpenAPI parsing failed: {message}"
  match Model.openApiHttpServerLean
      "test-openapi.yaml" config document with
  | .ok _ => fail s!"{label}: invalid server configuration was accepted"
  | .error message =>
      unless message.contains expected do
        fail s!"{label}: rejection did not mention `{expected}`"

def testEnumWireValues : IO Unit := do
  let generated ← generatePropertySupport "
openapi: 3.1.0
paths: {}
components:
  schemas:
    WireMode:
      type: string
      enum: [in-progress, done]
"
  expectContains generated "| in_progress" "enum constructor sanitization"

def testOverriddenSchemaUsesNamedCodec : IO Unit := do
  let generated ← generatePropertySupport "
openapi: 3.1.0
paths: {}
components:
  schemas:
    DomainMode:
      x-pdd:
        leanType: Domain.Mode
      type: string
      enum: [ready, done]
"
  expectContains generated "def toJsonDomainModeBody"
    "overridden schema encoder"
  expectContains generated "def fromJsonDomainModeBody"
    "overridden schema decoder"
  expectNotContains generated "instance : Lean.ToJson DomainModeBody"
    "overridden schema global encoder instance"
  expectNotContains generated "instance : Lean.FromJson DomainModeBody"
    "overridden schema global decoder instance"
  expectContains generated "Lean.Json.str \"ready\"" "enum encoding"
  expectContains generated "\"ready\" => pure .ready" "enum decoding"

def testApplicationBoundaryGeneration : IO Unit := do
  let raw ← readOpenApiYamlDocument "
openapi: 3.1.0
paths:
  /items:
    post:
      operationId: postItem
      requestBody:
        required: true
        content:
          application/json:
            schema:
              $ref: '#/components/schemas/WriteRequest'
      responses:
        '201':
          description: created
          content:
            application/json:
              schema:
                $ref: '#/components/schemas/ListResponse'
        '400':
          description: invalid
        '500':
          description: failed
          x-pdd:
            failure:
              when: Failure.IsInternal failure
components:
  schemas:
    WriteRequest:
      type: object
      required: [title, secret]
      properties:
        title:
          type: string
        secret:
          type: string
    ListResponse:
      type: object
      required: [items]
      properties:
        items:
          type: array
          items:
            type: string
"
  let document ←
    match Model.parse "test-openapi.yaml" raw with
    | .ok document => pure document
    | .error message => fail s!"application boundary parsing failed: {message}"
  let requestConfig : Model.ApplicationRequestRenderConfig :=
    { imports := []
      namespaceName := "Domain"
      requestTypeName := "Request"
      fieldOverrides := [{ name := "secret", included := false }]
      extraFields := [
        { name := "authorized", typeExpr := "Bool", defaultExpr := some "false" }
      ] }
  let request ←
    match Model.applicationRequestLean "test-openapi.yaml" requestConfig document with
    | .ok source => pure source
    | .error message => fail s!"application request generation failed: {message}"
  expectContains request "title : String" "application request field"
  expectNotContains request "secret :" "application request exclusion"
  expectContains request "authorized : Bool := false" "application request extra field"
  let responseConfig : Model.ApplicationResponseRenderConfig :=
    { imports := ["Std.Http"]
      namespaceName := "Domain"
      statusCases := [
        { statusCode := 201, constructorName := "created", httpStatusExpr := ".created" },
        { statusCode := 400, constructorName := "badRequest", httpStatusExpr := ".badRequest" }
      ] }
  let response ←
    match Model.applicationResponseLean "test-openapi.yaml" responseConfig document with
    | .ok source => pure source
    | .error message => fail s!"application response generation failed: {message}"
  expectContains response "| postItemCreated" "application response status"
  expectContains response "items : List (String)" "application response field"
  expectNotContains response "internalServerError" "application failure status exclusion"
  let automatic := { responseConfig with statusCases := [] }
  match Model.applicationResponseLean "test-openapi.yaml" automatic document with
  | .error message =>
      fail s!"application response automatic status mapping failed: {message}"
  | .ok source =>
      expectContains source "| created" "automatic 201 status mapping"
      expectContains source "| badRequest" "automatic 400 status mapping"
  let extraneous :=
    { responseConfig with
      statusCases := responseConfig.statusCases ++
        [{ statusCode := 418
           constructorName := "imATeapot"
           httpStatusExpr := ".imATeapot" }] }
  match Model.applicationResponseLean "test-openapi.yaml" extraneous document with
  | .ok _ => fail "application response accepted an extraneous status mapping"
  | .error message =>
      unless message.contains "maps status `418`" do
        fail "application response status rejection was not specific"

def testOperationLocalRequestFieldTypes : IO Unit := do
  let raw ← readOpenApiYamlDocument "
openapi: 3.1.0
paths:
  /by-name:
    get:
      operationId: getByName
      parameters:
        - $ref: '#/components/parameters/NameKey'
      responses:
        '204':
          description: ok
  /by-number:
    get:
      operationId: getByNumber
      parameters:
        - $ref: '#/components/parameters/NumberKey'
      responses:
        '204':
          description: ok
components:
  parameters:
    NameKey:
      in: query
      name: key
      required: true
      schema:
        type: string
    NumberKey:
      in: query
      name: key
      required: true
      schema:
        type: integer
"
  let document ←
    match Model.parse "operation-local-fields.yaml" raw with
    | .ok document => pure document
    | .error message => fail s!"operation-local field parsing failed: {message}"
  let config : Model.ApplicationRequestRenderConfig :=
    { imports := []
      namespaceName := "Domain"
      requestTypeName := "Request" }
  let generated ←
    match Model.applicationRequestLean
        "operation-local-fields.yaml" config document with
    | .ok source => pure source
    | .error message =>
        fail s!"operation-local request generation failed: {message}"
  expectContains generated "structure GetByNameRequestPayload"
    "string operation payload"
  expectContains generated "key : String" "string operation field"
  expectContains generated "structure GetByNumberRequestPayload"
    "integer operation payload"
  expectContains generated "key : Int" "integer operation field"
  expectNotContains generated "def Request.key"
    "unsafe cross-operation projection"

def testLeanStringEscaping : IO Unit := do
  let source := "line\n\"quoted\"\\tail"
  let expected := "\"line\\n\\\"quoted\\\"\\\\tail\""
  unless leanStringLiteral source == expected do
    fail "Lean string literal escaping is not parser-safe"

def testInvalidHttpPathRejected : IO Unit := do
  let document ← readOpenApiYamlDocument "
openapi: 3.1.0
paths:
  /items?admin=true:
    get:
      operationId: getItems
      responses:
        '200':
          description: ok
"
  match Model.parse "test-openapi.yaml" document with
  | .error _ => pure ()
  | .ok _ => fail "OpenAPI path with a query string was accepted"

def testInvalidLeanImportRejected : IO Unit := do
  let document ← readOpenApiYamlDocument "
openapi: 3.1.0
x-pdd:
  defaultLeanImports:
    - \"Safe.Module\\naxiom injected : False\"
paths: {}
"
  match Model.parse "test-openapi.yaml" document with
  | .error _ => pure ()
  | .ok _ => fail "OpenAPI Lean import containing a command was accepted"

def testSchemaDependencyOrder : IO Unit := do
  let generated ← generatePropertySupport "
openapi: 3.1.0
paths: {}
components:
  schemas:
    Envelope:
      type: object
      required: [mode]
      properties:
        mode:
          $ref: '#/components/schemas/Mode'
    Mode:
      type: string
      enum: [ready, done]
"
  match generated.splitOn "structure EnvelopeBody" with
  | beforeEnvelope :: _ =>
      expectContains beforeEnvelope "instance : Lean.FromJson ModeBody"
        "schema dependency order"
  | [] =>
      fail "schema dependency order: generated object was missing"

def testConstraintGeneration : IO Unit := do
  let generated ← generatePropertySupport "
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: object
      required: [name, count, mode]
      properties:
        name:
          type: string
          minLength: 1
          maxLength: 3
        count:
          type: integer
          minimum: 1
          maximum: 5
        mode:
          type: string
          enum: [ready, done]
"
  expectContains generated "name.toList.length < 1" "minLength generation"
  expectContains generated "name.toList.length > 3" "maxLength generation"
  expectContains generated "count < 1" "minimum generation"
  expectContains generated "count > 5" "maximum generation"
  expectContains generated "([\"ready\", \"done\"].contains mode)"
    "inline enum validation"

def testResponseConstraintValidation : IO Unit := do
  let generated ← generateHttpServer "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      responses:
        '200':
          description: ok
          content:
            application/json:
              schema:
                $ref: '#/components/schemas/Payload'
components:
  schemas:
    Payload:
      type: object
      required: [name]
      properties:
        name:
          type: string
          minLength: 1
"
  expectContains generated
    ": Except String PddHttpProfile.Json.ResponseBody := do"
    "fallible response encoding"
  expectContains generated
    "← Lean.fromJson? json"
    "response schema validation"
  expectContains generated
    "some <$> getItemsResponse200Json response"
    "response validation propagation"
  expectContains generated
    "| some .getItems, 200 => true"
    "declared response status allowlist"
  expectContains generated
    "runtime response status is not declared by OpenAPI"
    "undeclared response status rejection"
  expectContains generated
    "abbrev TransportCertificate (runtime : Runtime)"
    "raw HTTP transport certificate"
  expectContains generated
    "PddHttpProfile.Server.RawServerCertificate"
    "package-owned raw server boundary"
  expectContains generated
    "structure RawHttpAcceptance"
    "raw HTTP and OpenAPI property composition"
  expectContains generated
    "programAccepted : programContract program"
    "runtime program acceptance in raw HTTP composition"
  expectContains generated
    "runtimeRefinesProperties : RuntimeRefinesProperties"
    "runtime-to-property refinement in raw HTTP composition"

def testTransportBadRequestMustBeDeclared : IO Unit := do
  expectHttpServerGenerationRejected
    "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      responses:
        '200':
          description: ok
"
    { httpServerConfig with requireTransportBadRequestResponse := true }
    "must declare response 400"
    "transport bad-request response"

def testOperationSecuritySourceGeneration : IO Unit := do
  let generated ← generateHttpServer "
openapi: 3.1.0
paths:
  /bearer:
    get:
      operationId: getBearer
      security:
        - bearerAuth: []
      responses:
        '204':
          description: ok
  /cookie:
    get:
      operationId: getCookie
      security:
        - cookieAuth: []
      responses:
        '204':
          description: ok
  /either:
    get:
      operationId: getEither
      security:
        - bearerAuth: []
        - cookieAuth: []
      responses:
        '204':
          description: ok
  /public:
    get:
      operationId: getPublic
      security: []
      responses:
        '204':
          description: ok
components:
  securitySchemes:
    bearerAuth:
      type: http
      scheme: bearer
    cookieAuth:
      type: apiKey
      in: cookie
      name: session
"
  expectContains generated
    "| some .getBearer, headers => PddHttpProfile.Credential.fromSchemes [.bearer \"bearerAuth\"] headers"
    "bearer-only credential source"
  expectContains generated
    "| some .getCookie, headers => PddHttpProfile.Credential.fromSchemes [.cookie \"cookieAuth\" \"session\"] headers"
    "cookie-only credential source"
  expectContains generated
    "| some .getEither, headers => PddHttpProfile.Credential.fromSchemes [.bearer \"bearerAuth\", .cookie \"cookieAuth\" \"session\"] headers"
    "alternative credential sources"
  expectContains generated
    "| some .getPublic, _ => .absent"
    "public operation credential source"
  expectContains generated
    "(attachCredentialPresentation)"
    "application-defined credential attachment"

def testBasicSecurityPresentationGeneration : IO Unit := do
  let yaml := "
openapi: 3.1.0
paths:
  /token:
    post:
      operationId: postToken
      security:
        - clientAuth: []
      responses:
        '204':
          description: ok
components:
  securitySchemes:
    clientAuth:
      type: http
      scheme: basic
"
  let generated ← generateHttpServerWith httpServerConfig yaml
  expectContains generated
    "PddHttpProfile.Credential.fromSchemes [.basic \"clientAuth\"] headers"
    "source-preserving Basic credential extraction"
  expectContains generated "(attachCredentialPresentation)"
    "source-preserving credential attachment"
  expectContains generated "credentialPresentationFromHeaders"
    "source-preserving credential extraction"

def testFormTextAndHeaderGeneration : IO Unit := do
  let generated ← generateHttpServer "
openapi: 3.1.0
paths:
  /token:
    post:
      operationId: postToken
      requestBody:
        required: true
        content:
          application/x-www-form-urlencoded:
            schema:
              $ref: '#/components/schemas/TokenRequest'
      responses:
        '200':
          description: token response
          headers:
            Cache-Control:
              x-pdd:
                required: true
              schema:
                type: string
          content:
            application/jwt:
              schema:
                $ref: '#/components/schemas/JwtResponse'
components:
  schemas:
    TokenRequest:
      type: object
      required: [grant_type]
      properties:
        grant_type:
          type: string
          enum: [authorization_code, refresh_token]
        code:
          type: string
    JwtResponse:
      type: string
"
  expectContains generated
    "PddHttpProfile.Form.requireRequestBody request.line.headers bodyText"
    "form request Content-Type boundary"
  expectContains generated "PddHttpProfile.Form.objectJson source"
    "form request decoder"
  expectContains generated
    "pure (.text \"application/jwt\" body)"
    "JWT response media type"
  expectContains generated
    "(\"Cache-Control\", true)"
    "required response header rule"
  expectContains generated "if rule.snd then count == 1 else count <= 1"
    "response header cardinality validation"

def testServerWithoutSecurity : IO Unit := do
  let generated ← generateHttpServerWith
    { httpServerConfig with
      security? := none }
    "
openapi: 3.1.0
paths:
  /health:
    get:
      operationId: getHealth
      responses:
        '204':
          description: ok
"
  expectNotContains generated "credentialPresentationFromHeaders"
    "security-free server"
  expectContains generated "enrichApplicationRequest"
    "security-free request enrichment"

def testMissingSecurityAdapterRejected : IO Unit := do
  (expectHttpServerGenerationRejected "
openapi: 3.1.0
paths:
  /private:
    get:
      operationId: getPrivate
      security:
        - bearerAuth: []
      responses:
        '204':
          description: ok
components:
  securitySchemes:
    bearerAuth:
      type: http
      scheme: bearer
" { httpServerConfig with security? := none }
    "server.security"
    "missing security adapter")

def testUnsupportedSecurityCompositionRejected : IO Unit := do
  (expectModelRejected "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      security:
        - bearerAuth: []
          cookieAuth: []
      responses:
        '204':
          description: ok
components:
  securitySchemes:
    bearerAuth:
      type: http
      scheme: bearer
    cookieAuth:
      type: apiKey
      in: cookie
      name: session
" "AND security requirement" "AND security requirement")

def testGeneratedParameterCollisionRejected : IO Unit := do
  (expectModelRejected "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      parameters:
        - $ref: '#/components/parameters/Dashed'
        - $ref: '#/components/parameters/Underscored'
      responses:
        '204':
          description: ok
components:
  parameters:
    Dashed:
      name: item-id
      in: query
      schema:
        type: string
    Underscored:
      name: item_id
      in: query
      schema:
        type: string
" "collide as generated field" "query field collision")

def testInvalidServerConfigurationRejected : IO Unit := do
  (expectHttpServerGenerationRejected "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      responses:
        '204':
          description: ok
" { httpServerConfig with
      security? := some {
        httpSecurityConfig with
        credentialCookieSetOperationIds := ["missingOperation"] } }
    "unknown configured operationId"
    "unknown configured cookie operation")

def testUnsupportedValidationIsRejected : IO Unit := do
  (expectModelRejected "
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: object
      additionalProperties: false
      properties: {}
" "additionalProperties" "unsupported additionalProperties")
  (expectModelRejected "
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: object
      properties:
        name:
          type: string
          pattern: '^[a-z]+$'
" "pattern" "unsupported pattern")
  (expectModelRejected "
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: object
      properties:
        nested:
          type: object
          properties:
            value:
              type: string
" "inline object" "inline object without generated type")
  (expectModelRejected "
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: object
      properties:
        constrainedItems:
          type: array
          items:
            type: string
            enum: [a, b]
" "constraints on array items" "array item constraints")

def testServerErrorRequiresFailureCondition : IO Unit := do
  (expectModelRejected "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      responses:
        '500':
          description: internal failure
" "must define x-pdd.failure.when" "5xx failure condition")

def testFailurePolicyGeneration : IO Unit := do
  let generated ← generatePropertySupport "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      responses:
        '503':
          description: storage unavailable
          x-pdd:
            failure:
              when: AppFailure.IsStorageConnection failure
"
  expectContains generated
    "status.toCode.toNat = 503"
    "failure status generation"
  expectContains generated
    "AppFailure.IsStorageConnection failure"
    "failure condition generation"
  expectContains generated
    "RuntimeFailureResponsePolicy"
    "failure policy generation"

def testMissingFailureResponseGeneratesImpossiblePolicy : IO Unit := do
  let generated ← generatePropertySupport "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      responses:
        '200':
          description: success
"
  expectContains generated
    "| .getItems =>\n      False"
    "missing failure response policy"

def testAdditionalStatusIsAccepted : IO Unit := do
  let document ← readOpenApiYamlDocument "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      responses:
        '418':
          description: teapot
"
  match Model.parse "test-openapi.yaml" document with
  | .error message => fail s!"additional response status was rejected: {message}"
  | .ok model =>
      match model.operations.head? with
      | some operation =>
          match operation.responses.head? with
          | some response =>
              unless response.statusCode == 418 do
                fail "additional response status was not retained by the typed model"
          | none => fail "additional response status was not retained by the typed model"
      | none => fail "additional response status was not retained by the typed model"

def testOptionalQueryIsAccepted : IO Unit := do
  let document ← readOpenApiYamlDocument "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      parameters:
        - $ref: '#/components/parameters/Filter'
      responses:
        '200':
          description: ok
components:
  parameters:
    Filter:
      name: filter
      in: query
      required: false
      schema:
        type: string
"
  match Model.parse "test-openapi.yaml" document with
  | .error message => fail s!"optional query parameter was rejected: {message}"
  | .ok model =>
      match model.operations.head? with
      | some operation =>
          match operation.parameters.head? with
          | some parameter =>
              unless parameter.required == false do
                fail "optional query parameter was not retained as optional"
          | none => fail "optional query parameter was not retained as optional"
      | none => fail "optional query parameter was not retained as optional"

def testOptionalJsonWireSemantics : IO Unit := do
  let generated ← generatePropertySupport "
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: object
      properties:
        nickname:
          type: string
        count:
          type: integer
          default: 7
"
  expectContains generated
    "(match value.nickname with"
    "optional property omission"
  expectContains generated
    "| none => []"
    "optional property omission"
  expectContains generated
    "field `nickname` must not be null"
    "explicit null rejection"
  expectNotContains generated
    "pure (7)"
    "OpenAPI default is not runtime substitution"

def expectAccepted (label : String) (actual : Except String Unit) : IO Unit :=
  match actual with
  | .ok () => pure ()
  | .error message => fail s!"{label}: unexpectedly rejected: {message}"

def expectRejected (label : String) (actual : Except String Unit) : IO Unit :=
  match actual with
  | .error _ => pure ()
  | .ok () => fail s!"{label}: unexpectedly accepted"

def testDuplicateQueryIsRejected : IO Unit := do
  let key := Std.Http.URI.EncodedQueryParam.encode "item"
  let first := Std.Http.URI.EncodedQueryParam.encode "1"
  let second := Std.Http.URI.EncodedQueryParam.encode "2"
  let query : Std.Http.URI.Query :=
    #[(key, some first), (key, some second)]
  expectRejected "duplicate query parameter"
    ((PddHttpProfile.Json.singleQueryValue? query "item").map fun _ => ())

def testJsonRequestBoundary : IO Unit := do
  expectAccepted "JSON content type"
    (PddHttpProfile.Json.requireJsonRequestBody
      (headers [("Content-Type", "application/json; charset=utf-8")])
      "{}")
  expectRejected "missing content type"
    (PddHttpProfile.Json.requireJsonRequestBody (headers []) "{}")
  expectRejected "non-JSON content type"
    (PddHttpProfile.Json.requireJsonRequestBody
      (headers [("Content-Type", "text/plain")])
      "{}")
  expectRejected "empty required body"
    (PddHttpProfile.Json.requireJsonRequestBody
      (headers [("Content-Type", "application/json")])
      "  ")

def testCookieRenderingBoundary : IO Unit := do
  match PddHttpProfile.Cookie.renderSetCookie "session" "valid-carrier" with
  | .ok rendered =>
      unless rendered.contains "session=valid-carrier" do
        fail "valid cookie was not rendered"
  | .error message =>
      fail s!"valid cookie was rejected: {message}"
  expectRejected "cookie value header injection"
    ((PddHttpProfile.Cookie.renderSetCookie
      "session" "value\r\nx-injected=1").map fun _ => ())
  expectRejected "cookie attribute injection"
    ((PddHttpProfile.Cookie.renderSetCookie
      "session" "value" { domain := some "example.test; Secure" }).map fun _ => ())
  expectRejected "SameSite=None without Secure"
    ((PddHttpProfile.Cookie.renderSetCookie
      "session" "value"
      { secure := false
        sameSite := some .none }).map fun _ => ())

inductive TestRelease where
  | cookie (value : String)
  | header (value : String)

def testResponseReleaseAmbiguity : IO Unit := do
  let cookieValue : TestRelease -> Option String
    | .cookie value => some value
    | .header _ => none
  let releaseHeaders :
      TestRelease ->
        Except String
          (List (Std.Http.Header.Name × Std.Http.Header.Value))
    | .cookie _ => pure []
    | .header value => do
        pure [← PddHttpProfile.Json.header "x-test" value]
  let single :
      PddCore.ApplicationResult Nat TestRelease :=
    { response := 7
      releases := [.cookie "only", .header "header"] }
  match
      PddHttpProfile.Server.ResponseEnvelope.ofApplicationResult
        id cookieValue releaseHeaders single with
  | .ok envelope =>
      unless envelope.credentialCookieValue == some "only" do
        fail "single credential release was not retained"
  | .error message =>
      fail s!"single credential release was rejected: {message}"
  let duplicate :
      PddCore.ApplicationResult Nat TestRelease :=
    { response := 7
      releases := [.cookie "first", .cookie "second"] }
  expectRejected "multiple credential-cookie releases"
    ((PddHttpProfile.Server.ResponseEnvelope.ofApplicationResult
      id cookieValue releaseHeaders duplicate).map fun _ => ())

def testLeanImportsAndUnknownPddExtensions : IO Unit := do
  let document ← readOpenApiYamlDocument "
openapi: 3.1.0
x-pdd:
  defaultLeanImports: [Global.Spec]
paths:
  /items:
    get:
      operationId: getItems
      x-pdd:
        leanStatement:
          imports: [Endpoint.Spec]
          name: EndpointSpec
          statement: True
          properties:
            - id: contract
              statement: True
      responses:
        '200':
          description: ok
"
  let model ←
    match Model.parse "test-openapi.yaml" document with
    | .ok model => pure model
    | .error message => fail s!"Lean import document was rejected: {message}"
  let generated ←
    match Model.openApiPropertyObligationsLean
        "test-openapi.yaml" failurePolicyConfig model with
    | .ok generated => pure generated
    | .error message => fail s!"Lean import generation failed: {message}"
  expectContains generated "import Global.Spec" "global Lean import"
  expectContains generated "import Endpoint.Spec" "operation Lean import"
  let unknownExtension := "
openapi: 3.1.0
x-pdd:
  ignoredSetting: true
paths: {}
"
  expectModelRejected unknownExtension "unsupported key `ignoredSetting`"
    "unknown x-pdd extension"

def testPathTemplateGeneration : IO Unit := do
  let yaml := "
openapi: 3.1.0
paths:
  /items/{itemId}:
    get:
      operationId: getItem
      parameters:
        - $ref: '#/components/parameters/ItemId'
      responses:
        '200':
          description: ok
components:
  parameters:
    ItemId:
      name: itemId
      in: path
      required: true
      schema:
        type: integer
        minimum: 1
"
  let generated ← generateHttpServer yaml
  expectContains generated "| itemsByItemId (itemId : String)"
    "path constructor"
  expectContains generated "| [\"items\", itemId] => some (.itemsByItemId itemId)"
    "path route capture"
  expectContains generated "getItemParseRequestParams (target : Std.Http.RequestTarget)"
    "path parameter parser input"
  expectContains generated "PddHttpProfile.Json.requiredPathAs itemIdSource \"itemId\" false"
    "path parameter decoding"
  let undeclared := "
openapi: 3.1.0
paths:
  /items/{itemId}:
    get:
      operationId: getItem
      responses:
        '200':
          description: ok
"
  expectModelRejected undeclared
    "does not declare path parameter `itemId`" "undeclared path parameter"

def testUnsupportedSchemaKeyIsRejected : IO Unit :=
  expectModelRejected "
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: string
      readOnly: true
" "unsupported key `readOnly`" "unsupported schema key"

def testMissingPropertyStatementIsRejected : IO Unit :=
  expectModelRejected "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      x-pdd:
        leanStatement:
          properties:
            - id: contract
      responses:
        '200':
          description: ok
" "missing string `statement`" "missing PDD statement"

def testPropertyTheoremsAreGroupedByOperation : IO Unit := do
  let generated ← generatePropertySupport "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      x-pdd:
        leanStatement:
          properties:
            - id: visible
              statement: True
      responses:
        '200':
          description: ok
  /health:
    get:
      operationId: getHealth
      x-pdd:
        leanStatement:
          properties:
            - id: healthy
              statement: True
      responses:
        '200':
          description: ok
"
  expectContains generated "structure GetItemsPropertyTheorems"
    "operation property theorem bundle"
  expectContains generated "getItems : GetItemsPropertyTheorems"
    "root operation property field"
  expectContains generated "getHealth : GetHealthPropertyTheorems"
    "second root operation property field"

def run : IO Unit := do
  testApplicationConfig
  testCredentialSourceParsing
  testFormAndRedirectBoundaries
  testPortParsing
  testEnumWireValues
  testOverriddenSchemaUsesNamedCodec
  testApplicationBoundaryGeneration
  testOperationLocalRequestFieldTypes
  testLeanStringEscaping
  testInvalidHttpPathRejected
  testInvalidLeanImportRejected
  testSchemaDependencyOrder
  testConstraintGeneration
  testResponseConstraintValidation
  testTransportBadRequestMustBeDeclared
  testOperationSecuritySourceGeneration
  testBasicSecurityPresentationGeneration
  testFormTextAndHeaderGeneration
  testServerWithoutSecurity
  testMissingSecurityAdapterRejected
  testUnsupportedSecurityCompositionRejected
  testGeneratedParameterCollisionRejected
  testInvalidServerConfigurationRejected
  testUnsupportedValidationIsRejected
  testServerErrorRequiresFailureCondition
  testFailurePolicyGeneration
  testMissingFailureResponseGeneratesImpossiblePolicy
  testAdditionalStatusIsAccepted
  testOptionalQueryIsAccepted
  testOptionalJsonWireSemantics
  testDuplicateQueryIsRejected
  testJsonRequestBoundary
  testCookieRenderingBoundary
  testResponseReleaseAmbiguity
  testLeanImportsAndUnknownPddExtensions
  testPathTemplateGeneration
  testUnsupportedSchemaKeyIsRejected
  testMissingPropertyStatementIsRejected
  testPropertyTheoremsAreGroupedByOperation

end PddHttpProfile.OpenApiTest

def main : IO UInt32 := do
  try
    PddHttpProfile.OpenApiTest.run
    IO.println "PddHttpProfile OpenAPI tests passed"
    pure 0
  catch error =>
    IO.eprintln s!"PddHttpProfile OpenAPI tests failed: {error}"
    pure 1
