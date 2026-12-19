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

def testStatusOnly : IO Unit := IO.FS.withTempFile fun handle path => do
  handle.putStr "
openapi: 3.1.0
paths:
  /ready:
    get:
      operationId: ready
      x-pdd:
        leanStatement:
          name: Demo.Ready
          statement: 'out = Std.Http.Status.noContent'
      responses:
        '204': {description: ready}
        '400': {description: invalid}
"
  handle.flush
  let config := OpenApiApplicationConfig.statusOnly "Demo.Web" "Spec.Types" path
  let files ← config.adapterConfig.generatedFiles
  for (leaf, fragment) in [("Input", "import Spec.Types"),
      ("Contracts", "out = Std.Http.Status.noContent"),
      ("EndpointSpec", "Demo.Ready before out"),
      ("HttpServer", "Demo.Web.encode"), ("HttpServer", "Demo.Web.Op")] do
    let some (_, source) := files.find? (·.1 == config.layout.filePath leaf)
      | fail s!"missing status-only module {leaf}"
    expectContains source fragment leaf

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
  IO.FS.withTempFile fun handle path => do
    handle.putStr "
openapi: 3.1.0
paths:
  /health:
    get:
      operationId: health
      responses:
        '204': {description: ok}
        '400': {description: failed to read request}
"
    handle.flush
    let legacy := { config with sourcePath := path }.adapterConfig
    unless legacy.wireOutput?.isNone do fail "legacy adapter requires wire module metadata"
    let legacyFiles ← legacy.generatedFiles
    unless legacyFiles.map Prod.fst == [legacy.propertyObligationsPath, legacy.serverPath] do
      fail "legacy HTTP configuration must generate exactly the property and server modules"
    let wireProperties : WirePropertyConfig := {
      codecNamespace := server.namespaceName, invocationType := server.applicationRequestType
      payloadType := fun _ => "Payload", nullaryOperations := ["health"]
      executionBinders := [{ name := "result", typeExpr := "Application.Result" }]
      executionLocals := [], executionInput := "InputInvariant decodedReq", step := "Exec decodedReq result"
      refinementType := "Refines", refinementApplication := "refines", contextProofs := [] }
    let split := { config with sourcePath := path
                               propertyObligations := { properties with wire? := some wireProperties } }.adapterConfig
    let splitFiles ← split.generatedFiles
    let wirePath := layout.filePath "HttpWire"
    unless splitFiles.map Prod.fst == [wirePath, split.propertyObligationsPath, split.serverPath] do
      fail "wire HTTP configuration must also emit its shared codec"
    for (file, source) in splitFiles do
      if file == split.propertyObligationsPath || file == split.serverPath then
        expectContains source ("import " ++ layout.moduleName "HttpWire") "shared wire codec"
      if file == split.propertyObligationsPath then
        expectContains source "(InputInvariant decodedReq) →\n  Exec decodedReq result →\n  ∃ reply,"
          "a successful step must produce a wire response"
        expectContains source "responseEncodable := cert.responseEncodable"
          "the wire certificate must carry the proof of totality"
      if file == split.serverPath then
        expectContains source "theorem rejectionOwned" "raw request rejection uses the real boundary"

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
  let yaml := "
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
          minLength: 3
          maxLength: 9
    ListResponse:
      type: object
      required: [items]
      properties:
        items:
          type: array
          items:
            type: string
"
  let parse := fun input => do
    let raw ← readOpenApiYamlDocument input
    match Model.parse "test-openapi.yaml" raw with
    | .ok document => pure document
    | .error message => fail s!"application boundary parsing failed: {message}"
  let document ← parse yaml
  let requestConfig : Model.ApplicationRequestRenderConfig :=
    { imports := []
      namespaceName := "Domain"
      requestTypeName := "Request"
      fieldOverrides := [{ name := "secret", included := false, emitValueValidator := true }]
      extraFields := [
        { name := "authorized", typeExpr := "Bool", defaultExpr := some "false" }
      ] }
  let request ←
    match Model.applicationRequestLean "test-openapi.yaml" requestConfig document with
    | .ok source => pure source
    | .error message => fail s!"application request generation failed: {message}"
  expectContains request "title : String" "application request field"
  expectNotContains request "secret :" "application request exclusion"
  expectContains request "def PostItemRequestPayload.secretValid (value : String)"
    "excluded wire field validator"
  expectContains request "!(value.toList.length < 3) && !(value.toList.length > 9)"
    "wire field validator uses the request schema bounds"
  let changed := yaml.replace "minLength: 3" "minLength: 2"
  let changedModel ← parse changed
  match Model.applicationRequestLean "test-openapi.yaml" requestConfig changedModel with
  | .error message => fail message
  | .ok generated =>
      expectContains generated "!(value.toList.length < 2)" "updated application constraint"
  expectContains (← generatePropertySupport changed) "secret.toList.length < 2"
    "updated JSON constraint"
  let objectField ← parse (yaml.replace
    "type: string\n          minLength: 3\n          maxLength: 9"
    "$ref: '#/components/schemas/ListResponse'")
  match Model.applicationRequestLean "test-openapi.yaml" requestConfig objectField with
  | .ok _ => fail "generated a scalar validator for a referenced object"
  | .error message =>
      expectContains message "requires a standard string or integer field" "unsupported validator shape"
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

def testDomainSchemaDefaults : IO Unit := do
  let yaml := "
openapi: 3.1.0
paths:
  /items:
    post:
      operationId: postItem
      requestBody:
        required: true
        content:
          application/json:
            schema: {$ref: '#/components/schemas/Input'}
      responses:
        '204': {description: ok}
    patch:
      operationId: patchItem
      requestBody:
        required: true
        content:
          application/json:
            schema: {$ref: '#/components/schemas/Patch'}
      responses:
        '204': {description: ok}
components:
  schemas:
    Patch:
      type: object
      properties:
        flag: {type: boolean}
    Input:
      type: object
      properties:
        flag: {type: boolean, default: false}
        label: {type: string, default: 'false'}
"
  let wire : Model.ApplicationRequestRenderConfig := { imports := [], namespaceName := "Wire" }
  let domain : Model.ApplicationRequestRenderConfig := {
    imports := [], namespaceName := "Domain", requestTypeName := "Request"
    fieldOverrides := [{ name := "flag", useSchemaDefault := true },
                       { name := "label", useSchemaDefault := true }] }
  let parse (source : String) := do
    let raw ← readOpenApiYamlDocument source
    IO.ofExcept (Model.parse "defaults.yaml" raw)
  for defaultValue in ["true", "false"] do
    let doc ← parse (yaml.replace "boolean, default: false" ("boolean, default: " ++ defaultValue))
    let normalized ← IO.ofExcept (Model.applicationRequestLean "defaults.yaml" domain doc)
    let invocation ← IO.ofExcept (Model.applicationRequestLean "defaults.yaml" wire doc
      (some { name := "toDomain", target := domain }))
    expectContains normalized ("abbrev PostItemRequestPayload.flagDefault : Bool := " ++ defaultValue)
      "domain value follows the schema default"
    expectContains normalized "labelDefault : String := \"false\"" "quoted scalar remains a string"
    expectContains invocation "flag : Option (Bool) := none" "wire input retains presence"
    expectContains invocation "payload.flag.getD (Domain.PostItemRequestPayload.flagDefault)"
      "projection uses the same default as domain constructors and theorems"
    expectContains normalized "structure PatchItemRequestPayload where\n  flag : Option (Bool) := none"
      "a different operation without a default retains presence"
    expectContains invocation "| .patchItem payload => .patchItem { flag := payload.flag }"
      "no fallback leaks across operations"
  let invalid ← parse (yaml.replace "boolean, default: false" "boolean, default: 'false'")
  match Model.applicationRequestLean "defaults.yaml" domain invalid with
  | .ok _ => fail "accepted a quoted string as a boolean default"
  | .error message => expectContains message "invalid or unsupported domain default" "typed default rejection"

def testOperationLocalRequestFieldTypes : IO Unit := do
  let raw ← readOpenApiYamlDocument "
openapi: 3.1.0
paths:
  /by-name:
    get:
      operationId: getByName
      x-pdd:
        leanStatement: {name: ByName, statement: 'key.length > 0'}
      parameters:
        - $ref: '#/components/parameters/NameKey'
      responses:
        '204':
          description: ok
  /by-number:
    get:
      operationId: getByNumber
      x-pdd:
        leanStatement: {name: ByNumber, statement: 'key > 0'}
      parameters:
        - $ref: '#/components/parameters/NumberKey'
      responses:
        '204':
          description: ok
  /health:
    get:
      operationId: health
      x-pdd:
        leanStatement: {name: Health, statement: 'request = Domain.Request.health'}
      responses:
        '204': {description: ok}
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
  let contracts ← IO.ofExcept <| Model.operationContractsLean "operation-local-fields.yaml"
    { imports := [], binders := [] } config document
  expectContains contracts "(req : Domain.GetByNameRequestPayload)" "typed string contract"
  expectContains contracts "(req : Domain.GetByNumberRequestPayload)" "typed integer contract"
  expectContains contracts "let key := req.key" "local OpenAPI parameter"
  expectContains contracts "| .getByNumber payload => ByNumber payload"
    "sum-typed request adapter"
  expectContains contracts "| .health => Health" "nullary request adapter"
  expectNotContains contracts "HealthRequestPayload" "nullary contract has no payload"
  unless (← IO.ofExcept (config.nullaryOperations "operation-local-fields.yaml" document)) == ["health"] do
    fail "domain request arity disagrees with its generated constructors"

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
  let yaml := "
openapi: 3.1.0
security:
  - bearerAuth: []
paths:
  /bearer:
    get:
      operationId: getBearer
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
  /optional:
    get:
      operationId: getOptional
      security:
        - {}
        - cookieAuth: []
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
  let generated ← generateHttpServer yaml
  let raw ← readOpenApiYamlDocument yaml
  let .ok document := Model.parse "security.yaml" raw | fail "could not parse security fixture"
  let request : Model.ApplicationRequestRenderConfig :=
    { imports := [], namespaceName := "Domain", authenticationPredicate := some "RequiresAuth"
      extraFields := [{ name := "credential", typeExpr := "Option String", defaultExpr := some "none"
                        condition := .acceptsCredential, getterName := some "credential" }] }
  let .ok domain := Model.applicationRequestLean "security.yaml" request document
    | fail "could not generate security-aware request"
  expectContains domain "| .getBearer _ => True" "inherited required authentication"
  expectContains domain "| .getPublic => False" "public override without credential payload"
  expectContains domain "| .getOptional _ => False" "anonymous alternative permits public access"
  expectContains domain "| .getOptional payload => payload.credential" "optional credential projection"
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
    "(.mk \"cache-control\", true)"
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

def testCredentialResponseHeaders : IO Unit := do
  let yaml := "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      responses:
        '200':
          description: issue
          headers:
            Set-Cookie:
              schema: {type: string}
              x-pdd: {credential: issue, required: true}
        '204':
          description: clear
          headers:
            Set-Cookie:
              schema: {type: string}
              x-pdd: {credential: clear, required: true}
        '401':
          description: no change
"
  let generated ← generateHttpServer yaml
  expectContains generated "some .getItems, 200, some value" "issue only on the specified response"
  expectContains generated "some .getItems, 204, _ => do" "clear only on the specified response"
  expectContains generated "| _, _, _ => pure []" "leave other responses alone"
  expectHttpServerGenerationRejected yaml
    { httpServerConfig with security? := some { httpSecurityConfig with credentialCookieValueFromReleaseExpr := none } }
    "credentialCookieValueFromReleaseExpr" "issuance needs a credential source"
  expectModelRejected (yaml.replace "Set-Cookie:" "X-Token:")
    "only via Set-Cookie" "reject unsupported credential clearing"
  let issuedHeaderYaml := yaml.replace "description: issue\n          headers:\n            Set-Cookie:"
    "description: issue\n          headers:\n            X-Renamed-Token:"
  expectHttpServerGenerationRejected issuedHeaderYaml httpServerConfig
    "credentialHeaderValueFromReleaseExpr" "plain credential header needs its own release projection"
  let headerServer ← generateHttpServerWith
    { httpServerConfig with security? := some { httpSecurityConfig with
        credentialHeaderValueFromReleaseExpr := some "apiKeyValue" } } issuedHeaderYaml
  expectContains headerServer
    "| some .getItems, 200, some value => do\n      pure (headers ++ [← PddHttpProfile.Json.namedHeader (.mk \"x-renamed-token\") value])"
    "credential uses the header name and response from the OpenAPI declaration"
  expectContains headerServer "| _, _, _ => pure headers" "other responses omit the credential header"

def testUnsupportedValidationIsRejected : IO Unit := do
  (expectModelRejected "
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: object
      additionalProperties: {type: integer}
      properties: {}
" "additionalProperties" "unsupported schema-valued additionalProperties")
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

def testBufferedHttpResponse : IO Unit := do
  let plan : PddHttpProfile.Json.ResponsePlan :=
    { status := .created
      headers := [(.ofString! "X-Example", .ofString! "kept")]
      body := some (.json (.str "雪")) }
  let raw ← IO.ofExcept plan.toHttpResponse
  unless raw.line.status == .created && raw.body == "\"雪\"".toUTF8 &&
      raw.line.headers.get? .contentType == some (.ofString! "application/json") &&
      raw.line.headers.get? (.ofString! "X-Example") == some (.ofString! "kept") do
    fail "buffered JSON response did not preserve its status, headers and serialized UTF-8"
  let empty ← IO.ofExcept ({ status := .noContent } : PddHttpProfile.Json.ResponsePlan).toHttpResponse
  unless empty.body.isEmpty && empty.line.status == .noContent && (empty.line.headers.get? .contentType).isNone do
    fail "204 must have an empty body and no inferred content type"
  let binary : ByteArray := ⟨#[0, 255, 10]⟩
  let data ← IO.ofExcept ({ plan with body := some (.bytes "application/octet-stream" binary) }).toHttpResponse
  unless data.body == binary && data.line.headers.get? .contentType == some (.ofString! "application/octet-stream") do
    fail "binary response altered its bytes or content type"
  expectRejected "invalid response media type"
    (({ plan with body := some (.text "invalid\r\nfield" "body") }).toHttpResponse.map fun _ => ())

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
  let headerValue : TestRelease -> Option String
    | .header value => some value
    | .cookie _ => none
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
        id cookieValue releaseHeaders single headerValue with
  | .ok envelope =>
      unless envelope.credentialCookieValue == some "only" do
        fail "single credential release was not retained"
      unless envelope.credentialHeaderValue == some "header" do
        fail "header credential was not retained separately from the cookie"
  | .error message =>
      fail s!"single credential release was rejected: {message}"
  let duplicate :
      PddCore.ApplicationResult Nat TestRelease :=
    { response := 7
      releases := [.cookie "first", .cookie "second"] }
  expectRejected "multiple credential-cookie releases"
    ((PddHttpProfile.Server.ResponseEnvelope.ofApplicationResult
      id cookieValue releaseHeaders duplicate).map fun _ => ())
  expectRejected "multiple credential-header releases"
    ((PddHttpProfile.Server.ResponseEnvelope.ofApplicationResult
      id cookieValue releaseHeaders { single with releases := [.header "first", .header "second"] }
        headerValue).map fun _ => ())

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

def testMalformedPropertyCollections : IO Unit := do
  for malformed in ["{id: impossible, statement: False}", "False", "null"] do
    expectModelRejected ("
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      x-pdd:
        leanStatement:
          properties: " ++ malformed ++ "
      responses:
        '200':
          description: ok
")
      "must be a sequence" "malformed operation property collection"
    expectModelRejected ("
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      responses:
        '200':
          description: ok
          x-pdd:
            properties: " ++ malformed ++ "
")
      "must be a sequence" "malformed response property collection"
  let generated ← generatePropertySupport "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      x-pdd:
        leanStatement:
          properties: []
      responses:
        '200':
          description: ok
          x-pdd:
            properties:
              - id: impossible
                statement: False
"
  expectContains generated "getItems_response_200_impossible :" "retained response obligation"
  expectContains generated "False" "retained false proposition"

def testInlineObjectCodecBoundary : IO Unit := do
  let nested := "
          type: object
          x-pdd:
            leanType: Lean.Json
          required: [age]
          properties:
            age:
              type: integer
              minimum: 18
"
  expectModelRejected ("
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: object
      required: [nested]
      properties:
        nested:" ++ nested)
    "inline object" "inline object override cannot erase required fields"
  expectModelRejected ("
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: array
      items:
        type: object
        x-pdd:
          leanType: Lean.Json
        required: [age]
        properties:
          age:
            type: integer
            minimum: 18
")
    "inline object" "inline array item override cannot erase constraints"
  let generated ← generatePropertySupport "
openapi: 3.1.0
paths: {}
components:
  schemas:
    Payload:
      type: object
      required: [nested]
      properties:
        nested:
          $ref: '#/components/schemas/Nested'
    Nested:
      type: object
      required: [age]
      properties:
        age:
          type: integer
          minimum: 18
"
  expectContains generated "age < 18" "referenced object retains its schema codec"

/-- Compile and execute emitted source, so regressions cannot pass on substring checks alone. -/
def checkGeneratedProgram (source : String) : IO Unit :=
  IO.FS.withTempDir fun directory => do
    let path := directory / "GeneratedRegression.lean"
    IO.FS.writeFile path source
    let output ← IO.Process.output { cmd := "lean", args := #["--run", path.toString] }
    unless output.exitCode == 0 do
      fail s!"generated regression failed:\n{output.stdout}\n{output.stderr}"

def testWirePropertyBinders : IO Unit := do
  let yaml := "
openapi: 3.1.0
paths:
  /items/{itemId}:
    get:
      operationId: getItem
      parameters:
        - $ref: '#/components/parameters/ItemId'
      x-pdd:
        leanStatement:
          properties:
            - id: header
              statement: 'itemId = 42 → httpResp.line.headers = httpReq.line.headers'
      responses:
        '200': {description: ok}
        '400': {description: invalid parameter}
components:
  parameters:
    ItemId:
      name: itemId
      in: path
      required: true
      schema: {type: integer, minimum: 1}
"
  let config : OpenApiPropertyObligationsRenderConfig := { failurePolicyConfig with
    wire? := some {
      codecNamespace := "Wire", invocationType := "Invocation", payloadType := fun _ => "Payload"
      executionBinders := [], executionLocals := [], step := "True", refinementType := "Refines"
      refinementApplication := "refines", contextProofs := [] }}
  let render (source : String) := do
    let model ← Model.read "wire.yaml" source
    pure (Model.openApiPropertyObligationsLean "wire.yaml" config model)
  let model ← Model.read "wire.yaml" yaml
  let rewrite := { httpServerConfig with security? := some httpSecurityConfig }
  match Model.openApiHttpServerLean "wire.yaml" rewrite model .wire with
  | .ok _ => fail "wire decoder allowed a callback to overwrite a parsed path parameter"
  | .error reason =>
    expectContains reason "cannot rewrite decoded operation fields" "stable HTTP parameter"
  let _ ← IO.ofExcept (Model.openApiHttpServerLean "wire.yaml" rewrite model .complete)
  match ← render yaml with
  | .error e => fail e
  | .ok code =>
    expectContains code "(wireReq : Std.Http.Request String)" "raw input used to prove the typed request"
    expectContains code "(wireResp : Std.Http.Response ByteArray)" "raw output used to prove the typed response"
    expectContains code "let httpReq : Std.Http.Request Unit" "no declared request body"
    expectContains code "let httpResp : Std.Http.Response Wire.getItemResponseBody" "operation-level response body"
    expectContains code "let itemId := payload.itemId" "parameter comes from the decoded operation"
    expectContains code "getItemParseRequestParams wireReq.line.uri = .ok requestParams"
      "successful execution proves the actual parameter parse"
    expectContains code "httpResp.line.headers = httpReq.line.headers" "wire headers stay accessible in the property"
  match ← render (yaml.replace "itemId" "httpReq") with
  | .ok _ => fail "ambiguous wire request/parameter name was accepted"
  | .error e => expectContains e "ambiguous OpenAPI theorem binder" "parameter name collision"
  let health ← Model.read "health.yaml" "
openapi: 3.1.0
paths:
  /health:
    get:
      operationId: getHealth
      x-pdd:
        leanStatement:
          properties:
            - id: healthy
              statement: 'httpResp.line.status = Std.Http.Status.ok'
      responses:
        '200': {description: ok}
"
  let healthConfig := { config with wire? := config.wire?.map fun w => { w with nullaryOperations := ["getHealth"] } }
  match Model.openApiPropertyObligationsLean "health.yaml" healthConfig health with
  | .error e => fail e
  | .ok code =>
    expectContains code "let decodedReq := Invocation.getHealth\n" "public operation with no fields"
    if code.contains "Invocation.getHealth payload" then fail "nullary operation received a payload"
  let shapes ← Model.read "shapes.yaml" "
openapi: 3.1.0
paths:
  /items:
    post:
      operationId: postItem
      x-pdd:
        leanStatement:
          rejections:
            - id: malformed-json
              when: 'raw.body = \"[\"'
          properties:
            - id: shape
              statement: 'httpReq.body.value = 7 → httpResp.line.status = Std.Http.Status.created'
      requestBody:
        required: true
        content:
          application/json:
            schema: {$ref: '#/components/schemas/Alias'}
      responses:
        '201':
          description: item
          content:
            application/json:
              schema: {$ref: '#/components/schemas/Alias'}
          x-pdd:
            properties:
              - id: value
                binders:
                  witness: '{ n : Int // n = httpReq.body.value + httpResp.body.value }'
                assumptions: ['0 ≤ witness.val']
                statement: 'witness.val = httpReq.body.value + httpResp.body.value'
        '202':
          description: message
          content:
            text/plain:
              schema: {$ref: '#/components/schemas/Message'}
        '204':
          description: empty
          x-pdd:
            properties:
              - id: empty
                statement: 'httpResp.body = ()'
        '400': {description: malformed input}
components:
  schemas:
    Alias:
      type: object
      x-pdd: {leanType: Domain}
      required: [value]
      properties:
        value: {type: integer}
    Message: {type: string}
"
  let domainResponsePayload := fun (_ : String) (status : Nat) (source : String) =>
    (if status == 201 then "DomainResponse.item? " else "DomainResponse.message? ") ++ source
  let resultBinder : OpenApiBinder := { name := "result", typeExpr := "PddCore.ApplicationResult DomainResponse Release" }
  let shapeConfig : OpenApiPropertyObligationsRenderConfig := {
    config with
    namespaceName := "Shapes"
    endpointIdType := "EndpointId"
    runtimeFailureType := none
    domainContext := { binders := [{ name := "decodedReq", typeExpr := "ApplicationRequest" }, resultBinder], assumptions := [] }
    operationBindingConfig := { generatedNamespace := "Shapes", httpRequestExpr := "decodedReq", responseExpr := "result.response" }
    bodyRenderConfig := {
      httpRequestType := "ApplicationRequest", responseType := "DomainResponse"
      requestSourceExpr := "httpReq", responseSourceExpr := "response"
      requestPayloadExpr? := some fun _ source => "match " ++ source ++ " with | .postItem payload => some payload"
      responsePayloadExpr? := some domainResponsePayload }
    responseStatusToNatExpr := "httpResp.line.status.toCode.toNat"
    wire? := config.wire?.map fun w => { w with invocationType := "ApplicationRequest", executionBinders := [resultBinder], refinementType := "True" } }
  let properties ← IO.ofExcept (Model.openApiPropertyObligationsLean "shapes.yaml" shapeConfig shapes (some "Wire"))
  expectContains properties "postItem_reject_malformed_jsonObligation : Prop :=\n  ∀ (raw : Std.Http.Request String),"
    "input rejection has only a raw request binder"
  expectContains properties "PddHttpProfile.Server.RejectsBadRequest Wire.httpRequestFromStd raw"
    "input rejection links the actual request decoder and reply"
  match Model.openApiPropertyObligationsLean "shapes.yaml" { shapeConfig with wire? := none } shapes with
  | .ok _ => fail "raw rejection obligation disappeared without a wire codec"
  | .error message => expectContains message "require the HTTP wire codec" "unsupported raw rejection"
  expectContains properties "let httpReq : Std.Http.Request postItemRequestBody" "schema-typed request"
  expectContains properties "let httpResp : Std.Http.Response postItemResponse201Body" "status-specific response"
  expectContains properties "let httpResp : Std.Http.Response Unit" "no-content response"
  expectContains properties "postItemDecodeRequestBody wireReq.body = .ok requestBody" "exact request decoder result"
  let server := { httpServerConfig with
    namespaceName := "Wire"
    openApiPropertiesNamespace := "Shapes"
    security? := none
    endpointIdType := "EndpointId"
    headersFromReleaseExpr := "fun _ => pure []"
    responsePayloadExpr? := some domainResponsePayload }
  let generated ← IO.ofExcept (Model.openApiHttpServerLean "shapes.yaml" server shapes .wire)
  let fixture := "
structure Domain where
  value : Int
  extra : Int := 17
structure Payload where
  value : Int
inductive EndpointId where | postItem
inductive ApplicationRequest where | postItem (payload : Payload)
def ApplicationRequest.mkPostItem (value : Int) : ApplicationRequest := .postItem { value }
inductive DomainResponse where | item (body : Domain) | message (body : String) | empty
def DomainResponse.item? : DomainResponse → Option Domain | .item body => some body | _ => none
def DomainResponse.message? : DomainResponse → Option String | .message body => some body | _ => none
abbrev Release := Unit
abbrev HttpRequest := Std.Http.Request (Option ApplicationRequest)
abbrev HttpResponse := Std.Http.Response (Option DomainResponse)
def encodeResponse (response : DomainResponse) : HttpResponse :=
  let status : Std.Http.Status := match response with | .item _ => .created | .message _ => .accepted | .empty => .noContent
  { line := { status }, body := some response }
def failureResponse (status : Std.Http.Status) : HttpResponse := { line := { status }, body := none }
"
  -- Compile the certificate bridge along with the actual codec. In particular
  -- `witness`'s type depends on *both* schema bodies, which are only available
  -- after selecting the response status and projecting the rendered entity.
  let declarations := (properties.splitOn "\n").dropWhile (· != "namespace Shapes")
  if declarations.isEmpty then fail "missing generated shape obligations"
  checkGeneratedProgram <| generated.replace "namespace Shapes" (fixture ++ "\nnamespace Shapes") ++
    String.intercalate "\n" declarations ++ "
def main : IO Unit := do
  let parsed ← IO.ofExcept (Wire.postItemDecodeRequestBody \"{\\\"value\\\":7,\\\"extra\\\":99}\")
  unless parsed.value == 7 && parsed.extra == 17 do throw (IO.userError \"non-schema field came from input\")
  for response in [DomainResponse.item parsed, .message \"later\", .empty] do
    let raw ← IO.ofExcept <| Wire.encodeHttpResponse (some .postItem) { response, releases := [] }
    let body := Wire.postItemResponseBodyOf response raw
    let encoded ← IO.ofExcept <| Wire.postItemResponseBodyBytes body
    unless encoded == raw.body do throw (IO.userError \"typed and sent body differ\")
    match body, response with
    | .status201 item, .item _ => unless item.value == 7 do throw (IO.userError \"wrong JSON body\")
    | .status202 message, .message _ => unless message == \"later\" do throw (IO.userError \"wrong text body\")
    | .empty, .empty => unless raw.body.isEmpty do throw (IO.userError \"unexpected entity\")
    | _, _ => throw (IO.userError \"wrong status-specific body constructor\")
"

def testWirePresenceAndPathRuntime : IO Unit := do
  let querySource ← generateHttpServer "
openapi: 3.1.0
paths:
  /items:
    get:
      operationId: getItems
      parameters:
        - $ref: '#/components/parameters/Limit'
      responses:
        '200':
          description: ok
components:
  parameters:
    Limit:
      name: limit
      in: query
      required: false
      schema:
        type: integer
        minimum: 1
        x-pdd:
          defaultExpr: '10'
"
  expectContains querySource "defaultedQueryAs query \"limit\" false (10)"
    "optional default query generation"
  let defaulted : OpenApiGeneratedField :=
    { sourceName := "limit"
      leanName := "limit"
      baseType := "Count"
      typeExpr := "Count"
      defaultExpr := some "10"
      presence := .defaulted "10"
      constraints := { kind := .integer, minimum := some 1 } }
  let optional : OpenApiGeneratedField :=
    { defaulted with
      typeExpr := "MaybeCount"
      defaultExpr := some "none"
      presence := .optional }
  let required : OpenApiGeneratedField :=
    { defaulted with
      baseType := "Option Int"
      typeExpr := "Option Int"
      defaultExpr := none
      presence := .required
      constraints := {} }
  let queryFunction (name : String) (field : OpenApiGeneratedField) :=
    "def " ++ name ++ " (query : Std.Http.URI.Query) : Except String (" ++ field.typeExpr ++ ") := do\n" ++
      openApiQueryParserLine field ++ openApiQueryValidateFieldLean field ++
      "  pure limit\n\n"
  let paths := ["/", "/a%20b//", "/items/", "/%7Bid%7D/{id}//", "/caf%C3%A9/{id}",
    "/todos/{id}", "/todos/recent"]
  let endpoints ← paths.zipIdx |>.mapM fun (source, index) => do
    let path ← match PathTemplate.parse source with
      | .ok path => pure path
      | .error message => fail message
    pure ({ path
            methodName := "get"
            operationId := "route" ++ toString index } : OpenApiEndpointOperation)
  let routeSource ← match openApiHttpPathDefinitionsLeanFromEndpoints "paths.yaml" {} endpoints with
    | .ok source => pure source
    | .error message => fail message
  for (a,b) in [("/x/{a}", "/x/{b}"), ("/{x}/foo", "/bar/{y}")] do
    let left ← IO.ofExcept (PathTemplate.parse a)
    let right ← IO.ofExcept (PathTemplate.parse b)
    for pair in [[left, right], [right, left]] do
      match openApiHttpPathDefinitionsLeanFromEndpoints "paths.yaml" {}
          (pair.zipIdx.map fun (p,i) => ⟨p,"get",s!"route{i}"⟩) with
      | .ok _ => fail "accepted ambiguous HTTP paths"
      | .error message =>
        expectContains message a "first ambiguous path"
        expectContains message b "second ambiguous path"
  for bad in ["/items?admin=true", "/{id", "/x{id}", "/{a/b}", "/bad%ZZ"] do
    match PathTemplate.parse bad with
    | .error _ => pure ()
    | .ok _ => fail s!"accepted malformed URI template {bad}"
  let endpointIds := "inductive EndpointId where\n" ++
    String.join (endpoints.map fun endpoint => "  | " ++ endpoint.operationId ++ "\n")
  checkGeneratedProgram <|
    "import PddHttpProfile.JsonServer\n\nabbrev Count := Int\nabbrev MaybeCount := Option Count\n" ++
    queryFunction "readDefaulted" defaulted ++ queryFunction "readOptional" optional ++
    queryFunction "readRequiredOption" required ++ endpointIds ++ routeSource ++ "
def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)
def rejected : Except String α → Bool
  | .error _ => true
  | .ok _ => false
def returns [BEq α] (result : Except String α) (expected : α) : Bool :=
  match result with
  | .ok actual => actual == expected
  | .error _ => false
def main : IO Unit := do
  let query (path : String) := (Std.Http.RequestTarget.parse! path).query
  require (returns (readDefaulted (query \"/\")) 10) \"missing defaulted parameter\"
  require (returns (readDefaulted (query \"/?limit=7\")) 7) \"present defaulted parameter\"
  require (rejected (readDefaulted (query \"/?limit=0\"))) \"default bypassed constraint\"
  require (rejected (readDefaulted (query \"/?limit=oops\"))) \"malformed input used default\"
  require (rejected (readDefaulted (query \"/?limit=1&limit=2\"))) \"duplicate input used default\"
  require (returns (readOptional (query \"/\")) none) \"optional alias became required\"
  require (returns (readOptional (query \"/?limit=7\")) (some 7)) \"optional alias lost value\"
  require (rejected (readRequiredOption (query \"/\"))) \"required Option became optional\"
  for wire in [\"/\", \"/a%20b//\", \"/items/\", \"/%7Bid%7D/value//\", \"/caf%C3%A9/x%2Fy\"] do
    let target := Std.Http.RequestTarget.parse! wire
    let some decoded := decodeHttpPath target
      | throw (IO.userError (\"route did not match: \" ++ wire))
    require (toString ((encodeHttpPath decoded).path) == wire) (\"route changed URI: \" ++ wire)
  require (decodeHttpPath (Std.Http.RequestTarget.parse! \"/items\")).isNone \"trailing slash was erased\"
  require (decodeHttpPath (Std.Http.RequestTarget.parse! \"/todos/recent\") == some .todosRecent) \"literal shadowed\"
  require (decodeHttpPath (Std.Http.RequestTarget.parse! \"/todos/3\") == some (.todosById \"3\")) \"parameter lost\"
"

def run : IO Unit := do
  testStatusOnly
  testApplicationConfig
  testCredentialSourceParsing
  testFormAndRedirectBoundaries
  testPortParsing
  testEnumWireValues
  testOverriddenSchemaUsesNamedCodec
  testApplicationBoundaryGeneration
  testDomainSchemaDefaults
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
  testCredentialResponseHeaders
  testUnsupportedValidationIsRejected
  testServerErrorRequiresFailureCondition
  testFailurePolicyGeneration
  testMissingFailureResponseGeneratesImpossiblePolicy
  testAdditionalStatusIsAccepted
  testOptionalQueryIsAccepted
  testOptionalJsonWireSemantics
  testDuplicateQueryIsRejected
  testJsonRequestBoundary
  testBufferedHttpResponse
  testCookieRenderingBoundary
  testResponseReleaseAmbiguity
  testLeanImportsAndUnknownPddExtensions
  testPathTemplateGeneration
  testUnsupportedSchemaKeyIsRejected
  testMissingPropertyStatementIsRejected
  testPropertyTheoremsAreGroupedByOperation
  testMalformedPropertyCollections
  testInlineObjectCodecBoundary
  testWirePresenceAndPathRuntime
  testWirePropertyBinders

end PddHttpProfile.OpenApiTest

def main : IO UInt32 := do
  try
    PddHttpProfile.OpenApiTest.run
    IO.println "PddHttpProfile OpenAPI tests passed"
    pure 0
  catch error =>
    IO.eprintln s!"PddHttpProfile OpenAPI tests failed: {error}"
    pure 1
