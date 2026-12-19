import PddCore.Project
import PddHttpProfile.OpenApi
import PddHttpProfile.OpenApiModel

namespace PddHttpProfile

structure OpenApiDomainGenerationConfig where
  operationContractsPath : System.FilePath
  operationContracts : OpenApi.Model.OperationContractRenderConfig
  applicationRequestPath : System.FilePath
  applicationRequest : OpenApi.Model.ApplicationRequestRenderConfig
  applicationProjection : Option OpenApi.Model.ApplicationRequestProjection := none
  endpointIdPath : System.FilePath
  endpointSpecPath : System.FilePath
  generatedNamespace : String
  endpointIdModule : String
  operationContractsModule : String
  endpointIdTypeName : String := "EndpointId"
  endpointSpecName : String := "EndpointSpec"
  domainRequest : OpenApi.Model.ApplicationRequestRenderConfig
  stateType : String
  domainOutputType : String
  /-- Optional `DomainOutput -> EndpointId` projection enforced by every branch. -/
  outputEndpointExpr : Option String := none
  /-- A mandatory condition, independent of the operation's handwritten formula. -/
  credentialRequirement : OpenApi.Model.Operation → Option String := fun _ => none
  openNamespaces : List String := []
  fallbackSpecName : String -> String

def OpenApiDomainGenerationConfig.endpointSpecFor
    (config : OpenApiDomainGenerationConfig)
    (operation : OpenApi.Model.Operation) : String :=
  operation.specName.getD (config.fallbackSpecName operation.operationId)

def OpenApiDomainGenerationConfig.endpointIdLean
    (config : OpenApiDomainGenerationConfig)
    (document : OpenApi.Model.Document) : String :=
  "namespace " ++ config.generatedNamespace ++ "\n\ninductive " ++
    config.endpointIdTypeName ++ " where\n" ++
    String.join (document.operations.map fun operation =>
      "  | " ++ OpenApi.leanEndpointConstructorName operation.operationId ++ "\n") ++
    "deriving DecidableEq, Repr\n\nend " ++ config.generatedNamespace ++ "\n"

def OpenApiDomainGenerationConfig.endpointSpecLean
    (config : OpenApiDomainGenerationConfig)
    (document : OpenApi.Model.Document)
    (nullary : List String) : String :=
  let extra := config.operationContracts.binders.drop 2
  let args := String.join (extra.map fun b => " " ++ b.name)
  let patterns := String.join (extra.map fun b => ", " ++ b.name)
  let types := String.join (extra.map fun b => b.typeExpr ++ " ->\n    ")
  "import " ++ config.endpointIdModule ++ "\nimport " ++
    config.operationContractsModule ++ "\n\nnamespace " ++
    config.generatedNamespace ++ "\n\n" ++
    String.join (config.openNamespaces.map fun namespaceName =>
      "open " ++ namespaceName ++ "\n") ++
    (if config.openNamespaces.isEmpty then "" else "\n") ++
    "def " ++ config.endpointSpecName ++ "\n  : " ++
    config.domainRequest.namespaceName ++ "." ++ config.domainRequest.requestTypeName ++
    " ->\n    " ++ config.stateType ++
    " ->\n    " ++ config.domainOutputType ++ " ->\n    " ++ types ++ "Prop\n" ++
    String.join (document.operations.map fun operation =>
      let constructor :=
        OpenApi.leanEndpointConstructorName operation.operationId
      let payload := if nullary.contains operation.operationId then "" else " payload"
      let applyContract := fun name => name ++ payload ++ " before out" ++ args
      let operationSpec := String.intercalate " ∧\n      "
        ((config.endpointSpecFor operation :: config.operationContracts.propertyNames operation).map applyContract)
      let branchSpec :=
        match config.outputEndpointExpr with
        | none => operationSpec
        | some projection =>
            "(" ++ projection ++ ") out = ." ++ constructor ++
              " ∧\n      " ++ operationSpec
      let branchSpec := if config.operationContracts.replyConstructor?.isSome then
          "out.line.status = out.body.status ∧\n      " ++ branchSpec else branchSpec
      let required := match config.credentialRequirement operation with
        | none => branchSpec
        | some guard => guard ++ " ∧\n      (" ++ branchSpec ++ ")"
      "  | ." ++ constructor ++ payload ++ ", before, out" ++ patterns ++ " => " ++ required ++ "\n") ++
    "\nend " ++ config.generatedNamespace ++ "\n"

def OpenApiDomainGenerationConfig.generatedFiles
    (config : OpenApiDomainGenerationConfig)
    (sourceName : String)
    (document : OpenApi.Model.Document) : Except String (List PddCore.GeneratedFile) := do
  let contracts ← OpenApi.Model.operationContractsLean
    sourceName config.operationContracts config.domainRequest document
  let request ← OpenApi.Model.applicationRequestLean
    sourceName config.applicationRequest document config.applicationProjection
  let nullary ← config.domainRequest.nullaryOperations sourceName document
  pure [
    (config.endpointIdPath, config.endpointIdLean document),
    (config.operationContractsPath, contracts),
    (config.applicationRequestPath, request),
    (config.endpointSpecPath, config.endpointSpecLean document nullary)
  ]

structure OpenApiAdapterConfig where
  id : String := "http"
  sourceName : String
  sourcePath : System.FilePath
  fallbackSource : String := ""
  generatedDirectory : System.FilePath
  wireOutput? : Option (System.FilePath × String) := none
  propertyObligationsPath : System.FilePath
  serverPath : System.FilePath
  propertyObligations : OpenApi.OpenApiPropertyObligationsRenderConfig
  server : OpenApi.OpenApiHttpServerRenderConfig
  domainGeneration? : Option OpenApiDomainGenerationConfig := none
  extraGeneratedFiles :
    OpenApi.Model.Document -> Except String (List PddCore.GeneratedFile) :=
      fun _ => .ok []
  policyChecks : List PddCore.NamedCheck := []
  verificationTargets : List PddCore.VerificationTarget := []
  runtimeTargets : List PddCore.RuntimeTarget := []
  applicationContracts : List PddCore.ApplicationOperationContract := []
  specificationImports : List String := []
  contractImports : List String := []
  verifiedImports : List String := []
  verifiedBindings : List PddCore.CertificateBindingRenderConfig := []

def OpenApiAdapterConfig.readSource (config : OpenApiAdapterConfig) : IO String := do
  if (← config.sourcePath.pathExists) then
    IO.FS.readFile config.sourcePath
  else if config.fallbackSource.isEmpty then
    throw <| IO.userError s!"missing OpenAPI source {config.sourcePath}"
  else
    pure config.fallbackSource

def OpenApiAdapterConfig.readDocument
    (config : OpenApiAdapterConfig)
    : IO OpenApi.Model.Document := do
  let source ← config.readSource
  OpenApi.Model.read config.sourceName source

def OpenApiAdapterConfig.renderFiles
    (config : OpenApiAdapterConfig) (doc : OpenApi.Model.Document)
    : IO (List PddCore.GeneratedFile) := do
  match (do
      let derived := match config.domainGeneration? with
        | some domain => domain.applicationRequest.bodyAssignments doc
        | none => []
      let nullary ← match config.domainGeneration? with
        | some domain => domain.applicationRequest.nullaryOperations config.sourceName doc
        | none => pure config.server.nullaryOperations
      let serverConfig :=
        { config.server with nullaryOperations := nullary, requestBodyDerivedAssignments :=
            config.server.requestBodyDerivedAssignments ++ derived }
      let (wireFiles, wireModule, server) ←
        match config.propertyObligations.wire? with
        | none => do
          let server ← OpenApi.Model.openApiHttpServerLean config.sourceName serverConfig doc
          pure ([], none, server)
        | some _ => do
          let some (path, moduleName) := config.wireOutput?
            | throw "wire-level HTTP properties require a generated codec path and module name"
          let wire ← OpenApi.Model.openApiHttpServerLean config.sourceName serverConfig doc .wire
            config.propertyObligations.openNamespaces
          let server ← OpenApi.Model.openApiHttpServerLean config.sourceName
            { serverConfig with imports := moduleName :: serverConfig.imports } doc .runtime
          pure ([(path, wire)], some moduleName, server)
      let propertyConfig := { config.propertyObligations with
        wire? := config.propertyObligations.wire?.map fun (wire : OpenApi.WirePropertyConfig) =>
          { wire with nullaryOperations := nullary } }
      let properties ← OpenApi.Model.openApiPropertyObligationsLean
        config.sourceName propertyConfig doc wireModule
        (config.domainGeneration?.any fun (d : OpenApiDomainGenerationConfig) =>
          d.operationContracts.replyConstructor?.isSome)
      let domain ←
        match config.domainGeneration? with
        | none => pure []
        | some domain => domain.generatedFiles config.sourceName doc
      let extra ← config.extraGeneratedFiles doc
      pure (wireFiles ++ [
        (config.propertyObligationsPath, properties),
        (config.serverPath, server)
      ] ++ domain ++ extra)) with
  | .ok files => pure files
  | .error message =>
      IO.eprintln message
      throw <| IO.userError
        s!"OpenAPI adapter {config.id} cannot generate all requested artifacts"

def OpenApiAdapterConfig.generatedFiles
    (config : OpenApiAdapterConfig) : IO (List PddCore.GeneratedFile) := do
  config.renderFiles (← config.readDocument)

def OpenApiAdapterConfig.init (config : OpenApiAdapterConfig) : IO Unit := do
  IO.FS.createDirAll config.generatedDirectory
  if !(← config.sourcePath.pathExists) && !config.fallbackSource.isEmpty then
    IO.FS.writeFile config.sourcePath config.fallbackSource
    IO.println s!"created {config.sourcePath}"

def OpenApiAdapterConfig.checkSchema (config : OpenApiAdapterConfig) : IO Bool := do
  let source ← config.readSource
  try
    let _ ← OpenApi.Model.read config.sourceName source
    pure true
  catch error =>
    IO.println error.toString
    pure false

def OpenApiAdapterConfig.contribution
    (config : OpenApiAdapterConfig)
    : PddCore.Contribution :=
  { id := config.id
    initAction := config.init
    generatedFiles := config.generatedFiles
    policyChecks :=
      { name := "openapi"
        run := config.checkSchema
        scope := .nonLlm } :: config.policyChecks
    verificationTargets := config.verificationTargets
    runtimeTargets := config.runtimeTargets
    applicationContracts := config.applicationContracts
    specificationImports := config.specificationImports
    contractImports := config.contractImports
    verifiedImports := config.verifiedImports
    verifiedBindings := config.verifiedBindings }

/--
Application-level OpenAPI generation with only artifact locations standardized.
All domain types, proof contexts, middleware semantics, runtime failures, and
certificate statements are supplied explicitly by the application.
-/
structure OpenApiApplicationConfig where
  id : String := "http"
  layout : PddCore.ApplicationModuleLayout
  sourcePath : System.FilePath
  fallbackSource : String := ""
  propertyObligations : OpenApi.OpenApiPropertyObligationsRenderConfig
  server : OpenApi.OpenApiHttpServerRenderConfig
  domainGeneration? : Option OpenApiDomainGenerationConfig := none
  propertyObligationsModuleName : String := "OpenApiPropertyObligations"
  wireModuleName : String := "HttpWire"
  serverModuleName : String := "HttpServer"
  generatedImportRoots : List PddCore.GeneratedImportRootConfig := []
  certificateBindings : List PddCore.CertificateBindingRenderConfig := []
  additionalGeneratedFiles :
    OpenApi.Model.Document -> Except String (List PddCore.GeneratedFile) :=
      fun _ => .ok []
  policyChecks : List PddCore.NamedCheck := []
  verificationTargets : List PddCore.VerificationTarget := []
  runtimeTargets : List PddCore.RuntimeTarget := []
  applicationContracts : List PddCore.ApplicationOperationContract := []
  specificationImports : List String := []
  contractImports : List String := []
  verifiedImports : List String := []

def OpenApiApplicationConfig.extraGeneratedFiles
    (config : OpenApiApplicationConfig)
    (document : OpenApi.Model.Document) :
    Except String (List PddCore.GeneratedFile) := do
  let additional ← config.additionalGeneratedFiles document
  pure <|
    config.generatedImportRoots.map (fun root => root.file) ++
    additional

def OpenApiApplicationConfig.adapterConfig
    (config : OpenApiApplicationConfig) : OpenApiAdapterConfig :=
  { id := config.id
    sourceName := config.sourcePath.toString
    sourcePath := config.sourcePath
    fallbackSource := config.fallbackSource
    generatedDirectory := config.layout.generatedDirectory
    wireOutput? := config.propertyObligations.wire?.map fun _ =>
      (config.layout.filePath config.wireModuleName, config.layout.moduleName config.wireModuleName)
    propertyObligationsPath :=
      config.layout.filePath config.propertyObligationsModuleName
    serverPath := config.layout.filePath config.serverModuleName
    propertyObligations := config.propertyObligations
    server := config.server
    domainGeneration? := config.domainGeneration?
    extraGeneratedFiles := config.extraGeneratedFiles
    policyChecks := config.policyChecks
    verificationTargets := config.verificationTargets
    runtimeTargets := config.runtimeTargets
    applicationContracts := config.applicationContracts
    specificationImports := config.specificationImports
    contractImports := config.contractImports
    verifiedImports := config.verifiedImports
    verifiedBindings := config.certificateBindings }

/-- Conventions for a stateless API returning a status with an empty body.
    The reviewed types module supplies `<app>.Op` and `<app>.encode`.
    Applications still choose their correctness claim, runtime and trust policy. -/
def OpenApiApplicationConfig.statusOnly (app typesModule : String)
    (sourcePath : System.FilePath := "api/openapi.yaml") : OpenApiApplicationConfig :=
  let layout := PddCore.ApplicationModuleLayout.forRoot app
  let input : OpenApi.Model.ApplicationRequestRenderConfig := {
    imports := [layout.moduleName "EndpointId", typesModule]
    namespaceName := layout.generatedNamespace
    requestTypeName := "Input"
    endpointIdType := some "EndpointId" }
  let domain : OpenApiDomainGenerationConfig := {
    generatedNamespace := layout.generatedNamespace
    endpointIdPath := layout.filePath "EndpointId"
    endpointIdModule := layout.moduleName "EndpointId"
    applicationRequestPath := layout.filePath "Input"
    applicationRequest := input
    domainRequest := input
    operationContractsPath := layout.filePath "Contracts"
    operationContractsModule := layout.moduleName "Contracts"
    operationContracts := {
      imports := [layout.moduleName "Input"]
      binders := [⟨"before", "Unit"⟩, ⟨"out", "Std.Http.Status"⟩] }
    stateType := "Unit"
    domainOutputType := "Std.Http.Status"
    endpointSpecPath := layout.filePath "EndpointSpec"
    fallbackSpecName := fun id => app ++ "." ++ id ++ "Spec" }
  let body := "(Option " ++ layout.moduleName "Input" ++ ")"
  let request := "(Std.Http.Request " ++ body ++ ")"
  let properties := layout.moduleName "Properties"
  let encode := app ++ ".encode"
  { layout, sourcePath
    domainGeneration? := some domain
    propertyObligations := {
      imports := [layout.moduleName "EndpointSpec"]
      namespaceName := properties
      bodyRenderConfig := {
        httpRequestType := request, responseType := "Std.Http.Status"
        requestPayloadExpr? := some fun id source =>
          "match " ++ source ++ " with | some (." ++ OpenApi.leanEndpointConstructorName id ++
            " payload) => some payload | _ => none" }
      operationBindingConfig := { generatedNamespace := layout.generatedNamespace
                                  httpRequestExpr := "httpReq", responseExpr := "response" }
      responseStatusToNatExpr := "response.toCode.toNat"
      runtimeFailureType := some "String" }
    server := {
      imports := [layout.moduleName "OpenApiPropertyObligations"]
      namespaceName := layout.moduleName "HttpServer"
      openNamespaces := [properties]
      openApiPropertiesNamespace := properties
      runtimePropertiesRefinementType := "∀ status, (" ++ encode ++ " status).line.status = status"
      httpRequestBodyType := body
      httpRequestType := request
      httpResponseType := "(Std.Http.Response (Option Std.Http.Status))"
      applicationRequestType := layout.moduleName "Input"
      applicationRequestToHttpRequestBodyExpr := "some"
      domainResponseType := "Std.Http.Status"
      releaseType := "Empty"
      encodeResponseExpr := encode
      routeNotFoundResponseExpr := encode ++ " .notFound"
      runtimeFailureType := "String"
      failureResponseFromStatusExpr := encode
      applicationFailureFromMessageExpr := "id"
      unexpectedFailureFromMessageExpr := "id"
      runtimeFailureMessageExpr := "id"
      effectType := app ++ ".Op" } }

private def acceptsPresentation (op : OpenApi.Model.Operation) : Bool :=
  op.security.any fun r => !r.schemes.isEmpty

private def requiresPresentation (op : OpenApi.Model.Operation) : Bool :=
  !op.security.isEmpty && op.security.all fun r => !r.schemes.isEmpty

/-- Attach the credential selected by the generated HTTP decoder. A single
    presentation cannot distinguish two schemes using the same carrier.
    Fail at generation time instead of interpreting YAML order as priority. -/
def OpenApiApplicationConfig.withCredentials (config : OpenApiApplicationConfig)
    (doc : OpenApi.Model.Document) (stateful : Bool) : Except String OpenApiApplicationConfig := do
  unless doc.operations.any acceptsPresentation do return config
  let some d := config.domainGeneration? | throw "credential extraction requires generated inputs"
  for op in doc.operations do
    let mut sources := []
    for name in op.security.flatMap (·.schemes) do
      let some (_, scheme) := doc.securitySchemes.find? (·.1 == name)
        | throw s!"{op.operationId}: unknown security scheme {name}"
      let source := match scheme with
        | .httpBearer _ => "Bearer"
        | .httpBasic => "Basic"
        | .apiKeyCookie cookie => "cookie " ++ cookie
      if sources.contains source then
        throw s!"{op.operationId}: ambiguous security alternatives for {source}"
      sources := source :: sources
    if requiresPresentation op && !op.responses.any (fun r => r.statusCode == 401 || r.statusCode == 403) then
      throw s!"{op.operationId}: required credentials need a 401 or 403 response"
  let request := d.applicationRequest.requestTypeName
  let input := { d.applicationRequest with
    authenticationPredicate := some (request ++ ".requiresCredential")
    extraFields := d.applicationRequest.extraFields ++
      [{name := "pddCredential", typeExpr := "PddHttpProfile.Credential.Presentation",
        defaultExpr := some ".absent", condition := .acceptsCredential,
        fromHttpCredential := some "id", getterName := some (request ++ ".credential")}] }
  let status := if d.operationContracts.httpBodyNamespace.isSome then "out.line.status" else "out"
  let unchanged := if stateful then " (after = before ∧ context.events = [])" else ""
  let contracts := { d.operationContracts with
    credentialLocals := fun op localName =>
      if acceptsPresentation op then "  let credential := " ++ localName ++ ".pddCredential\n" else "" }
  let domain := { d with
    applicationRequest := input
    domainRequest := input
    operationContracts := contracts
    credentialRequirement := fun op =>
      if requiresPresentation op then
        some ("PddHttp.RequiresCredential payload.pddCredential " ++ status ++ unchanged)
      else none }
  return { config with
    domainGeneration? := some domain
    server := { config.server with security? := some {} } }

/-- Stateful specifications see exactly the request head supplied by the HTTP
    decoder, the typed body, and the surface transition of this invocation. -/
def OpenApiApplicationConfig.withTransitions (config : OpenApiApplicationConfig)
    (surface context : String) : OpenApiApplicationConfig :=
  { config with domainGeneration? := config.domainGeneration?.map fun d =>
      let input := { d.applicationRequest with
        requestDeriving := ""
        extraFields := d.applicationRequest.extraFields ++
          [{name := "pddRequestHead", typeExpr := "Std.Http.Request.Head", fromRequestHead := true}] }
      let response := "Std.Http.Response Unit"
      { d with
        applicationRequest := input
        domainRequest := input
        stateType := surface
        domainOutputType := response
        operationContracts := { d.operationContracts with
          httpBodyNamespace := some config.propertyObligations.namespaceName
          binders := [⟨"before", surface⟩, ⟨"res", response⟩, ⟨"after", surface⟩, ⟨"context", context⟩] } } }

/-- The include command uses one tagged response for the proof and server.
    Only the status-specific branch may project a schema payload. -/
def OpenApiApplicationConfig.withTypedResponses (config : OpenApiApplicationConfig)
    (doc : OpenApi.Model.Document) (stateful : Bool) : OpenApiApplicationConfig :=
  let config := if stateful then config else config.withTransitions "Unit" "Unit"
  let props := config.propertyObligations
  let reply := props.namespaceName ++ ".Reply"
  let encode := props.namespaceName ++ ".encodeReply"
  let empty := props.namespaceName ++ ".emptyReply"
  let fallback := if doc.typedReplies.length > 1 then " | _ => none" else ""
  let payload := fun id code source =>
    "match " ++ source ++ " with | ." ++ OpenApi.Model.automaticApplicationResponseConstructorName id code ++
      " body => some body" ++ fallback
  let response := "Std.Http.Response " ++ reply
  let domain := config.domainGeneration?.map fun d =>
    let extra := if stateful then d.operationContracts.binders.drop 2 else []
    { d with
      domainOutputType := response
      outputEndpointExpr := some ("fun (r : " ++ response ++ ") => r.body.endpoint")
      operationContracts := { d.operationContracts with
        replyConstructor? := some OpenApi.Model.automaticApplicationResponseConstructorName
        binders := [⟨"before", d.stateType⟩, ⟨"res", response⟩] ++ extra } }
  { config with
    domainGeneration? := domain
    propertyObligations := { props with
      replyDeclarations := doc.replyLean
      responseStatusToNatExpr := "response.status.toCode.toNat"
      bodyRenderConfig := { props.bodyRenderConfig with
        responseType := reply
        responsePayloadExpr? := some payload } }
    server := { config.server with
      runtimePropertiesRefinementType := "∀ response, (" ++ encode ++
        " response).line.status = PddHttp.httpStatus response"
      domainResponseType := reply
      httpResponseType := "(Std.Http.Response (Option " ++ reply ++ "))"
      responsePayloadExpr? := some payload
      encodeResponseExpr := encode
      routeNotFoundResponseExpr := empty ++ " .notFound"
      failureResponseFromStatusExpr := empty } }

end PddHttpProfile
