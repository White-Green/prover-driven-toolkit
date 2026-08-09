import PddCore.Project
import PddHttpProfile.OpenApi
import PddHttpProfile.OpenApiModel

namespace PddHttpProfile

structure OpenApiDomainGenerationConfig where
  operationContractsPath : System.FilePath
  operationContracts : OpenApi.Model.OperationContractRenderConfig
  applicationRequestPath : System.FilePath
  applicationRequest : OpenApi.Model.ApplicationRequestRenderConfig
  endpointIdPath : System.FilePath
  endpointSpecPath : System.FilePath
  generatedNamespace : String
  endpointIdModule : String
  operationContractsModule : String
  endpointIdTypeName : String := "EndpointId"
  endpointSpecName : String := "EndpointSpec"
  domainRequestType : String
  /-- `DomainRequest -> EndpointId` projection for an operation-tagged request. -/
  requestEndpointExpr : String
  stateType : String
  domainOutputType : String
  /-- Optional `DomainOutput -> EndpointId` projection enforced by every branch. -/
  outputEndpointExpr : Option String := none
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
    (document : OpenApi.Model.Document) : String :=
  "import " ++ config.endpointIdModule ++ "\nimport " ++
    config.operationContractsModule ++ "\n\nnamespace " ++
    config.generatedNamespace ++ "\n\n" ++
    String.join (config.openNamespaces.map fun namespaceName =>
      "open " ++ namespaceName ++ "\n") ++
    (if config.openNamespaces.isEmpty then "" else "\n") ++
    "def " ++ config.endpointSpecName ++ "\n  : " ++
    config.domainRequestType ++ " ->\n    " ++ config.stateType ++
    " ->\n    " ++ config.domainOutputType ++ " ->\n    Prop\n" ++
    "  | req, before, out =>\n      match " ++
      config.requestEndpointExpr ++ " req with\n" ++
    String.join (document.operations.map fun operation =>
      let constructor :=
        OpenApi.leanEndpointConstructorName operation.operationId
      let operationSpec :=
        config.endpointSpecFor operation ++ " req before out"
      let branchSpec :=
        match config.outputEndpointExpr with
        | none => operationSpec
        | some projection =>
            "(" ++ projection ++ ") out = ." ++ constructor ++
              " ∧\n      " ++ operationSpec
      "      | ." ++ constructor ++ " => " ++ branchSpec ++ "\n") ++
    "\nend " ++ config.generatedNamespace ++ "\n"

def OpenApiDomainGenerationConfig.generatedFiles
    (config : OpenApiDomainGenerationConfig)
    (sourceName : String)
    (document : OpenApi.Model.Document) : Except String (List PddCore.GeneratedFile) := do
  let contracts ← OpenApi.Model.operationContractsLean
    sourceName config.operationContracts document
  let request ← OpenApi.Model.applicationRequestLean
    sourceName config.applicationRequest document
  pure [
    (config.endpointIdPath, config.endpointIdLean document),
    (config.operationContractsPath, contracts),
    (config.applicationRequestPath, request),
    (config.endpointSpecPath, config.endpointSpecLean document)
  ]

structure OpenApiAdapterConfig where
  id : String := "http"
  sourceName : String
  sourcePath : System.FilePath
  fallbackSource : String := ""
  generatedDirectory : System.FilePath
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

def OpenApiAdapterConfig.generatedFiles
    (config : OpenApiAdapterConfig)
    : IO (List PddCore.GeneratedFile) := do
  let doc ← config.readDocument
  match (do
      let properties ←
        OpenApi.Model.openApiPropertyObligationsLean
          config.sourceName config.propertyObligations doc
      let server ←
        OpenApi.Model.openApiHttpServerLean config.sourceName config.server doc
      let domain ←
        match config.domainGeneration? with
        | none => pure []
        | some domain => domain.generatedFiles config.sourceName doc
      let extra ← config.extraGeneratedFiles doc
      pure ([
        (config.propertyObligationsPath, properties),
        (config.serverPath, server)
      ] ++ domain ++ extra)) with
  | .ok files => pure files
  | .error message =>
      IO.eprintln message
      throw <| IO.userError
        s!"OpenAPI adapter {config.id} cannot generate all requested artifacts"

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

end PddHttpProfile
