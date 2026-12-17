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
  "import " ++ config.endpointIdModule ++ "\nimport " ++
    config.operationContractsModule ++ "\n\nnamespace " ++
    config.generatedNamespace ++ "\n\n" ++
    String.join (config.openNamespaces.map fun namespaceName =>
      "open " ++ namespaceName ++ "\n") ++
    (if config.openNamespaces.isEmpty then "" else "\n") ++
    "def " ++ config.endpointSpecName ++ "\n  : " ++
    config.domainRequest.namespaceName ++ "." ++ config.domainRequest.requestTypeName ++
    " ->\n    " ++ config.stateType ++
    " ->\n    " ++ config.domainOutputType ++ " ->\n    Prop\n" ++
    String.join (document.operations.map fun operation =>
      let constructor :=
        OpenApi.leanEndpointConstructorName operation.operationId
      let payload := if nullary.contains operation.operationId then "" else " payload"
      let operationSpec :=
        config.endpointSpecFor operation ++ payload ++ " before out"
      let branchSpec :=
        match config.outputEndpointExpr with
        | none => operationSpec
        | some projection =>
            "(" ++ projection ++ ") out = ." ++ constructor ++
              " ∧\n      " ++ operationSpec
      "  | ." ++ constructor ++ payload ++ ", before, out => " ++ branchSpec ++ "\n") ++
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

def OpenApiAdapterConfig.generatedFiles
    (config : OpenApiAdapterConfig)
    : IO (List PddCore.GeneratedFile) := do
  let doc ← config.readDocument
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

end PddHttpProfile
