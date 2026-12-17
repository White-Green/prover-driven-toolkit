import PddCore.Command
import PddHttpProfile.Project

open PddCore PddHttpProfile

namespace App.Tooling

def layout := ApplicationModuleLayout.forRoot "App"

def input : OpenApi.Model.ApplicationRequestRenderConfig where
  imports := ["App.Generated.EndpointId", "App.Spec"]
  namespaceName := "App.Generated"
  requestTypeName := "Input"
  endpointIdType := some "EndpointId"

def domain : OpenApiDomainGenerationConfig where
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
  fallbackSpecName := fun id => "App." ++ id ++ "Spec"

def http : OpenApiApplicationConfig where
  layout := layout
  sourcePath := "api/openapi.yaml"
  domainGeneration? := some domain
  propertyObligations := {
    imports := [layout.moduleName "EndpointSpec"]
    namespaceName := "App.Generated.Properties"
    bodyRenderConfig := { httpRequestType := "(Std.Http.Request (Option App.Generated.Input))"
                          responseType := "Std.Http.Status" }
    operationBindingConfig := { generatedNamespace := layout.generatedNamespace
                                httpRequestExpr := "httpReq", responseExpr := "response" }
    responseStatusToNatExpr := "response.toCode.toNat"
    runtimeFailureType := some "String" }
  server := {
    imports := [layout.moduleName "OpenApiPropertyObligations"]
    namespaceName := "App.Generated.HttpServer"
    openNamespaces := ["App.Generated.Properties"]
    openApiPropertiesNamespace := "App.Generated.Properties"
    runtimePropertiesRefinementType := "∀ status, (App.encode status).line.status = status"
    httpRequestBodyType := "(Option App.Generated.Input)"
    httpRequestType := "(Std.Http.Request (Option App.Generated.Input))"
    httpResponseType := "(Std.Http.Response (Option Std.Http.Status))"
    applicationRequestType := "App.Generated.Input"
    applicationRequestToHttpRequestBodyExpr := "some"
    domainResponseType := "Std.Http.Status"
    releaseType := "Empty"
    encodeResponseExpr := "App.encode"
    routeNotFoundResponseExpr := "App.encode .notFound"
    runtimeFailureType := "String"
    failureResponseFromStatusExpr := "App.encode"
    applicationFailureFromMessageExpr := "id"
    unexpectedFailureFromMessageExpr := "id"
    runtimeFailureMessageExpr := "id"
    effectType := "App.Op" }
  runtimeTargets := [RuntimeTarget.generated layout "http" "AppHttp" "HttpMain"
    (layout.moduleName "Verified") "App.serve"]

-- The policy also checks imports reached through the generated HTTP modules.
def httpImports := ["Std.Http", "Lean.Data.Json.FromToJson", "PddCore.Application",
  "PddCore.Runtime", "PddHttpProfile.Form", "PddHttpProfile.JsonServer", "PddHttpProfile.Proof"]

def policy : ProjectSourcePolicy where
  leanRoot := "App"
  artifactRoots := [
    { pathPrefix := "App/Spec.lean", role := .reviewedSpec },
    { pathPrefix := "App/Contract.lean", role := .reviewedSpec },
    { pathPrefix := "App/Tooling/", role := .reviewedTooling },
    { pathPrefix := "App/Generated/", role := .generated },
    { pathPrefix := "App/Impl.lean", role := .llmImplementation },
    { pathPrefix := "App/Proof.lean", role := .llmProof },
    { pathPrefix := "App/Service.lean", role := .reviewedComposition }]
  externalImports := [
    { role := .reviewedSpec, allowedPrefixes := httpImports },
    { role := .reviewedTrustGrant, allowedPrefixes := [] },
    { role := .reviewedComposition, allowedPrefixes := httpImports },
    { role := .llmImplementation, allowedPrefixes := httpImports },
    { role := .llmProof, allowedPrefixes := httpImports },
    { role := .reviewedTooling, allowedPrefixes := ["PddCore", "PddHttpProfile"] }]

def target (root : String) : VerifiedArtifact where
  rootModule := layout.moduleName root
  buildTarget := layout.moduleName root
  trustZeroFile := (layout.filePath root).toString

def project : Project where
  name := "http-app"
  sourcePolicy? := some policy
  applicationRoots? := some {
    layout
    specificationImports := [layout.moduleName "EndpointSpec"]
    contractImports := ["App.Contract"]
    verifiedImports := ["App.Service"] }
  core := {
    id := "core"
    verificationTargets := [
      { id := "contract", artifact := target "Contract", scope := .nonLlm },
      { id := "application", artifact := target "Verified", assumptionCheck? := some {
          generatedFile := layout.filePath "AssumptionCheck"
          importModule := `App.Generated.Verified
          rules := [AssumptionRule.withLeanFoundations [`App.accepted, `App.serve]] } }] }
  adapters := [http.adapterConfig.contribution]

end App.Tooling

def main (args : List String) : IO UInt32 :=
  PddCore.Command.dispatch App.Tooling.project args
