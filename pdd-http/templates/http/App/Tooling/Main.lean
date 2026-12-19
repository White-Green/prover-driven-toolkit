import PddCore.Command
import PddHttpProfile.Project

open PddCore PddHttpProfile

namespace App.Tooling

def layout := ApplicationModuleLayout.forRoot "App"

def http : OpenApiApplicationConfig :=
  { OpenApiApplicationConfig.statusOnly "App" "App.Spec" with
    runtimeTargets := [RuntimeTarget.generated layout "http" "AppHttp" "HttpMain"
      (layout.moduleName "Verified") "App.serve"] }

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
