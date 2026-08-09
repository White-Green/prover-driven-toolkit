import PddCore.Project
import PddPersist.Upgrade

namespace PddPersist

structure ProjectConfig where
  id : String
  generatedFiles : IO (List PddCore.GeneratedFile) := pure []
  additionalPolicyChecks : List PddCore.NamedCheck := []
  verificationTargets : List PddCore.VerificationTarget := []
  runtimeTargets : List PddCore.RuntimeTarget := []
  applicationContracts : List PddCore.ApplicationOperationContract := []
  specificationImports : List String := []
  contractImports : List String := []
  verifiedImports : List String := []
  verifiedBindings : List PddCore.CertificateBindingRenderConfig := []

def ProjectConfig.contribution (config : ProjectConfig) : PddCore.Contribution :=
  { id := config.id
    generatedFiles := config.generatedFiles
    policyChecks := config.additionalPolicyChecks
    verificationTargets := config.verificationTargets
    runtimeTargets := config.runtimeTargets
    applicationContracts := config.applicationContracts
    specificationImports := config.specificationImports
    contractImports := config.contractImports
    verifiedImports := config.verifiedImports
    verifiedBindings := config.verifiedBindings }

end PddPersist
