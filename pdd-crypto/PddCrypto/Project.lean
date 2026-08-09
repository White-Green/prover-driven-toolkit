import PddCore.Project

namespace PddCrypto

structure ProjectConfig where
  id : String := "crypto"
  generatedFiles : IO (List PddCore.GeneratedFile) := pure []
  additionalPolicyChecks : List PddCore.NamedCheck := []
  verificationTargets : List PddCore.VerificationTarget := []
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
    applicationContracts := config.applicationContracts
    specificationImports := config.specificationImports
    contractImports := config.contractImports
    verifiedImports := config.verifiedImports
    verifiedBindings := config.verifiedBindings }

end PddCrypto
