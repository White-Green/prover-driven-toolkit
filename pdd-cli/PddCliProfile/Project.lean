import PddCore.Project

namespace PddCliProfile

structure OneShotAdapterConfig where
  id : String := "cli"
  policyChecks : List PddCore.NamedCheck := []
  verificationTargets : List PddCore.VerificationTarget := []
  runtimeTargets : List PddCore.RuntimeTarget
  applicationContracts : List PddCore.ApplicationOperationContract := []
  specificationImports : List String := []
  contractImports : List String := []
  verifiedImports : List String := []
  verifiedBindings : List PddCore.CertificateBindingRenderConfig := []

def OneShotAdapterConfig.contribution
    (config : OneShotAdapterConfig)
    : PddCore.Contribution :=
  { id := config.id
    policyChecks := config.policyChecks
    verificationTargets := config.verificationTargets
    runtimeTargets := config.runtimeTargets
    applicationContracts := config.applicationContracts
    specificationImports := config.specificationImports
    contractImports := config.contractImports
    verifiedImports := config.verifiedImports
    verifiedBindings := config.verifiedBindings }

end PddCliProfile
