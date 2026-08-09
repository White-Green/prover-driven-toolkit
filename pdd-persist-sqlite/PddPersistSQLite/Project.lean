import PddPersist.Project

namespace PddPersistSQLite

/-- SQLite-backed persistence contribution with pdd-persist ownership checks. -/
structure ProjectConfig where
  id : String := "persistence-sqlite"
  additionalPolicyChecks : List PddCore.NamedCheck := []
  verificationTargets : List PddCore.VerificationTarget := []
  runtimeTargets : List PddCore.RuntimeTarget := []
  applicationContracts : List PddCore.ApplicationOperationContract := []
  specificationImports : List String := []
  contractImports : List String := []
  verifiedImports : List String := []
  verifiedBindings : List PddCore.CertificateBindingRenderConfig := []

def ProjectConfig.contribution (config : ProjectConfig) : PddCore.Contribution :=
  ({ id := config.id
     additionalPolicyChecks := config.additionalPolicyChecks
     verificationTargets := config.verificationTargets
     runtimeTargets := config.runtimeTargets
     applicationContracts := config.applicationContracts
     specificationImports := config.specificationImports
     contractImports := config.contractImports
     verifiedImports := config.verifiedImports
     verifiedBindings := config.verifiedBindings } :
    PddPersist.ProjectConfig).contribution

end PddPersistSQLite
