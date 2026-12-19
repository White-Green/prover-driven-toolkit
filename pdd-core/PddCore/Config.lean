import PddCore.Project

namespace PddCore

inductive HistoryMode where
  | none
  | state
  | releases
deriving DecidableEq

/-- Source ownership for a conventional application. Paths are relative to
    the application, not the directory from which the toolkit was built. -/
structure Config where
  llm_generated : String := "LLMGenerated"
  spec : String := "Spec"
  history : HistoryMode := .state
  config : String := "Config"
  entrypoint : String := "Entrypoint"

def Config.policy (cfg : Config) (imports : List String)
    (grammars : List Lean.Name := []) : ProjectSourcePolicy :=
  let implementation := fun (dir : String) (role : ArtifactRole) =>
    let path := cfg.llm_generated ++ "/" ++ dir
    [ArtifactRoot.mk (path ++ "/") role, ⟨path ++ ".lean", role⟩]
  let stateRoots := if cfg.history == .none then [] else ["State"]
  { leanRoot := cfg.spec
    additionalLeanRoots := ([cfg.config, cfg.entrypoint, cfg.llm_generated] ++ stateRoots).map System.FilePath.mk
    artifactRoots := [
      ⟨cfg.spec ++ "/", .reviewedSpec⟩, ⟨"State/", .reviewedSpec⟩,
      ⟨cfg.config ++ "/", .reviewedSpec⟩, ⟨cfg.entrypoint ++ "/", .reviewedComposition⟩] ++
      implementation "Impl" .llmImplementation ++ implementation "Migration" .llmImplementation ++
      implementation "Proof" .llmProof
    reviewedSyntaxModules := grammars
    externalImports := [
      {role := .reviewedSpec, allowedPrefixes := imports},
      {role := .reviewedComposition, allowedPrefixes := imports},
      {role := .llmImplementation, allowedPrefixes := imports},
      {role := .llmProof, allowedPrefixes := imports},
      {role := .reviewedTooling, allowedPrefixes := []},
      {role := .reviewedTrustGrant, allowedPrefixes := []}] }

/-- Root all imports at the same modules that are rebuilt and audited.
    The entrypoint has a typed application value containing its certificate. -/
def Config.project (cfg : Config) (name : String) (policy : ProjectSourcePolicy)
    (entry : String) (declarations : List Lean.Name) : Project :=
  let path := fun (base leaf : String) => base ++ "/" ++ leaf ++ ".lean"
  let artifact := fun (file : String) =>
    let mod := leanModuleNameForPath file
    ({rootModule := mod, buildTarget := mod, trustZeroFile := file} : VerifiedArtifact)
  let entryFile := path cfg.entrypoint entry
  { name, sourcePolicy? := some policy, emitAssumptionReports := false
    stateHistoryOnly := cfg.history == .state, surfaceHistory := cfg.history == .releases
    core := {
      id := "core"
      verificationTargets := [
        { id := "spec", artifact := artifact (path cfg.spec "Spec"), scope := .nonLlm },
        { id := "application", artifact := artifact entryFile, assumptionCheck? := some {
            generatedFile := ".lake/pdd/Assumptions.lean"
            importModule := (leanModuleNameForPath entryFile).toName
            rules := [AssumptionRule.withLeanFoundations declarations]
            includeProjectDeclarations := true } }] } }

end PddCore
