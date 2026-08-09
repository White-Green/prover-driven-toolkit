import PddCore.Basic
import PddCore.ApplicationGeneration
import PddCore.Program
import PddCore.ProjectSourcePolicy
import PddCore.Trust

namespace PddCore

inductive VerificationScope where
  | nonLlm
  | full
deriving DecidableEq, BEq, Repr

structure NamedCheck where
  name : String
  run : IO Bool
  scope : VerificationScope := .full

structure VerificationTarget where
  id : String
  artifact : VerifiedArtifact
  assumptionCheck? : Option AssumptionCheck := none
  scope : VerificationScope := .full

structure RuntimeEntrypoint where
  path : System.FilePath
  moduleName : String
  source : String

/--
Adapter-independent configuration for a generated Lean executable root.
HTTP, CLI, and future adapters all use the same import-and-dispatch shape.
-/
structure RuntimeEntrypointConfig where
  path : System.FilePath
  moduleName : String
  runtimeModule : String
  runFunction : String

def RuntimeEntrypointConfig.source
    (config : RuntimeEntrypointConfig)
    : String :=
  "import " ++ config.runtimeModule ++ "\n\n" ++
  "def main (args : List String) : IO UInt32 :=\n" ++
  "  " ++ config.runFunction ++ " args\n"

def RuntimeEntrypointConfig.entrypoint
    (config : RuntimeEntrypointConfig)
    : RuntimeEntrypoint :=
  { path := config.path
    moduleName := config.moduleName
    source := config.source }

structure RuntimeTarget where
  id : String
  description : String := ""
  buildTarget : String
  mainFile : String
  generatedEntrypoint? : Option RuntimeEntrypoint := none
  scope : VerificationScope := .full

def RuntimeTarget.generated
    (layout : ApplicationModuleLayout)
    (id buildTarget entrypointLeaf runtimeModule runFunction : String)
    (description : String := "")
    (scope : VerificationScope := .full) : RuntimeTarget :=
  let entrypoint : RuntimeEntrypointConfig :=
    { path := layout.filePath entrypointLeaf
      moduleName := layout.moduleName entrypointLeaf
      runtimeModule
      runFunction }
  { id
    description
    buildTarget
    mainFile := entrypoint.path.toString
    generatedEntrypoint? := some entrypoint.entrypoint
    scope }

/-- A domain or adapter package contributes files, checks, proofs, and launch targets. -/
structure Contribution where
  id : String
  initAction : IO Unit := pure ()
  generatedFiles : IO (List GeneratedFile) := pure []
  policyChecks : List NamedCheck := []
  verificationTargets : List VerificationTarget := []
  runtimeTargets : List RuntimeTarget := []
  applicationContracts : List ApplicationOperationContract := []
  specificationImports : List String := []
  contractImports : List String := []
  verifiedImports : List String := []
  verifiedBindings : List CertificateBindingRenderConfig := []

/-- Core owns composition; concrete adapter packages only construct contributions. -/
structure Project where
  name : String
  core : Contribution
  adapters : List Contribution := []
  applicationContract? : Option ApplicationContractRenderConfig := none
  applicationRoots? : Option ApplicationRootRenderConfig := none
  applicationCertificate? : Option ApplicationCertificateRenderConfig := none
  sourcePolicy? : Option ProjectSourcePolicy := none

def Project.contributions (project : Project) : List Contribution :=
  project.core :: project.adapters

def Project.verificationTargets (project : Project) : List VerificationTarget :=
  project.contributions.flatMap Contribution.verificationTargets

def Project.runtimeTargets (project : Project) : List RuntimeTarget :=
  project.contributions.flatMap Contribution.runtimeTargets

def Contribution.applicationImplementationFields
    (contribution : Contribution) : List ApplicationImplementationField :=
  contribution.applicationContracts.map ApplicationOperationContract.field

def Contribution.applicationPredicates
    (contribution : Contribution) : List ApplicationPredicate :=
  contribution.applicationContracts.flatMap
    ApplicationOperationContract.applicationPredicates

def Project.verifiedDeclarations (project : Project) : List Lean.Name :=
  let certificateDeclarations := project.applicationCertificate?.map
    ApplicationCertificateRenderConfig.verifiedDeclarations |>.getD []
  certificateDeclarations ++ project.contributions.flatMap fun contribution =>
    contribution.verifiedBindings.map CertificateBindingRenderConfig.verifiedDeclaration

def Project.materializeAssumptionCheck
    (project : Project) (check : AssumptionCheck) : AssumptionCheck :=
  if check.includeProjectDeclarations then
    let explicitlyConfigured := check.declarations
    let defaultDeclarations := project.verifiedDeclarations.filter fun declaration =>
      !(explicitlyConfigured.contains declaration)
    let defaultRules :=
      if defaultDeclarations.isEmpty then []
      else [AssumptionRule.withLeanFoundations defaultDeclarations]
    { check with
      rules := defaultRules ++ check.rules
      includeProjectDeclarations := false }
  else
    check

def Project.collectGeneratedFiles (project : Project) : IO (List GeneratedFile) := do
  let mut files : List GeneratedFile := []
  match project.applicationContract? with
  | none => pure ()
  | some base =>
      let fields := project.contributions.flatMap
        Contribution.applicationImplementationFields
      let predicates := project.contributions.flatMap
        Contribution.applicationPredicates
      files := files ++ [{ base with
        implementationFields := base.implementationFields ++ fields
        predicates := base.predicates ++ predicates }.file]
  match project.applicationCertificate? with
  | none => pure ()
  | some certificate =>
      files := files ++ certificate.files
  for contribution in project.contributions do
    files := files ++ (← contribution.generatedFiles)
    files := files ++ contribution.verifiedBindings.map
      CertificateBindingRenderConfig.file
  for target in project.runtimeTargets do
    match target.generatedEntrypoint? with
    | none => pure ()
    | some entrypoint =>
        files := files ++ [(entrypoint.path, entrypoint.source)]
  for target in project.verificationTargets do
    match target.assumptionCheck? with
    | none => pure ()
    | some check =>
        let effective := project.materializeAssumptionCheck check
        files := files ++ [(effective.generatedFile, effective.render)]
  match project.applicationRoots? with
  | none => pure ()
  | some roots =>
      let specifications := project.contributions.flatMap
        Contribution.specificationImports
      let contracts := project.contributions.flatMap Contribution.contractImports
      let certificateImports := project.applicationCertificate?.map
        ApplicationCertificateRenderConfig.verifiedImports |>.getD []
      let verified := certificateImports ++ project.contributions.flatMap fun contribution =>
        contribution.verifiedImports ++
          contribution.verifiedBindings.map CertificateBindingRenderConfig.moduleName
      files := files ++ roots.files specifications contracts verified
  pure files

def normalizedGeneratedPaths (files : List GeneratedFile) : List String :=
  files.map fun file => normalizePath file.fst

def VerificationTarget.validateAssumptionCheck (target : VerificationTarget) : IO Bool := do
  match target.assumptionCheck? with
  | none =>
      if target.scope == .full then
        IO.println s!"pdd configuration violation: full verification target `{target.id}` must declare an assumption check"
        pure false
      else
        pure true
  | some check =>
      let mut ok := true
      let generatedPath := normalizePath check.generatedFile
      if generatedPath.isEmpty then
        IO.println s!"pdd configuration violation: verification target `{target.id}` has an empty assumption-check path"
        ok := false
      if check.generatedFile.extension != some "lean" then
        IO.println s!"pdd configuration violation: verification target `{target.id}` assumption check must be a .lean file"
        ok := false
      if generatedPath == normalizePath (System.FilePath.mk target.artifact.trustZeroFile) then
        IO.println s!"pdd configuration violation: verification target `{target.id}` assumption check would overwrite its trust-zero root"
        ok := false
      if check.importModule == .anonymous then
        IO.println s!"pdd configuration violation: verification target `{target.id}` has an anonymous assumption-check import"
        ok := false
      if check.importModule.toString != target.artifact.rootModule then
        IO.println s!"pdd configuration violation: verification target `{target.id}` assumption check imports `{check.importModule}` instead of root module `{target.artifact.rootModule}`"
        ok := false
      if check.rules.isEmpty then
        IO.println s!"pdd configuration violation: verification target `{target.id}` has no assumption rules"
        ok := false
      let declarationNames := check.declarations.map Lean.Name.toString
      let declarationsUnique ←
        checkNoDuplicateStrings s!"assumption declarations for verification target `{target.id}`"
          declarationNames true
      ok := declarationsUnique && ok
      let mut ruleIndex := 0
      for rule in check.rules do
        ruleIndex := ruleIndex + 1
        if rule.declarations.isEmpty then
          IO.println s!"pdd configuration violation: assumption rule {ruleIndex} for verification target `{target.id}` has no declarations"
          ok := false
        for declaration in rule.declarations do
          if declaration == .anonymous then
            IO.println s!"pdd configuration violation: assumption rule {ruleIndex} for verification target `{target.id}` contains an anonymous declaration"
            ok := false
        let allowedNames := rule.allowedAxioms.map fun dependency => dependency.name.toString
        let allowedUnique ←
          checkNoDuplicateStrings
            s!"allowed axioms in assumption rule {ruleIndex} for verification target `{target.id}`"
            allowedNames true
        ok := allowedUnique && ok
        for dependency in rule.allowedAxioms do
          if dependency.name == .anonymous then
            IO.println s!"pdd configuration violation: assumption rule {ruleIndex} for verification target `{target.id}` contains an anonymous allowed axiom"
            ok := false
          if dependency.reason.trimAscii.toString.isEmpty then
            IO.println s!"pdd configuration violation: allowed axiom `{dependency.name}` for verification target `{target.id}` has no review reason"
            ok := false
      let mut reviewed : List TrustedAxiom := []
      for dependency in check.allowedAxioms do
        match reviewed.find? fun previous => previous.name == dependency.name with
        | none => reviewed := dependency :: reviewed
        | some previous =>
            if previous.reason != dependency.reason then
              IO.println s!"pdd configuration violation: allowed axiom `{dependency.name}` has inconsistent review reasons in verification target `{target.id}`"
              ok := false
      pure ok

def Project.validateStaticConfiguration (project : Project) : IO Bool := do
  let contributionIds := project.contributions.map Contribution.id
  let verificationIds := project.verificationTargets.map VerificationTarget.id
  let runtimeIds := project.runtimeTargets.map RuntimeTarget.id
  let contributionsOk ← checkNoDuplicateStrings "project contribution IDs" contributionIds true
  let verificationOk ← checkNoDuplicateStrings "verification target IDs" verificationIds true
  let runtimesOk ← checkNoDuplicateStrings "runtime target IDs" runtimeIds true
  let contributionFields := project.contributions.flatMap
    Contribution.applicationImplementationFields
  let contributionPredicates := project.contributions.flatMap
    Contribution.applicationPredicates
  let baseFields := project.applicationContract?.map
    ApplicationContractRenderConfig.implementationFields |>.getD []
  let basePredicates := project.applicationContract?.map
    ApplicationContractRenderConfig.predicates |>.getD []
  let fields := baseFields ++ contributionFields
  let predicates := basePredicates ++ contributionPredicates
  let fieldsOk ← checkNoDuplicateStrings "application implementation fields"
    (fields.map ApplicationImplementationField.name) true
  let predicatesOk ← checkNoDuplicateStrings "application predicates"
    (predicates.map ApplicationPredicate.name) true
  let obligationFieldsOk ← checkNoDuplicateStrings "application obligation fields"
    (predicates.map ApplicationPredicate.obligationField) true
  let specificationImports := project.contributions.flatMap
    Contribution.specificationImports
  let contractImports := project.contributions.flatMap Contribution.contractImports
  let verifiedImports := project.contributions.flatMap Contribution.verifiedImports
  let verifiedBindingModules := project.contributions.flatMap fun contribution =>
    contribution.verifiedBindings.map CertificateBindingRenderConfig.moduleName
  let specificationImportsOk ← checkNoDuplicateStrings
    "contributed specification imports" specificationImports true
  let contractImportsOk ← checkNoDuplicateStrings
    "contributed contract imports" contractImports true
  let verifiedImportsOk ← checkNoDuplicateStrings
    "contributed verified imports" (verifiedImports ++ verifiedBindingModules) true
  let verifiedDeclarationsOk ← checkNoDuplicateStrings
    "verified declaration names"
    (project.verifiedDeclarations.map Lean.Name.toString) true
  let contractPresenceOk :=
    if project.applicationContract?.isNone &&
        (!contributionFields.isEmpty || !contributionPredicates.isEmpty) then
      false
    else
      true
  if !contractPresenceOk then
    IO.println "pdd configuration violation: application contract contributions require an application contract root"
  let rootPresenceOk :=
    if project.applicationRoots?.isNone &&
        (!specificationImports.isEmpty || !contractImports.isEmpty ||
          !verifiedImports.isEmpty || !verifiedBindingModules.isEmpty) then
      false
    else
      true
  if !rootPresenceOk then
    IO.println "pdd configuration violation: contributed root imports require application root generation"
  let mut nonemptyOk := true
  for id in contributionIds ++ verificationIds ++ runtimeIds do
    if id.isEmpty then
      IO.println "pdd configuration violation: IDs must not be empty"
      nonemptyOk := false
  let mut assumptionsOk := true
  for target in project.verificationTargets do
    let effectiveTarget : VerificationTarget :=
      { target with
        assumptionCheck? := target.assumptionCheck?.map
          project.materializeAssumptionCheck }
    assumptionsOk := (← effectiveTarget.validateAssumptionCheck) && assumptionsOk
  let mut runtimeEntrypointsOk := true
  for target in project.runtimeTargets do
    match target.generatedEntrypoint? with
    | none => pure ()
    | some entrypoint =>
        if normalizePath entrypoint.path != normalizePath (System.FilePath.mk target.mainFile) then
          IO.println s!"pdd configuration violation: runtime target `{target.id}` main file does not match its generated entrypoint"
          runtimeEntrypointsOk := false
        if entrypoint.path.extension != some "lean" then
          IO.println s!"pdd configuration violation: runtime target `{target.id}` generated entrypoint must be a .lean file"
          runtimeEntrypointsOk := false
        if entrypoint.moduleName.isEmpty then
          IO.println s!"pdd configuration violation: runtime target `{target.id}` generated entrypoint has no module name"
          runtimeEntrypointsOk := false
  pure (contributionsOk && verificationOk && runtimesOk && fieldsOk &&
    predicatesOk && obligationFieldsOk && specificationImportsOk &&
    contractImportsOk && verifiedImportsOk && verifiedDeclarationsOk &&
    contractPresenceOk && rootPresenceOk && nonemptyOk && assumptionsOk &&
    runtimeEntrypointsOk)

def Project.validateGeneratedFiles (project : Project) (files : List GeneratedFile) : IO Bool := do
  let staticOk ← project.validateStaticConfiguration
  let generatedPaths := normalizedGeneratedPaths files
  let pathsOk ← checkNoDuplicateStrings "generated file paths" generatedPaths true
  let ownershipOk ←
    match project.sourcePolicy? with
    | none => pure true
    | some policy => do
        let (classifiedOk, classified) ← policy.classifyLeanFiles generatedPaths
        let mut generatedOnly := true
        for file in classified do
          if file.role != .generated then
            IO.println s!"pdd configuration violation: generated output `{file.path}` targets {file.role.label}"
            generatedOnly := false
        pure (classifiedOk && generatedOnly)
  pure (staticOk && pathsOk && ownershipOk)

def Project.init (project : Project) : IO Bool := do
  if !(← project.validateStaticConfiguration) then
    pure false
  else
    for contribution in project.contributions do
      contribution.initAction
    IO.println s!"pdd.init: project `{project.name}` is ready"
    pure true

def Project.writeGenerated (project : Project) : IO Bool := do
  let files ← project.collectGeneratedFiles
  if !(← project.validateGeneratedFiles files) then
    pure false
  else
    writeGeneratedFiles files
    pure true

def Project.checkGenerated (project : Project) : IO Bool := do
  let files ← project.collectGeneratedFiles
  if !(← project.validateGeneratedFiles files) then
    pure false
  else
    checkGeneratedFiles files

def runNamedCheck (owner : String) (check : NamedCheck) : IO Bool := do
  let ok ← check.run
  if !ok then
    IO.println s!"pdd.policy: `{owner}` check `{check.name}` failed"
  pure ok

def Project.checkPolicyWithGeneratedPaths
    (project : Project)
    (generatedPaths : List String)
    (includeLlm : Bool := true) : IO Bool := do
  let mut ok ← project.validateStaticConfiguration
  match project.sourcePolicy? with
  | none => pure ()
  | some sourcePolicy =>
      ok := (← sourcePolicy.check generatedPaths includeLlm) && ok
  for contribution in project.contributions do
    for check in contribution.policyChecks do
      if includeLlm || check.scope == .nonLlm then
        ok := (← runNamedCheck contribution.id check) && ok
  if ok then
    IO.println s!"pdd.policy: all contributions for `{project.name}` passed"
  pure ok

def Project.checkPolicy (project : Project) (includeLlm : Bool := true) : IO Bool := do
  let generated ← project.collectGeneratedFiles
  project.checkPolicyWithGeneratedPaths
    (normalizedGeneratedPaths generated) includeLlm

def VerificationTarget.run (target : VerificationTarget) : IO Bool := do
  let buildOk ← runLakeBuild target.artifact.buildTarget
  if !buildOk then
    pure false
  else
    let rootOk ← runLeanTrustZero target.artifact.trustZeroFile
    if !rootOk then
      pure false
    else
      match target.assumptionCheck? with
      | none => pure true
      | some check =>
          IO.println s!"pdd.trust: checking the declared external assumptions for `{target.id}`"
          runLeanTrustZero check.generatedFile.toString

def Project.check (project : Project) (includeLlm : Bool := true) : IO Bool := do
  let generated ← project.collectGeneratedFiles
  let generatedConfigurationOk ← project.validateGeneratedFiles generated
  let generatedOk ←
    if generatedConfigurationOk then
      -- Generated files are overwritten on every gate invocation by design.
      writeGeneratedFiles generated
      checkGeneratedFiles generated
    else
      pure false
  let policyOk ← project.checkPolicyWithGeneratedPaths
    (normalizedGeneratedPaths generated) includeLlm
  if !(generatedConfigurationOk && generatedOk && policyOk) then
    IO.println s!"pdd.check: project `{project.name}` stopped before Lean verification"
    pure false
  else
    let mut verifiedOk := true
    for target in project.verificationTargets do
      if includeLlm || target.scope == .nonLlm then
        verifiedOk := (← target.run) && verifiedOk
    if verifiedOk then
      let scope := if includeLlm then "full" else "non-LLM"
      IO.println s!"pdd.check: project `{project.name}` passed the {scope} gate"
    pure verifiedOk

def Project.runtimeTarget? (project : Project) (id : String) : Option RuntimeTarget :=
  project.runtimeTargets.find? fun target => target.id == id

def runRuntimeProcess (target : RuntimeTarget) (args : List String) : IO UInt32 := do
  let buildOk ← runLakeBuild target.buildTarget
  if !buildOk then
    pure 1
  else
    let lake ← lakeExecutable
    let child ← IO.Process.spawn {
      cmd := lake
      args := #["env", "lean", "--run", target.mainFile] ++ args.toArray
    }
    child.wait

def Project.runTarget (project : Project) (id : String) (args : List String) : IO UInt32 := do
  if !(← project.validateStaticConfiguration) then
    pure 1
  else
    match project.runtimeTarget? id with
    | none =>
        IO.eprintln s!"unknown runtime target `{id}`"
        let available := String.intercalate ", " (project.runtimeTargets.map RuntimeTarget.id)
        IO.eprintln s!"available runtime targets: {available}"
        pure 1
    | some target => do
        let includeLlm := target.scope == .full
        if !(← project.check includeLlm) then
          IO.eprintln s!"runtime target {id} was not started because verification failed"
          pure 1
        else
          runRuntimeProcess target args

end PddCore
