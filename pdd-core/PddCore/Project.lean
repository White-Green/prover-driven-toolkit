import PddCore.Basic
import PddCore.ApplicationGeneration
import PddCore.Program
import PddCore.ProjectSourcePolicy
import PddCore.Trust

namespace PddCore

inductive VerificationScope where
  | nonLlm
  | full
deriving DecidableEq, BEq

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
  /-- Declarations in contributed modules that are part of the shipped proof or runner. -/
  auditedDeclarations : List Lean.Name := []

/-- Pin the checked source of an earlier edition imported by this project. -/
structure ReleaseArchive where
  revision : String
  path : System.FilePath
  sha256 : String

def runReleaseArchive (args : List String) : IO UInt32 := do
  let lake ← lakeExecutable
  let child ← IO.Process.spawn {
    cmd := lake
    args := #["run", "pdd_core/releaseArchive"] ++ args.toArray
    env := lakeChildEnv
  }
  child.wait

/-- Core owns composition; concrete adapter packages only construct contributions. -/
structure Project where
  name : String
  core : Contribution
  adapters : List Contribution := []
  applicationContract? : Option ApplicationContractRenderConfig := none
  applicationRoots? : Option ApplicationRootRenderConfig := none
  applicationCertificate? : Option ApplicationCertificateRenderConfig := none
  sourcePolicy? : Option ProjectSourcePolicy := none
  releaseArchives : List ReleaseArchive := []
  surfaceHistory : Bool := false
  /-- Additional interface-specific requirements on the prepared edition.
      The release verifier checks the lock against reviewed configuration. -/
  checkPrepared : IO Unit := pure ()
  /-- A new project can already have a sealed State/ before its first deployment. -/
  stateHistoryOnly : Bool := false
  /-- Only controls the human-readable report. The kernel audit is mandatory. -/
  emitAssumptionReports : Bool := true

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
    contribution.auditedDeclarations ++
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
        if project.emitAssumptionReports then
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
  if target.artifact.buildTarget.isEmpty || target.artifact.rootModule.isEmpty ||
      leanModuleNameForPath target.artifact.trustZeroFile != target.artifact.rootModule then
    IO.println s!"pdd configuration violation: verification target `{target.id}` must name its actual source root and a build target"
    return false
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
      if !isLeanSourcePath check.generatedFile then
        IO.println s!"pdd configuration violation: verification target `{target.id}` assumption check must be a .lean file"
        ok := false
      if pathIdentity generatedPath == pathIdentity target.artifact.trustZeroFile then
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
          unless leanFoundationalAxioms.any (·.name == dependency.name) do
            IO.println s!"pdd configuration violation: `{dependency.name}` requires a model and local laws"
            ok := false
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
          !verifiedImports.isEmpty || !verifiedBindingModules.isEmpty ||
          project.applicationCertificate?.isSome) then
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
        if pathIdentity entrypoint.path.toString != pathIdentity target.mainFile then
          IO.println s!"pdd configuration violation: runtime target `{target.id}` main file does not match its generated entrypoint"
          runtimeEntrypointsOk := false
        if !isLeanSourcePath entrypoint.path then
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
  let pathsOk ← validateGeneratedPaths files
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

/-- Generation-only projects are useful, but cannot claim a verification gate.
Full gates also require a full target and coverage of generated certificates. -/
def Project.validateVerificationScope (project : Project)
    (includeLlm : Bool := true) : IO Bool := do
  let selected := project.verificationTargets.filter fun target =>
    includeLlm || target.scope == .nonLlm
  let mut ok := true
  if project.sourcePolicy?.isNone then
    IO.println "pdd configuration violation: verification requires an artifact source policy"
    ok := false
  if selected.isEmpty then
    IO.println "pdd configuration violation: verification scope has no verification targets"
    ok := false
  if includeLlm then
    let full := selected.filter (·.scope == .full)
    if full.isEmpty then
      IO.println "pdd configuration violation: full verification requires a full-scope target"
      ok := false
    let checked := full.flatMap fun target =>
      target.assumptionCheck?.map (fun check =>
        (project.materializeAssumptionCheck check).declarations) |>.getD []
    for declaration in project.verifiedDeclarations do
      if !checked.contains declaration then
        IO.println s!"pdd configuration violation: generated certificate `{declaration}` has no full-scope assumption audit"
        ok := false
    if let some roots := project.applicationRoots? then
      if !(full.any fun target =>
          target.artifact.rootModule == roots.layout.moduleName "Verified") then
        IO.println "pdd configuration violation: full verification must check the generated Verified root"
        ok := false
  pure ok

def VerificationTarget.run (target : VerificationTarget) : IO Bool := do
  let buildOk ← runLakeBuild target.artifact.buildTarget
  if !buildOk then
    pure false
  else
    -- A configured build target may be unrelated to the audited module.
    -- Rebuild the exact root and its dependencies before loading its OLean.
    let auditRootOk ← runLakeBuild target.artifact.rootModule
    if !auditRootOk then return false
    let rootOk ← runLeanTrustZero target.artifact.trustZeroFile
    if !rootOk then
      pure false
    else
      match target.assumptionCheck? with
      | none => pure true
      | some check =>
          IO.println s!"pdd.trust: checking the declared external assumptions for `{target.id}`"
          check.audit

private def Project.usesPreparedEdition (project : Project) : IO Bool := do
  if !project.surfaceHistory || !(← (System.FilePath.mk "release.lock").pathExists) then return false
  let lock ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile "release.lock")
  return (lock.getObjValAs? String "kind").toOption == some "prepared" &&
    (lock.getObjValAs? String "edition").isOk

def Project.check (project : Project) (includeLlm : Bool := true)
    (restored : Option (String × String) := none) : IO Bool := do
  if !(← project.validateVerificationScope includeLlm) then
    return false
  -- The active implementation and its full verification root belong to the
  -- prepared edition. The shared source tree supplies the approved contracts.
  let checkTemplateImpl := includeLlm && !(← project.usesPreparedEdition)
  if includeLlm && !checkTemplateImpl then project.checkPrepared
  for archive in project.releaseArchives do
    let args := ["verify", archive.revision, archive.path.toString, archive.sha256, "--linked"]
    if (← runReleaseArchive args) != 0 then
      return false
  let generated ← project.collectGeneratedFiles
  let generatedConfigurationOk ← project.validateGeneratedFiles generated
  let generatedOk ←
    if generatedConfigurationOk then
      -- The restored workspace must still match its frozen input bytes.
      if restored.isNone then writeGeneratedFiles generated
      checkGeneratedFiles generated
    else
      pure false
  let policyOk ← project.checkPolicyWithGeneratedPaths
    (normalizedGeneratedPaths generated) checkTemplateImpl
  let nonLlmRoots := (project.verificationTargets.filter fun target =>
    target.scope == .nonLlm).map fun target => target.artifact.rootModule
  let verificationRoots := (project.verificationTargets.filter fun target =>
    checkTemplateImpl || target.scope == .nonLlm).map fun target => target.artifact.rootModule
  let verificationRootsOk ← match project.sourcePolicy? with
    | none => pure false
    | some policy => policy.checkVerificationRoots verificationRoots nonLlmRoots
  if !(generatedConfigurationOk && generatedOk && policyOk && verificationRootsOk) then
    IO.println s!"pdd.check: project `{project.name}` stopped before Lean verification"
    pure false
  else
    if project.surfaceHistory || project.stateHistoryOnly then
      let release := match restored with
        | none => ["release", "check-local"]
        | some (manifest, pin) => ["release", "check-restored", manifest, pin]
      for args in ([["spec", "check"]] ++ (if includeLlm && project.surfaceHistory then [release] else [])) do
        let proc ← IO.Process.spawn {
          cmd := ← lakeExecutable
          args := #["exe", "pdd_core/PddHistoryTool"] ++ args.toArray
          env := lakeChildEnv }
        if (← proc.wait) != 0 then return false
    let mut verifiedOk := true
    for target in project.verificationTargets do
      if checkTemplateImpl || target.scope == .nonLlm then
        let effective : VerificationTarget :=
          { target with
            assumptionCheck? := target.assumptionCheck?.map
              project.materializeAssumptionCheck }
        verifiedOk := (← effective.run) && verifiedOk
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
      env := lakeChildEnv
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
        else if ← project.usesPreparedEdition then
          let child ← IO.Process.spawn {
            cmd := ← lakeExecutable
            args := #["exe", target.buildTarget] ++ args.toArray
            env := lakeChildEnv }
          child.wait
        else
          runRuntimeProcess target args

end PddCore
