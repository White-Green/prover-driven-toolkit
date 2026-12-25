import PddCore.SourcePolicy

namespace PddCore

/-!
Project policy is expressed in terms of artifact ownership instead of
per-file declaration-name allowlists. Generated files are checked against
their deterministic producers and are transparent in the import dependency
graph: they cannot grant their consumers additional import authority.
-/

inductive ArtifactRole where
  | reviewedSpec
  | reviewedTrustGrant
  | reviewedComposition
  | reviewedTooling
  | generated
  | llmImplementation
  | llmProof
deriving DecidableEq, BEq

def ArtifactRole.label : ArtifactRole -> String
  | .reviewedSpec => "reviewed specification"
  | .reviewedTrustGrant => "reviewed trust grant"
  | .reviewedComposition => "reviewed composition"
  | .reviewedTooling => "reviewed tooling configuration"
  | .generated => "deterministically generated"
  | .llmImplementation => "LLM implementation"
  | .llmProof => "LLM proof"

def ArtifactRole.isLlmOwned : ArtifactRole -> Bool
  | .llmImplementation | .llmProof => true
  | _ => false

def ArtifactRole.mayImportProjectRole
    (source target : ArtifactRole) : Bool :=
  match source with
  | .reviewedSpec =>
      target == .reviewedSpec || target == .generated
  | .reviewedTrustGrant =>
      target == .reviewedSpec || target == .reviewedTrustGrant ||
        target == .generated || target == .llmImplementation ||
        target == .llmProof
  | .reviewedComposition =>
      target != .reviewedTooling && target != .reviewedTrustGrant
  | .reviewedTooling =>
      target == .reviewedTooling || target == .reviewedTrustGrant ||
        target == .reviewedComposition
  | .generated => true
  | .llmImplementation =>
      target == .reviewedSpec || target == .generated ||
        target == .llmImplementation
  | .llmProof =>
      target == .reviewedSpec || target == .reviewedComposition ||
        target == .generated || target == .llmImplementation ||
        target == .llmProof

structure ArtifactRoot where
  pathPrefix : String
  role : ArtifactRole

structure ExternalImportPolicy where
  role : ArtifactRole
  allowedPrefixes : List String
  deniedPrefixes : List String := []

structure ClassifiedLeanFile where
  path : String
  moduleName : String
  role : ArtifactRole

structure ProjectSourcePolicy where
  leanRoot : System.FilePath
  /-- Additional source directories share the same ownership and import checks. -/
  additionalLeanRoots : List System.FilePath := []
  standaloneLeanFiles : List System.FilePath := []
  artifactRoots : List ArtifactRoot
  externalImports : List ExternalImportPolicy
  /-- Explicitly reviewed, pinned package grammars, never application modules. -/
  reviewedSyntaxModules : List Lean.Name := []

def leanModuleNameForPath (path : String) : String :=
  let components := ((path.replace "\\" "/").replace "/" ".").splitOn "."
  String.intercalate "." components.dropLast

def ArtifactRoot.matches (root : ArtifactRoot) (path : String) : Bool :=
  let rootPath := pathIdentity root.pathPrefix
  let path := pathIdentity path
  if rootPath.endsWith "/" then
    rootPath.isPrefixOf path
  else if rootPath.endsWith ".lean" then
    rootPath == path
  else
    rootPath == path || (rootPath ++ "/").isPrefixOf path

def ProjectSourcePolicy.externalPolicy?
    (policy : ProjectSourcePolicy)
    (role : ArtifactRole) : Option ExternalImportPolicy :=
  policy.externalImports.find? fun candidate => candidate.role == role

def externalModuleMatches (modulePrefix moduleName : String) : Bool :=
  let modulePrefix := pathIdentity modulePrefix
  let moduleName := pathIdentity moduleName
  moduleName == modulePrefix || (modulePrefix ++ ".").isPrefixOf moduleName

def ExternalImportPolicy.allows
    (policy : ExternalImportPolicy) (moduleName : String) : Bool :=
  let permitted := policy.allowedPrefixes.any fun modulePrefix =>
    externalModuleMatches modulePrefix moduleName
  let denied := policy.deniedPrefixes.any fun modulePrefix =>
    externalModuleMatches modulePrefix moduleName
  permitted && !denied

def ProjectSourcePolicy.discoverLeanFiles
    (policy : ProjectSourcePolicy) : IO (Bool × List String) := do
  let mut ok := true
  let mut files : List String := []
  for root in policy.leanRoot :: policy.additionalLeanRoots do
    if !(← validateProjectPath root) then
      ok := false
    else if !(← root.isDir) then
      IO.println s!"policy violation: missing Lean source directory {root}"
      ok := false
    else
      files := files ++ (← collectLeanFiles root)
  for path in policy.standaloneLeanFiles do
    let normalized := normalizePath path
    if !(← path.pathExists) then
      IO.println s!"policy violation: missing standalone Lean file {normalized}"
      ok := false
    else if !isLeanSourcePath path then
      IO.println s!"pdd configuration violation: standalone source is not a Lean file {normalized}"
      ok := false
    else
      files := files ++ [normalized]
  let unique ← checkNoDuplicateStrings "discovered project Lean files" (files.map pathIdentity) true
  pure (ok && unique, files)

def ProjectSourcePolicy.classifyLeanFiles
    (policy : ProjectSourcePolicy)
    (paths : List String) : IO (Bool × List ClassifiedLeanFile) := do
  let rootPrefixes := policy.artifactRoots.map ArtifactRoot.pathPrefix
  let rootsUnique ← checkNoDuplicateStrings "artifact root prefixes"
    (rootPrefixes.map pathIdentity) true
  let mut ok := rootsUnique
  let mut files : List ClassifiedLeanFile := []
  for path in paths do
    if !(← validateProjectPath path) then
      ok := false
      continue
    let matchingRoots := policy.artifactRoots.filter fun root => root.matches path
    match matchingRoots with
    | [root] =>
        files := files ++ [{
          path
          moduleName := leanModuleNameForPath path
          role := root.role
        }]
    | [] =>
        IO.println s!"policy violation: Lean file has no artifact role {path}"
        ok := false
    | _ =>
        IO.println s!"policy violation: Lean file matches multiple artifact roots {path}"
        ok := false
  pure (ok, files)

def ProjectSourcePolicy.validateExternalPolicies
    (policy : ProjectSourcePolicy) : IO Bool := do
  let labels := policy.externalImports.map fun entry => entry.role.label
  let unique ← checkNoDuplicateStrings "external-import policy roles" labels true
  let mut ok := unique
  for role in [ArtifactRole.reviewedSpec, .reviewedTrustGrant,
      .reviewedComposition, .reviewedTooling, .llmImplementation,
      .llmProof] do
    if (policy.externalPolicy? role).isNone then
      IO.println s!"pdd configuration violation: missing external-import policy for {role.label}"
      ok := false
  for entry in policy.externalImports do
    let prefixesUnique ← checkNoDuplicateStrings
      s!"external-import prefixes for {entry.role.label}"
      entry.allowedPrefixes true
    ok := prefixesUnique && ok
    let deniedUnique ← checkNoDuplicateStrings
      s!"denied external-import prefixes for {entry.role.label}"
      entry.deniedPrefixes true
    ok := deniedUnique && ok
  pure ok

def forbiddenSyntaxForRole (role : ArtifactRole) : List String :=
  let permitted : List String :=
    match role with
    | .reviewedTooling | .reviewedComposition =>
        ["IO", "EIO", "BaseIO", "Task", "throw", "throwError"]
    | .llmImplementation => ["throw", "throwError"]
    | .llmProof => ["set_option"]
    | .generated => defaultForbiddenSyntaxSymbols
    | _ => []
  let forbidden := defaultForbiddenSyntaxSymbols.filter fun symbol => !(permitted.contains symbol)
  match role with
  | .llmImplementation | .llmProof => "PddHttp.include_openapi_spec" :: forbidden
  | _ => forbidden

def ProjectSourcePolicy.checkGeneratedClassification
    (_policy : ProjectSourcePolicy)
    (files : List ClassifiedLeanFile)
    (generatedPaths : List String) : IO Bool := do
  let expected := generatedPaths.map pathIdentity
  let expectedLean := expected.filter fun path => path.endsWith ".lean"
  let actual := files.filterMap fun file =>
    if file.role == .generated then some (pathIdentity file.path) else none
  let expectedUnique ← checkNoDuplicateStrings "generated Lean file paths" expectedLean true
  let actualUnique ← checkNoDuplicateStrings "discovered generated Lean files" actual true
  let mut ok := expectedUnique && actualUnique
  for path in actual do
    if !(expectedLean.contains path) then
      IO.println s!"policy violation: generated file has no deterministic producer {path}"
      ok := false
  for path in expectedLean do
    if !(actual.contains path) then
      IO.println s!"policy violation: deterministic generated file is missing or outside the generated role {path}"
      ok := false
  pure ok

structure SourceDependency where
  file : ClassifiedLeanFile
  imports : List String

def sameModule (left right : String) : Bool :=
  pathIdentity left == pathIdentity right

/-- Read only module headers. Non-LLM checks do not parse unfinished LLM
bodies; reaching such a module is already a non-LLM boundary violation. -/
def sourceDependencies (files : List ClassifiedLeanFile)
    (includeLlm : Bool := true) : IO (Bool × List SourceDependency) := do
  let mut ok := true
  let mut dependencies := []
  for file in files do
    if !includeLlm && file.role.isLlmOwned then
      dependencies := dependencies ++ [{ file, imports := [] }]
    else
      let content ← IO.FS.readFile file.path
      match ← parseLeanImports file.path content with
      | .error message =>
          IO.println s!"policy violation: {message}"
          ok := false
      | .ok imports => dependencies := dependencies ++ [{ file, imports }]
  pure (ok, dependencies)

/-- Traverse every project import, including generated intermediates. The
visited set also makes malformed cyclic graphs terminate before Lean builds. -/
def transitiveImports (dependencies : List SourceDependency)
    (imports : List String) : List String := Id.run do
  let mut pending := imports
  let mut visited := []
  for _ in [:dependencies.length + 1] do
    let current := pending.filter fun name => !(visited.any (sameModule name))
    visited := (visited ++ current).eraseDups
    pending := current.flatMap fun name =>
      (dependencies.find? fun node => sameModule node.file.moduleName name).map
        SourceDependency.imports |>.getD []
  return visited

def ProjectSourcePolicy.checkDependencyImports
    (policy : ProjectSourcePolicy)
    (dependencies : List SourceDependency)
    (node : SourceDependency) (archived : List String := []) : IO Bool := do
  if node.file.role == .generated then
    return true
  let mut ok := true
  let external := policy.externalPolicy? node.file.role
  let closure := transitiveImports dependencies node.imports
  for imported in closure do
    match dependencies.find? fun candidate => sameModule candidate.file.moduleName imported with
    | some dependency =>
        if !(node.file.role.mayImportProjectRole dependency.file.role) then
          IO.println s!"policy violation: {node.file.path} ({node.file.role.label}) transitively imports {dependency.file.path} ({dependency.file.role.label})"
          ok := false
    | none =>
        if !archived.contains imported && !(external.any (·.allows imported)) then
          IO.println s!"policy violation: {node.file.path} imports unapproved external module `{imported}`"
          ok := false
  pure ok

def ProjectSourcePolicy.checkFileImports
    (policy : ProjectSourcePolicy)
    (allFiles : List ClassifiedLeanFile)
    (file : ClassifiedLeanFile) : IO Bool := do
  let files := if allFiles.any (·.moduleName == file.moduleName) then
    allFiles else file :: allFiles
  let (parsed, dependencies) ← sourceDependencies files
  match dependencies.find? (·.file.moduleName == file.moduleName) with
  | none => pure false
  | some node => return (← policy.checkDependencyImports dependencies node) && parsed

/-- Every verification root must belong to the classified project. Non-LLM
roots additionally cannot reach implementation/proof modules, even through
deterministic generated files. -/
def ProjectSourcePolicy.checkVerificationRoots
    (policy : ProjectSourcePolicy) (roots nonLlmRoots : List String) : IO Bool := do
  let (discovered, paths) ← policy.discoverLeanFiles
  let (classified, files) ← policy.classifyLeanFiles paths
  let (parsed, dependencies) ← sourceDependencies files false
  let mut ok := discovered && classified && parsed
  for root in roots do
    if !(files.any fun file => sameModule file.moduleName root) then
      IO.println s!"policy violation: verification root `{root}` is not a classified project module"
      ok := false
  for root in nonLlmRoots do
    for imported in transitiveImports dependencies [root] do
      if let some file := files.find? (fun file => sameModule file.moduleName imported) then
        if file.role.isLlmOwned then
          IO.println s!"policy violation: non-LLM root `{root}` reaches {file.path} ({file.role.label})"
          ok := false
  pure ok

def ProjectSourcePolicy.checkNonLlmRoots
    (policy : ProjectSourcePolicy) (roots : List String) : IO Bool :=
  policy.checkVerificationRoots roots roots

def ProjectSourcePolicy.check
    (policy : ProjectSourcePolicy)
    (generatedPaths : List String)
    (includeLlm : Bool := true) : IO Bool := do
  let externalOk ← policy.validateExternalPolicies
  let (discoveryOk, paths) ← policy.discoverLeanFiles
  let (classificationOk, files) ← policy.classifyLeanFiles paths
  let mut grammarOk := true
  for moduleName in policy.reviewedSyntaxModules do
    if files.any (fun file => sameModule file.moduleName moduleName.toString) then
      IO.println s!"pdd configuration violation: parser grammar `{moduleName}` must come from a reviewed external package, not the application"
      grammarOk := false
  if !grammarOk then return false
  let generatedOk ← policy.checkGeneratedClassification files generatedPaths
  let (dependenciesOk, dependencies) ← sourceDependencies files includeLlm
  let selected := files.filter fun file => includeLlm || !file.role.isLlmOwned
  let mut contentOk := true
  for file in selected do
    if file.role != .generated then
      let reviewedTooling := file.role == .reviewedTooling
      let syntaxOk ← checkForbiddenSyntax (forbiddenSyntaxForRole file.role) file.path
        reviewedTooling reviewedTooling policy.reviewedSyntaxModules
      let importsOk ← match dependencies.find? (·.file.moduleName == file.moduleName) with
        | none => pure false
        | some node => policy.checkDependencyImports dependencies node
      contentOk := syntaxOk && importsOk && contentOk
  let ok := externalOk && discoveryOk && classificationOk && generatedOk &&
    dependenciesOk && contentOk
  if ok then
    let scope := if includeLlm then "all" else "non-LLM"
    IO.println s!"pdd.source-policy: {scope} project files have valid roles, imports, and syntax"
  pure ok

structure EditionSourceRequest where
  edition : String
  relationModule : String
  editable : List String
  historical : List String
deriving Lean.FromJson, Lean.ToJson

/-- Apply the reviewed ownership policy before compiling an edited implementation.
    Paths select the original artifact role; dependency edges keep the actual qualified
    names so importing an editable template cannot stand in for the candidate. -/
def ProjectSourcePolicy.checkEditionSources (policy : ProjectSourcePolicy)
    (request : EditionSourceRequest) : IO Bool := do
  let prefixDir := request.edition.replace "." "/" ++ "/"
  let paths ← collectLeanFiles (System.FilePath.mk (request.edition.replace "." "/"))
  let mut files := []
  for path in paths do
    unless path.startsWith prefixDir && (← validateProjectPath path) do return false
    let localPath := (path.drop prefixDir.length).toString
    let localModule := leanModuleNameForPath localPath
    let role ← if localModule == request.relationModule then pure ArtifactRole.generated else do
      let [owner] := policy.artifactRoots.filter (·.matches localPath)
        | throw <| IO.userError s!"no unique project artifact role for edition file {path}"
      pure owner.role
    if request.editable.any (fun m => localModule == m || localModule.startsWith (m ++ ".")) then
      unless role.isLlmOwned do
        throw <| IO.userError s!"editable edition path {path} has protected role {role.label}"
    files := { path, moduleName := leanModuleNameForPath path, role : ClassifiedLeanFile } :: files
  let (parsed, deps) ← sourceDependencies files
  unless parsed do return false
  for node in deps do
    unless node.file.role.isLlmOwned do continue
    unless ← checkForbiddenSyntax (forbiddenSyntaxForRole node.file.role) node.file.path
      false false policy.reviewedSyntaxModules do return false
    -- Checked historical modules are exact names, not namespace grants.
    let allowed := if node.file.role == .llmProof then request.historical else []
    unless ← policy.checkDependencyImports deps node allowed do return false
  return true

end PddCore
