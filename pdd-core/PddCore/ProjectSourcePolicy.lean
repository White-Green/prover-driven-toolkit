import PddCore.SourcePolicy

namespace PddCore

/-!
Project policy is expressed in terms of artifact ownership instead of
per-file declaration-name allowlists. Generated files are checked against
their deterministic producers. Import facets and fixed certificate types form
the actual ownership boundary; token-level syntax restrictions are only an
early lint for accidental use and are not a capability system.
-/

inductive ArtifactRole where
  | reviewedSpec
  | reviewedTrustGrant
  | reviewedComposition
  | reviewedTooling
  | generated
  | llmImplementation
  | llmProof
deriving DecidableEq, BEq, Repr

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
deriving Repr

structure ExternalImportPolicy where
  role : ArtifactRole
  allowedPrefixes : List String
  deniedPrefixes : List String := []
deriving Repr

structure ClassifiedLeanFile where
  path : String
  moduleName : String
  role : ArtifactRole
deriving Repr

structure ProjectSourcePolicy where
  leanRoot : System.FilePath
  standaloneLeanFiles : List System.FilePath := []
  artifactRoots : List ArtifactRoot
  externalImports : List ExternalImportPolicy

def leanModuleNameForPath (path : String) : String :=
  let components := ((path.replace "\\" "/").replace "/" ".").splitOn "."
  String.intercalate "." components.dropLast

def ArtifactRoot.matches (root : ArtifactRoot) (path : String) : Bool :=
  root.pathPrefix == path || root.pathPrefix.isPrefixOf path

def ProjectSourcePolicy.externalPolicy?
    (policy : ProjectSourcePolicy)
    (role : ArtifactRole) : Option ExternalImportPolicy :=
  policy.externalImports.find? fun candidate => candidate.role == role

def externalModuleMatches (modulePrefix moduleName : String) : Bool :=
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
  let discovered ← collectLeanFiles policy.leanRoot
  let mut ok := true
  let mut files := discovered
  for path in policy.standaloneLeanFiles do
    let normalized := normalizePath path
    if !(← path.pathExists) then
      IO.println s!"policy violation: missing standalone Lean file {normalized}"
      ok := false
    else if path.extension != some "lean" then
      IO.println s!"pdd configuration violation: standalone source is not a Lean file {normalized}"
      ok := false
    else
      files := files ++ [normalized]
  let unique ← checkNoDuplicateStrings "discovered project Lean files" files true
  pure (ok && unique, files)

def ProjectSourcePolicy.classifyLeanFiles
    (policy : ProjectSourcePolicy)
    (paths : List String) : IO (Bool × List ClassifiedLeanFile) := do
  let rootPrefixes := policy.artifactRoots.map ArtifactRoot.pathPrefix
  let rootsUnique ← checkNoDuplicateStrings "artifact root prefixes" rootPrefixes true
  let mut ok := rootsUnique
  let mut files : List ClassifiedLeanFile := []
  for path in paths do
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
  defaultForbiddenSyntaxSymbols.filter fun symbol => !(permitted.contains symbol)

def ProjectSourcePolicy.checkGeneratedClassification
    (_policy : ProjectSourcePolicy)
    (files : List ClassifiedLeanFile)
    (generatedPaths : List String) : IO Bool := do
  let expected := generatedPaths.map fun path => normalizePath (System.FilePath.mk path)
  let expectedLean := expected.filter fun path => path.endsWith ".lean"
  let actual := files.filterMap fun file =>
    if file.role == .generated then some file.path else none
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

def ProjectSourcePolicy.checkFileImports
    (policy : ProjectSourcePolicy)
    (allFiles : List ClassifiedLeanFile)
    (file : ClassifiedLeanFile) : IO Bool := do
  if file.role == .generated then
    pure true
  else
    let content ← IO.FS.readFile file.path
    match ← parseLeanSource file.path content with
    | .error message =>
        IO.println s!"policy violation: {message}"
        pure false
    | .ok source =>
        let mut ok := true
        let external := policy.externalPolicy? file.role
        for imported in source.imports do
          match allFiles.find? fun candidate => candidate.moduleName == imported with
          | some dependency =>
              if !(file.role.mayImportProjectRole dependency.role) then
                IO.println s!"policy violation: {file.path} ({file.role.label}) imports {dependency.path} ({dependency.role.label})"
                ok := false
          | none =>
              let allowed := external.any fun entry =>
                entry.allows imported
              if !allowed then
                IO.println s!"policy violation: {file.path} imports unapproved external module `{imported}`"
                ok := false
        pure ok

def ProjectSourcePolicy.check
    (policy : ProjectSourcePolicy)
    (generatedPaths : List String)
    (includeLlm : Bool := true) : IO Bool := do
  let externalOk ← policy.validateExternalPolicies
  let (discoveryOk, paths) ← policy.discoverLeanFiles
  let (classificationOk, files) ← policy.classifyLeanFiles paths
  let generatedOk ← policy.checkGeneratedClassification files generatedPaths
  let selected := files.filter fun file => includeLlm || !file.role.isLlmOwned
  let mut contentOk := true
  for file in selected do
    if file.role != .generated then
      let syntaxOk ← checkForbiddenSyntax (forbiddenSyntaxForRole file.role) file.path
      let importsOk ← policy.checkFileImports files file
      contentOk := syntaxOk && importsOk && contentOk
  let ok := externalOk && discoveryOk && classificationOk && generatedOk && contentOk
  if ok then
    let scope := if includeLlm then "all" else "non-LLM"
    IO.println s!"pdd.source-policy: {scope} project files have valid roles, imports, and syntax"
  pure ok

end PddCore
