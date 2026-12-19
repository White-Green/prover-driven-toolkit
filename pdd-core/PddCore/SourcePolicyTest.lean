import PddCore.Project

namespace PddCore.SourcePolicyTest

open PddCore

def expect (label : String) (condition : Bool) : IO Bool := do
  if condition then
    pure true
  else
    IO.eprintln s!"source policy test failed: {label}"
    pure false

def testImportParsing : IO Bool := do
  match ← parseLeanSource "Test.lean" "import\n  Std\n" with
  | .error _ => expect "multiline import" false
  | .ok source => expect "multiline import" (source.imports = ["Std"])

def testForbiddenSyntaxLexing : IO Bool := do
  let harmless ← checkForbiddenSyntaxContent defaultForbiddenSyntaxSymbols
    "Harmless.lean"
    "import Std
-- IO axiom unsafe
/-- IO axiom unsafe custom_declaration -/
def text : String := \"IO axiom unsafe\"
"
    false
  let forbidden ← checkForbiddenSyntaxContent defaultForbiddenSyntaxSymbols
    "Forbidden.lean"
    "import Std\nprivate def hidden : Nat := 0\n"
    false
  let harmlessOk ← expect "comments and string literals are ignored" harmless
  let forbiddenOk ← expect "private modifier is rejected" (!forbidden)
  pure (harmlessOk && forbiddenOk)

def testSafeTheoremAttributes : IO Bool := do
  let accepted ← checkForbiddenSyntaxContent
    (forbiddenSyntaxForRole .llmProof)
    "Proof.lean"
    "@[simp] theorem accepted : True := by trivial\n"
    false
  let externRejected ← checkForbiddenSyntaxContent
    (forbiddenSyntaxForRole .llmProof)
    "Extern.lean"
    "@[extern \"forbidden_symbol\"] opaque forbidden : Nat\n"
    false
  let simpOk ← expect "proof theorem attributes are permitted" accepted
  let externOk ← expect "extern attributes remain forbidden" (!externRejected)
  pure (simpOk && externOk)

def testArtifactRoleDependencies : IO Bool := do
  let implementationToSpec ← expect "implementation may import specification"
    (ArtifactRole.llmImplementation.mayImportProjectRole .reviewedSpec)
  let implementationToTrust ← expect "implementation cannot import trust grants"
    (!ArtifactRole.llmImplementation.mayImportProjectRole .reviewedTrustGrant)
  let proofToImplementation ← expect "proof may import implementation"
    (ArtifactRole.llmProof.mayImportProjectRole .llmImplementation)
  let toolingToGenerated ← expect "tooling bootstrap cannot import generated output"
    (!ArtifactRole.reviewedTooling.mayImportProjectRole .generated)
  pure (implementationToSpec && implementationToTrust && proofToImplementation &&
    toolingToGenerated)

def testRoleSyntaxCapabilities : IO Bool := do
  let implementationAllowsThrow ← expect "implementation may use typed throw"
    (!(forbiddenSyntaxForRole .llmImplementation).contains "throw")
  let implementationRejectsIo ← expect "implementation cannot use IO"
    ((forbiddenSyntaxForRole .llmImplementation).contains "IO")
  let proofAllowsResourceOptions ← expect "proof may set resource options"
    (!(forbiddenSyntaxForRole .llmProof).contains "set_option")
  let proofRejectsUnsafe ← expect "proof cannot use unsafe"
    ((forbiddenSyntaxForRole .llmProof).contains "unsafe")
  pure (implementationAllowsThrow && implementationRejectsIo &&
    proofAllowsResourceOptions && proofRejectsUnsafe)

def testExternalImportDenial : IO Bool := do
  let policy : ExternalImportPolicy :=
    { role := .llmImplementation
      allowedPrefixes := ["PddCrypto", "PddPersistSQLite"]
      deniedPrefixes := ["PddCrypto.Trusted", "PddPersistSQLite.Trusted"] }
  let acceptsService ← expect "normal package service import is permitted"
    (policy.allows "PddCrypto.Service")
  let rejectsTrusted ← expect "trusted package namespace is denied"
    (!policy.allows "PddCrypto.Trusted")
  pure (acceptsService && rejectsTrusted)

def testApplicationGenerationMetadata : IO Bool := do
  let layout := ApplicationModuleLayout.forRoot "Example.App"
  let layoutPath ← expect "application layout derives generated path"
    ((layout.filePath "Verified").toString =
      "Example/App/Generated/Verified.lean")
  let contract : ApplicationOperationContract :=
    { field := { name := "run", typeExpr := "Request -> Response" }
      predicates := [
        { name := "RunSpec"
          obligationField := "runSpec"
          specification := "ReviewedRunSpec" }
      ] }
  let predicateOk ← expect "operation contract applies reviewed specification"
    (contract.applicationPredicates.map ApplicationPredicate.bodyExpr =
      ["ReviewedRunSpec impl.run"])
  let roots : ApplicationRootRenderConfig :=
    { layout, specificationImports := ["Example.Spec"] }
  let rootPaths := (roots.files ["Example.MoreSpec"]
    ["Example.Generated.Adapter"] ["Example.Trusted.Binding"]).map
      (fun file => file.fst.toString)
  let rootsOk ← expect "standard application roots are complete"
    (rootPaths = ["Example/App/Generated/SpecAll.lean",
      "Example/App/Generated/Contract.lean",
      "Example/App/Generated/Verified.lean"])
  pure (layoutPath && predicateOk && rootsOk)

def testProjectAssumptionAggregation : IO Bool := do
  let checkedBinding : CertificateBindingRenderConfig :=
    { path := "Generated/Checked.lean"
      moduleName := "Example.Generated.Checked"
      imports := ["Example.Proofs"]
      namespaceName := "Example"
      theoremName := "checked"
      statement := "True"
      certificateValue := "True.intro" }
  let trustedBinding : CertificateBindingRenderConfig :=
    { path := "Generated/Trusted.lean"
      moduleName := "Example.Generated.Trusted"
      imports := ["Example.Proofs"]
      namespaceName := "Example"
      theoremName := "trusted"
      statement := "True"
      certificateValue := "True.intro" }
  let project : Project :=
    { name := "test"
      core :=
        { id := "core"
          verifiedBindings := [checkedBinding, trustedBinding] } }
  let check : AssumptionCheck :=
    { generatedFile := "Generated/Assumptions.lean"
      importModule := `Example.Verified
      rules := [{ declarations := [`Example.trusted] }]
      includeProjectDeclarations := true }
  let effective := project.materializeAssumptionCheck check
  match effective.rules with
  | defaultRule :: overrideRule :: _ =>
      expect "project declarations are added without duplicating overrides"
        (defaultRule.declarations = [`Example.checked] &&
          overrideRule.declarations = [`Example.trusted] &&
          !effective.includeProjectDeclarations)
  | _ =>
      expect "project declaration and override rules exist" false

def testGeneratedPathOwnership : IO Bool := do
  let policy : ProjectSourcePolicy :=
    { leanRoot := "Example"
      artifactRoots := [
        { pathPrefix := "Example/Generated/", role := .generated },
        { pathPrefix := "Example/Spec/", role := .reviewedSpec }]
      externalImports := [] }
  let project : Project :=
    { name := "ownership", core := { id := "core" }, sourcePolicy? := some policy }
  let escaped ← project.validateGeneratedFiles
    [("Example/Generated/../Spec/Reviewed.lean", "def overwritten := 1")]
  let safe ← project.validateGeneratedFiles
    [("Example/Generated/New.lean", "def generated := 1")]
  let aliases ← validateGeneratedPaths
    [("Example/Generated/Same.lean", ""), ("Example\\Generated\\Same.lean", "")]
  let exact : ArtifactRoot := { pathPrefix := "Example.lean", role := .reviewedSpec }
  let result ← expect "only canonical owned destinations may be generated"
    (!escaped && safe && !aliases && !exact.matches "Example.lean.More.lean")
  -- The low-level batch writer must fail before any earlier valid write.
  let root := s!".lake/pdd-path-test-{← IO.monoNanosNow}"
  let first : System.FilePath := root ++ "/First.lean"
  let rejected ← try
      writeGeneratedFiles [(first, "must not be written"),
        (root ++ "/../Escape.lean", "invalid")]
      pure false
    catch _ => pure true
  let atomicValidation ← expect "invalid output rejects the entire batch before writes"
    (rejected && !(← first.pathExists))
  pure (result && atomicValidation)

def testTransitiveOwnership : IO Bool := do
  let spec : ClassifiedLeanFile :=
    { path := "Example/Spec/Main.lean", moduleName := "Example.Spec.Main", role := .reviewedSpec }
  let bridge : ClassifiedLeanFile :=
    { path := "Example/Generated/Bridge.lean", moduleName := "Example.Generated.Bridge", role := .generated }
  let implementation : ClassifiedLeanFile :=
    { path := "Example/Impl/Bad.lean", moduleName := "Example.Impl.Bad", role := .llmImplementation }
  let policy : ProjectSourcePolicy :=
    { leanRoot := "Example", artifactRoots := []
      externalImports := [
        { role := .reviewedSpec, allowedPrefixes := ["Std"] },
        { role := .llmImplementation, allowedPrefixes := ["PddPersistSQLite"]
          deniedPrefixes := ["PddPersistSQLite.Trusted"] }] }
  let specNode : SourceDependency := { file := spec, imports := [bridge.moduleName] }
  let invalidGraph : List SourceDependency := [specNode,
    { file := bridge, imports := [implementation.moduleName] },
    { file := implementation, imports := [] }]
  let invalid ← policy.checkDependencyImports invalidGraph specNode
  let validGraph : List SourceDependency := [specNode,
    { file := bridge, imports := ["Std"] }]
  let valid ← policy.checkDependencyImports validGraph specNode
  let unapprovedGraph : List SourceDependency := [specNode,
    { file := bridge, imports := ["Unapproved.Runtime"] }]
  let unapproved ← policy.checkDependencyImports unapprovedGraph specNode
  let implNode : SourceDependency := { file := implementation, imports := [bridge.moduleName] }
  let trustedGraph := [implNode,
    { file := bridge, imports := ["PddPersistSQLite.Trusted"] }]
  let trusted ← policy.checkDependencyImports trustedGraph implNode
  let aliasedGraph : List SourceDependency := [specNode,
    { file := bridge, imports := ["example.impl.bad"] },
    { file := implementation, imports := [] }]
  let aliased ← policy.checkDependencyImports aliasedGraph specNode
  let casing := !System.Platform.isWindows ||
    (!aliased && isLeanSourcePath "Example/Impl/Bad.LEAN")
  expect "generated bridges cannot grant another ownership role or denied import"
    (!invalid && valid && !trusted && !unapproved && casing)

def testVerificationCoverage : IO Bool := do
  let policy : ProjectSourcePolicy :=
    { leanRoot := "Example", artifactRoots := [], externalImports := [] }
  let empty : Project :=
    { name := "empty", core := { id := "core" }, sourcePolicy? := some policy }
  let emptyResult ← empty.check
  let contract : VerificationTarget :=
    { id := "contract", scope := .nonLlm
      artifact :=
        { rootModule := "Example.Contract", buildTarget := "ExampleContract"
          trustZeroFile := "Example/Contract.lean" } }
  let contractOnly := { empty with core := { id := "core", verificationTargets := [contract] } }
  let contractResult ← contractOnly.validateVerificationScope
  let full : VerificationTarget :=
    { id := "full"
      artifact :=
        { rootModule := "Example.Verified", buildTarget := "ExampleVerified"
          trustZeroFile := "Example/Verified.lean" }
      assumptionCheck? := some
        { generatedFile := "Example/Assumptions.lean", importModule := `Example.Verified
          rules := [{ declarations := [`Example.checked] }] } }
  let checked := { empty with core := { id := "core", verificationTargets := [full] } }
  let valid ← checked.validateVerificationScope
  let noPolicy ← ({ checked with sourcePolicy? := none }).validateVerificationScope
  let binding : CertificateBindingRenderConfig :=
    { path := "Example/Binding.lean", moduleName := "Example.Binding"
      imports := [], namespaceName := "Example", theoremName := "missing"
      statement := "True", certificateValue := "True.intro" }
  let uncovered := { checked with core := { checked.core with verifiedBindings := [binding] } }
  let missing ← uncovered.validateVerificationScope
  let coveredTarget := { full with
    assumptionCheck? := full.assumptionCheck?.map fun check =>
      { check with includeProjectDeclarations := true } }
  let covered := { uncovered with
    core := { uncovered.core with verificationTargets := [coveredTarget] } }
  let complete ← covered.validateVerificationScope
  expect "full gates require full targets, policy, and every generated certificate"
    (!emptyResult && !contractResult && valid && !noPolicy && !missing && complete)

def testVerificationRootOwnership : IO Bool := do
  let root := s!"PddVerificationRootTest{← IO.monoNanosNow}"
  let directory : System.FilePath := root
  IO.FS.createDirAll (directory / "Generated")
  IO.FS.createDirAll (directory / "Impl")
  try
    IO.FS.writeFile (directory / "Generated" / "Verified.lean")
      s!"import {root}.Impl.Main\n"
    IO.FS.writeFile (directory / "Impl" / "Main.lean") "def value := 1\n"
    let policy : ProjectSourcePolicy :=
      { leanRoot := directory
        artifactRoots := [
          { pathPrefix := root ++ "/Generated/", role := .generated },
          { pathPrefix := root ++ "/Impl/", role := .llmImplementation }]
        externalImports := [] }
    let verified := root ++ ".Generated.Verified"
    let valid ← policy.checkVerificationRoots [verified] []
    let outside ← policy.checkVerificationRoots ["Outside.Verified"] []
    let nonLlm ← policy.checkNonLlmRoots [verified]
    let singleOk ← expect "verification roots must be classified and non-LLM roots cannot reach LLM sources"
      (valid && !outside && !nonLlm)
    let split := { policy with
      leanRoot := directory / "Generated"
      additionalLeanRoots := [directory / "Impl"] }
    let splitValid ← split.checkVerificationRoots [verified, root ++ ".Impl.Main"] []
    let splitNonLlm ← split.checkNonLlmRoots [verified]
    let (overlap, _) ← ({ split with leanRoot := directory }).discoverLeanFiles
    let (repeated, _) ← ({ split with
      standaloneLeanFiles := [directory / "Impl" / "Main.lean"] }).discoverLeanFiles
    let (missing, _) ← ({ split with
      additionalLeanRoots := [directory / "Missing"] }).discoverLeanFiles
    let splitOk ← expect "split source roots share import checks and reject duplicate or missing sources"
      (splitValid && !splitNonLlm && !overlap && !repeated && !missing)
    pure (singleOk && splitOk)
  finally
    IO.FS.removeDirAll directory

def run : IO UInt32 := do
  let importOk ← testImportParsing
  let syntaxOk ← testForbiddenSyntaxLexing
  let theoremAttributesOk ← testSafeTheoremAttributes
  let rolesOk ← testArtifactRoleDependencies
  let capabilitiesOk ← testRoleSyntaxCapabilities
  let externalDenialOk ← testExternalImportDenial
  let generationOk ← testApplicationGenerationMetadata
  let assumptionsOk ← testProjectAssumptionAggregation
  let pathsOk ← testGeneratedPathOwnership
  let closureOk ← testTransitiveOwnership
  let coverageOk ← testVerificationCoverage
  let rootsOk ← testVerificationRootOwnership
  if importOk && syntaxOk && theoremAttributesOk && rolesOk && capabilitiesOk &&
      externalDenialOk && generationOk &&
      assumptionsOk && pathsOk && closureOk && coverageOk && rootsOk then
    IO.println "pdd-core source policy tests passed"
    pure 0
  else
    pure 1

end PddCore.SourcePolicyTest

def main : IO UInt32 :=
  PddCore.SourcePolicyTest.run
