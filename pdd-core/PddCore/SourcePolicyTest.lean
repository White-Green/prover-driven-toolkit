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

def run : IO UInt32 := do
  let importOk ← testImportParsing
  let syntaxOk ← testForbiddenSyntaxLexing
  let theoremAttributesOk ← testSafeTheoremAttributes
  let rolesOk ← testArtifactRoleDependencies
  let capabilitiesOk ← testRoleSyntaxCapabilities
  let externalDenialOk ← testExternalImportDenial
  let generationOk ← testApplicationGenerationMetadata
  let assumptionsOk ← testProjectAssumptionAggregation
  if importOk && syntaxOk && theoremAttributesOk && rolesOk && capabilitiesOk &&
      externalDenialOk && generationOk &&
      assumptionsOk then
    IO.println "pdd-core source policy tests passed"
    pure 0
  else
    pure 1

end PddCore.SourcePolicyTest

def main : IO UInt32 :=
  PddCore.SourcePolicyTest.run
