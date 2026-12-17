import PddCore.Trust
import PddCore.SourcePolicy

namespace PddCore.TrustAuditTest

def check (declaration : Lean.Name) (allowed : List TrustedAxiom := []) : AssumptionCheck :=
  { generatedFile := ".lake/UnusedAssumptions.lean"
    importModule := `PddCoreTestFixtures.TrustAuditFixture
    rules := [{ declarations := [declaration], allowedAxioms := allowed }] }

def run : IO UInt32 := do
  let guard : System.FilePath := ".lake/pdd-trust-audit-initializer-guard"
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile guard "initializers must not execute during the audit"
  try
    -- Match the normal gate, where the pinned standard parser was already loaded.
    let syntaxOk ← checkForbiddenSyntaxContent defaultForbiddenSyntaxSymbols
      "Safe.lean" "theorem safe : True := by trivial" false
    let clean := check `PddCoreTestFixtures.TrustAuditClean.validCertificate
    let valid ← { clean with importModule := `PddCoreTestFixtures.TrustAuditClean }.audit
    let hole := check `PddCoreTestFixtures.TrustAuditClean.usesBootstrapHole
    let invalidFoundation ← { hole with importModule := `PddCoreTestFixtures.TrustAuditClean }.audit
    let grantHole := check `PddCoreTestFixtures.TrustAuditClean.usesBootstrapHole [
      { name := `sorryAx, reason := "a project cannot extend the foundation" }]
    let forbiddenGrant ← { grantHole with importModule := `PddCoreTestFixtures.TrustAuditClean }.audit
    let unusedAxiom ← (check `PddCoreTestFixtures.TrustAuditFixture.validCertificate).audit
    let invalid ← (check `PddCoreTestFixtures.TrustAuditFixture.invalidCertificate).audit
    let missing := check `PddCoreTestFixtures.TrustAuditClean.missing
    let unknown ← { missing with importModule := `PddCoreTestFixtures.TrustAuditClean }.audit
    let explicitlyAllowed ← (check `PddCoreTestFixtures.TrustAuditFixture.invalidCertificate [
      { name := `PddCoreTestFixtures.TrustAuditFixture.unexpected, reason := "test fixture" }]).audit
    let invalidAllowance ← (check `PddCoreTestFixtures.TrustAuditFixture.validCertificate [
      { name := `PddCoreTestFixtures.TrustAuditFixture.validCertificate, reason := "not an axiom" }]).audit
    if syntaxOk && valid && !unusedAxiom && !invalid && !invalidFoundation && !forbiddenGrant &&
        !unknown && !explicitlyAllowed && !invalidAllowance then
      IO.println "pdd-core fixed axiom audit regressions passed"
      return (0 : UInt32)
    IO.eprintln "fixed axiom audit regression failed"
    return (1 : UInt32)
  finally
    IO.FS.removeFile guard

end PddCore.TrustAuditTest

def main : IO UInt32 := PddCore.TrustAuditTest.run

