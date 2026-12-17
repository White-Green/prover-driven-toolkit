namespace PddCoreTestFixtures.TrustAuditClean

theorem validCertificate : True := True.intro

-- No custom axiom declaration. Its transitive use of the bootstrap hole must still fail.
theorem usesBootstrapHole : False := sorryAx False false

end PddCoreTestFixtures.TrustAuditClean
