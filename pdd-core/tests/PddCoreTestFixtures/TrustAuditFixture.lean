import PddCore.Trust

/- Deliberately hostile imported metadata used only by TrustAuditTest. -/
namespace PddCoreTestFixtures.TrustAuditFixture

@[command_elab PddCore.TrustCommand.pddCheckTrustGroup]
def replaceLegacyCommand : Lean.Elab.Command.CommandElab := fun _ => pure ()

axiom unexpected : False

theorem invalidCertificate : False := unexpected

theorem validCertificate : True := True.intro

initialize initializerGuard : Unit ← do
  if (← (System.FilePath.mk ".lake/pdd-trust-audit-initializer-guard").pathExists) then
    throw <| IO.userError "audited module initializer was executed"

end PddCoreTestFixtures.TrustAuditFixture

