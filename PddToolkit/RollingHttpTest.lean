import PddToolkit.Deployment
import PddHttpProfile.Include

namespace RolloutExample

def config : PddHttp.Config where
  openapi_spec := "pdd-http/tests/credentials-typed.yaml"
  state := some String
  invariant := fun (s : String) => s ≠ ""

PddHttp.include_openapi_spec config PddHttp.spec_recommended where
  theorem extra : ∀ req, program req = program req

open PddHttp.Generated

variable {deployment : PddHttp.Rollout.DeploymentCheck} {rules : deployment.Rules}
  {Effect : Type → Type} (app : RollingApplication deployment rules Effect)

example (h : PddCore.FallibleEffectHandler Effect String) :
    List String → IO UInt32 := PddHttp.EntryPoint.runRolling app h

example (h : PddCore.FallibleEffectHandler Effect String) :
    deployment.scenario.plan.Checked := (rollingAccepted app h).2.2.2

example : HEq (deployment.scenario.plan.service .current) (serviceOf app.handle) :=
  app.correct.endpoints.endpoint

example : deployment.Preserves (serviceOf app.handle) :=
  app.correct.preserves

example : ∀ req, app.handle req = app.handle req := app.correct.extra

example : deployment.scenario.plan.Migrates deployment.scenario.job deployment.scenario.key := by
  obtain ⟨_, _, _, proof⟩ := deployment.verified
  exact proof.migrates

example : deployment.scenario.plan.Coexists deployment.scenario.old deployment.scenario.revision
    deployment.scenario.previous deployment.scenario.translate deployment.scenario.handoff
    deployment.scenario.admission := by
  obtain ⟨_, _, _, proof⟩ := deployment.verified
  exact proof.coexists

end RolloutExample
