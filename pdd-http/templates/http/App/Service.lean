import App.Proof

namespace App

open Generated Generated.HttpServer

def handler : PddCore.FallibleEffectHandler Op String where
  run op := nomatch op

def failureStatus (_ : EndpointId) (_ : String) : Std.Http.Status :=
  .internalServerError

theorem failureAllowed : Properties.RuntimeFailureResponsePolicy failureStatus := by
  intro endpoint failure
  cases endpoint
  exact ⟨rfl, trivial⟩

theorem accepted : RawHttpAcceptance Contract handler handle failureStatus failureAllowed where
  transport := transportCertificate _
  programAccepted := correct
  runtimeRefinesProperties := by intro status; rfl
  properties := ⟨{}⟩

def serve :=
  runServe (Runtime.ofEffectProgram handler handle failureStatus failureAllowed)

end App
