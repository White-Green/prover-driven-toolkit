import PddHttpProfile.Include

def config : PddHttp.Config where
  openapi_spec := "tests/credentials.yaml"

PddHttp.include_openapi_spec config PddHttp.spec_recommended

open PddHttp.Generated Std.Http PddHttpProfile.Credential

def presented (path : String) (pairs : List (String × String)) : Option Presentation := do
  let headers := Headers.ofList <| pairs.map fun (n, v) =>
    (Header.Name.ofString! n, Header.Value.ofString! v)
  let request : Request String := {
    line := {method := .get, uri := .parse! path, version := .v11, headers}
    body := "" }
  let (_, decoded) ← (HttpServer.httpRequestFromStd request).toOption
  return (← decoded.body).credential

#guard presented "/profile" [] == some .absent
#guard presented "/profile" [("Authorization", "Bearer approved")] ==
  some (.present "access" (.bearer "approved"))
#guard presented "/profile" [("Cookie", "sid=active")] ==
  some (.present "session" (.cookie "sid" "active"))
#guard presented "/profile" [("Cookie", "sid=active"), ("Authorization", "Bearer approved")] ==
  some .malformed
#guard presented "/profile" [("Authorization", "Basic YTpi")] == some .malformed
#guard presented "/basic" [("Authorization", "Basic YTpi")] ==
  some (.present "login" (.basic "a" "b"))
#guard presented "/basic" [("Authorization", "Bearer approved")] == some .malformed
#guard presented "/maybe" [("Authorization", "Bearer approved")] ==
  some (.present "access" (.bearer "approved"))
#guard presented "/health" [("Authorization", "Bearer approved")] == some .absent

example : ¬ EndpointSpec (.basic {}) () .noContent := by
  intro h
  rcases h.1.1 with eq | eq <;> cases eq

example : EndpointSpec (.basic {pddCredential := .malformed}) () .forbidden :=
  ⟨⟨.inr rfl, trivial⟩, trivial⟩

example : EndpointSpec (.maybe {}) () .noContent := fun _ => rfl
example : EndpointSpec .health () .noContent := rfl

-- Even without an explicit surface declaration, a shared application
-- cannot perform a write and disguise it as a missing-credential denial.
example {Surface : Type} {Op : Type → Type}
    {model : PddHttp.Shared Input Surface Op}
    {program : HttpServer.RuntimeProgram Op} (h : SharedContract model program)
    (c : PddHttp.Call Input) (which : c.input = .basic {})
    (current : model.archived c.context.release = none)
    {s out t events} (step : model.action c s out t events) :
    t = s ∧ events = [] := by
  obtain ⟨_, _, valid⟩ := h.credentials c s out t events step current (by rw [which]; trivial)
  rw [which] at valid
  exact valid.2
