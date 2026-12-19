import PddHttpProfile.Include

def ambiguous : PddHttp.Config where
  openapi_spec := "tests/credentials-ambiguous.yaml"

/-- error: profile: ambiguous security alternatives for Bearer -/
#guard_msgs in
PddHttp.include_openapi_spec ambiguous []

def config : PddHttp.Config where
  openapi_spec := "tests/credentials.yaml"
  state := some Nat
  event := Nat

-- Omitting all generators must not disable the OpenAPI security requirement.
PddHttp.include_openapi_spec config []

open PddHttp.Generated Std.Http PddHttpProfile.Credential

def ctx : PddHttp.Context Nat := ⟨⟨0, 0, 0, .application, none⟩, []⟩
def status (code : Status) : Response Unit := {line := {status := code}, body := ()}

def input (credential : Presentation) : Input :=
  .profile {pddRequestHead := default, pddCredential := credential}

example : EndpointSpec (input (.present "access" (.bearer "approved"))) 7 (status .noContent) 7 ctx :=
  ⟨trivial, rfl⟩

-- Well-formed credentials can still be rejected by the application's policy.
example : ¬ EndpointSpec (input (.present "access" (.bearer "expired"))) 7 (status .noContent) 7 ctx :=
  fun h => by cases h.2

example : EndpointSpec (input .absent) 7 (status .unauthorized) 7 ctx :=
  ⟨⟨.inl rfl, rfl, rfl⟩, rfl⟩

def basic (credential : Presentation) : Input :=
  .basic {pddRequestHead := default, pddCredential := credential}

-- Even an unconstrained YAML formula cannot admit a missing or malformed
-- presentation on a required operation or publish effects on that denial.
example : ¬ EndpointSpec (basic .absent) 7 (status .noContent) 7 ctx := by
  intro h
  rcases h.1.1 with eq | eq <;> cases eq

example : ¬ EndpointSpec (basic .malformed) 7 (status .forbidden) 8 ctx :=
  fun h => by cases h.1.2.1

example : ¬ EndpointSpec (basic .absent) 7 (status .forbidden) 7 {ctx with events := [1]} :=
  fun h => by cases h.1.2.2

example : EndpointSpec (.maybe {pddRequestHead := default}) 7 (status .noContent) 7 ctx :=
  fun _ => rfl

example : EndpointSpec (.health {pddRequestHead := default}) 7 (status .noContent) 7 ctx := rfl

example (raw : Request String) (op req) (h : HttpServer.httpRequestFromStd raw = .ok (op, req)) :
    (req.body.map Input.credential).getD .absent =
      HttpServer.credentialPresentationFromHeaders op raw.line.headers :=
  decodedCredential raw op req h
