import PddHttpProfile.Include

def config : PddHttp.Config where
  openapi_spec := "tests/credentials-typed.yaml"
  state := some String
  invariant := fun (s : String) => s ≠ ""

PddHttp.include_openapi_spec config PddHttp.spec_recommended

open PddHttp.Generated Std.Http PddHttpProfile.Credential

def ctx : PddHttp.Context Empty := ⟨⟨0, 0, 0, .application, none⟩, []⟩
def read (credential : Presentation) : Input :=
  .read {pddRequestHead := default, pddCredential := credential}
def book : Response Properties.Reply :=
  {line := {status := .ok}, body := .readOk {title := "Lean"}}
def denied : Response Properties.Reply :=
  {line := {status := .unauthorized}, body := .readUnauthorized}

example : EndpointSpec (read (.present "access" (.bearer "approved"))) "Lean" book "Lean" ctx :=
  ⟨(by decide : "Lean" ≠ ""), (by decide : "Lean" ≠ ""), trivial, rfl, rfl, rfl, rfl⟩

example : EndpointSpec (read .absent) "Lean" denied "Lean" ctx :=
  ⟨(by decide : "Lean" ≠ ""), (by decide : "Lean" ≠ ""), ⟨.inl rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

example : ¬ EndpointSpec (read .malformed) "Lean" book "Lean" ctx := by
  intro h
  rcases h.2.2.1.1 with same | same <;> cases same

example : ¬ EndpointSpec (read (.present "access" (.bearer "expired"))) "Lean" book "Lean" ctx :=
  fun h => by cases h.2.2.2.2.2.2
