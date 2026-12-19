import PddHttpProfile.Include

def config : PddHttp.Config where
  openapi_spec := "tests/typed.yaml"

PddHttp.include_openapi_spec config PddHttp.spec_recommended
open PddHttp.Generated

def book : Properties.Reply := .readOk {title := "Lean"}
def title : Properties.Reply := .titleOk "Lean"
def read : Input := .read {pddRequestHead := default}
def readTitle : Input := .title {pddRequestHead := default}

example : api.endpoint read () book := ⟨_, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
example : EndpointSpec readTitle () {line := {status := .ok}, body := title} :=
  ⟨rfl, rfl, .inl rfl⟩
example : api.endpoint readTitle () .titleNoContent := ⟨_, rfl, rfl, rfl, rfl, .inr rfl⟩
example : ¬api.endpoint read () title := by
  rintro ⟨_, _, _, _, h, _⟩
  cases h
example : ¬api.endpoint read () (.readOk {title := "Other"}) := by
  rintro ⟨_, _, _, _, _, _, h, _⟩
  exact (by decide : "Other" ≠ "Lean") h
example : ¬EndpointSpec read () {line := {status := .notFound}, body := book} :=
  fun h => by cases h.1

#guard (api.encode read {response := book}).toOption.map (·.body) ==
  some "{\"title\":\"Lean\"}".toUTF8
#guard (api.encode readTitle {response := title}).toOption.map (·.body) == some "Lean".toUTF8
#guard (api.encode readTitle {response := .titleNoContent}).toOption.map (·.body) ==
  some ByteArray.empty
