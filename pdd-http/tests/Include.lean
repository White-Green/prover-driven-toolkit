import PddHttpProfile.Include

def config : PddHttp.Config where
  openapi_spec := "templates/http/api/openapi.yaml"

-- The syntax is available to the shared parser, but only reviewed code
-- can choose an OpenAPI document or a renderer.
run_cmd do
  let ordinary ← `(PddHttp.include_openapi_spec config PddHttp.spec_recommended)
  let staged ← `(PddHttp.include_openapi_spec config using profile [EndpointId])
  for command in [ordinary.raw, staged.raw] do
    for role in [PddCore.ArtifactRole.llmImplementation, .llmProof, .reviewedSpec] do
      let violations := PddCore.forbiddenSyntaxIn (PddCore.forbiddenSyntaxForRole role) #[command]
      unless violations.isEmpty == (role == .reviewedSpec) do
        throwError "unexpected OpenAPI command ownership"

/-- error: duplicate generator PddHttp.SpecGenerator.routing -/
#guard_msgs in
PddHttp.include_openapi_spec config [PddHttp.spec_routing, PddHttp.spec_routing]

PddHttp.include_openapi_spec config [PddHttp.spec_routing, PddHttp.spec_linearizability] where
  theorem increment (a : Nat) : a > 0 → a + 1 > 0
  theorem zero_lt_one : 0 < 1

open PddHttp.Generated

example : generators = [.routing, .linearizability] := rfl

def handle : HttpServer.RuntimeProgram
  | .health => .pure (.ok {response := .noContent})

theorem correct : Contract handle where
  endpoints := by
    intro i
    cases i
    exact ⟨.noContent, _, rfl, rfl, rfl, rfl⟩
  increment a _ := Nat.succ_pos a
  zero_lt_one := Nat.zero_lt_succ _

example (app : Application) : 0 < 1 := app.correct.zero_lt_one

example (app : Application) : api.Claim app.handle .linearizability :=
  (accepted app).programAccepted.required _ (List.Mem.tail _ (.head _))

namespace SharedHealth
open PddHttp PddHttp.History PddCore

/-- The same generated endpoint can count requests in a shared store. -/
inductive Op : Type → Type where
  | count : Op StatusSpec.Output

def output : StatusSpec.Output := .ok { response := .noContent }

abbrev model : Shared Input Nat Op where
  ops := {
    State := Nat
    Event := Empty
    step := fun _ op before out after events =>
      match op with
      | .count => out = output ∧ after = before + 1 ∧ events = [] }
  failed := fun _ {_} _ before after events =>
    (after = before ∨ after = before + 1) ∧ events = []
  current := 0
  previous := Fin.elim0
  initial := fun _ => True
  represents := Eq
  recover := fun _ => Eq
  action := fun _ before out after events =>
    out = output ∧ after = before + 1 ∧ events = []
  invariant := fun _ => True
  authorized := fun _ _ => True

def program : HttpServer.RuntimeProgram Op := fun _ => .call .count .pure

theorem live :
    model.Concurrent program ∧ CanServe model.ops model.failed (model.dispatch program) model.initial := by
  unfold Shared.Concurrent
  have actual : model.dispatch program = fun _ => EffectProgram.call Op.count .pure := by
    funext c
    simp [Shared.dispatch, Shared.archived, program]
  rw [actual]
  apply atomicLinearizable
  · exact ⟨0, trivial⟩
  · exact fun w _ => ⟨w, rfl⟩
  · exact fun _ w _ => ⟨output, w + 1, [], rfl, rfl, rfl⟩
  · exact fun _ _ _ _ h e => h.trans e
  · intro _ s w _ t _ h step
    cases h
    exact ⟨t, step, rfl⟩
  · intro _ s w t events h failed
    cases h
    rcases failed with ⟨rfl | applied, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨output, t, ⟨rfl, applied, rfl⟩, rfl⟩

def app : SharedApplication model where
  handle := program
  correct := {
    endpoints := by
      apply model.certify api generators program live.1 live.2
      · intro c _ _ _ _ step _
        cases h : c.input
        exact ⟨.noContent, _, step.1, rfl, rfl, rfl⟩
      · exact fun _ _ _ _ _ _ h => False.elim (h trivial)
      · exact fun _ _ _ => trivial
      · exact fun _ _ w h => ⟨⟨w, rfl⟩, fun _ e => h.trans e⟩
    increment := fun a _ => Nat.succ_pos a
    zero_lt_one := Nat.zero_lt_one }
  failureStatus := fun _ _ => .internalServerError
  failureAllowed := by intro endpoint _; cases endpoint; exact ⟨rfl, trivial⟩
  properties := ⟨{}⟩

example (h : StoreHandler model.storeProtocol String) :
    HttpServer.TransportCertificate (app.runtime h) ∧ model.Concurrent app.handle :=
  ⟨(sharedAccepted app h).1, app.correct.endpoints.required .linearizability (by decide)⟩

end SharedHealth
