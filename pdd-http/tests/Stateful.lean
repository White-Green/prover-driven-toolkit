import PddHttpProfile.Include

def config : PddHttp.Config where
  openapi_spec := "tests/state.yaml"
  state := some Nat
  event := Nat

PddHttp.include_openapi_spec config PddHttp.spec_recommended
open PddHttp.Generated

example : Surface = Nat := rfl

def invocation : PddCore.InvocationMeta := ⟨1, 2, 3, .application, none⟩
def add : Input := .add {pddRequestHead := default, amount := 2}
def reply : Std.Http.Response Unit := {line := {status := .noContent}, body := ()}

example : EndpointSpec add 7 reply 9 ⟨invocation, [9]⟩ := ⟨rfl, rfl, rfl, rfl⟩
example : ¬EndpointSpec add 7 reply 7 ⟨invocation, [7]⟩ := fun h => by cases h.2.2.1
example : ¬EndpointSpec add 7 reply 9 ⟨invocation, []⟩ := fun h => by cases h.2.2.2

example {Op} {m : PddHttp.Shared Input Surface Op} (app : SharedApplication m) :
    m.Concurrent app.handle ∧ PddHttp.Transition.Refines EndpointSpec api m :=
  accepted app

namespace Counter
open PddCore PddHttp PddHttp.History

inductive Store : Type → Type where
  | execute (request : Input) : Store StatusSpec.Output

def change (input : Input) (s : Nat) : Nat × List Nat :=
  match input with
  | .add p => let n := s + p.amount.toNat; (n, [n])
  | .health _ => (s, [])

def success : StatusSpec.Output := .ok {response := .noContent}

def action (i : Input) (s : Nat) (reply : StatusSpec.Output) (t : Nat) (es : List Nat) : Prop :=
  reply = success ∧ t = (change i s).1 ∧ es = (change i s).2

abbrev model : Shared Input Surface Store where
  ops := {
    State := Nat
    Event := Nat
    step := fun _ op => match op with | .execute i => action i }
  failed := fun _ {_} op s t es => match op with
    | .execute i => (s = t ∧ es = []) ∨ action i s success t es
  current := 0
  previous := Fin.elim0
  initial := fun _ => True
  represents := Eq
  recover := fun _ => Eq
  action := fun c => action c.input
  invariant := fun _ => True
  authorized := fun _ _ => True

def program : HttpServer.RuntimeProgram Store := fun i => .call (.execute i) .pure

theorem transitions : Transition.Refines EndpointSpec api model := by
  refine ⟨rfl, ?_⟩
  rintro ⟨metaData, i⟩ s out t events ⟨rfl, rfl, rfl⟩ _
  cases i with
  | add p => exact ⟨.noContent, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | health p => exact ⟨.noContent, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem live :
    model.Concurrent program ∧
    CanServe model.ops model.failed (model.dispatch program) model.initial := by
  unfold Shared.Concurrent
  have actual : model.dispatch program =
      (fun c => EffectProgram.call (Store.execute c.input) .pure) := by
    funext c
    simp [Shared.dispatch, Shared.archived, program]
  rw [actual]
  apply atomicLinearizable
  · exact ⟨0, trivial⟩
  · exact fun w _ => ⟨w, rfl⟩
  · exact fun _ _ _ => ⟨success, _, _, rfl, rfl, rfl⟩
  · exact fun _ _ _ _ h e => h.trans e
  · exact fun _ _ _ _ t _ h step => by cases h; exact ⟨t, step, rfl⟩
  · intro _ _ _ t _ h failure
    cases h
    rcases failure with ⟨rfl, rfl⟩ | committed
    · exact .inl ⟨rfl, rfl⟩
    exact .inr ⟨success, t, committed, rfl⟩

def app : SharedApplication model where
  handle := program
  correct := {
    serial := live.1
    transitions := transitions
    endpoints := model.certify api generators program live.1 live.2
      (Transition.outputs EndpointSpec rfl transitions)
      (fun _ _ _ _ _ _ denied => False.elim (denied trivial))
      (fun _ _ _ => trivial)
      (fun _ _ w h => ⟨⟨w, rfl⟩, fun _ e => h.trans e⟩) }
  failureStatus := fun _ _ => .internalServerError
  failureAllowed := by intro e _; cases e <;> exact ⟨rfl, trivial⟩
  properties := ⟨{}⟩

example : app.service.handle = program := rfl
example : app.service.step = PddHttp.Transition.step EndpointSpec api := rfl

end Counter
