import PddHttpProfile.Include

def config : PddHttp.Config where
  openapi_spec := "tests/state.yaml"
  state := some Nat
  invariant := fun (s : Nat) => 0 < s
  event := Nat

PddHttp.include_openapi_spec config PddHttp.spec_recommended
open PddHttp.Generated

example : Surface = Nat := rfl

def invocation : PddCore.InvocationMeta := ⟨1, 2, 3, .application, none⟩
def add : Input := .add {pddRequestHead := default, amount := 2}
def reply : Std.Http.Response Unit := {line := {status := .noContent}, body := ()}

example : EndpointSpec add 7 reply 9 ⟨invocation, [9]⟩ := ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl, rfl, rfl⟩
example : ¬EndpointSpec add 7 reply 7 ⟨invocation, [7]⟩ := fun h => by cases h.2.2.2.2.1
example : ¬EndpointSpec add 7 reply 9 ⟨invocation, []⟩ := fun h => by cases h.2.2.2.2.2

example : ¬EndpointSpec add 0 reply 2 ⟨invocation, [2]⟩ := fun h => Nat.lt_irrefl 0 h.1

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
  0 < s ∧ reply = success ∧ t = (change i s).1 ∧ es = (change i s).2

theorem positive (i : Input) (s : Nat) (h : 0 < s) : 0 < (change i s).1 := by
  cases i with
  | add p => exact Nat.add_pos_left h _
  | health _ => exact h

abbrev model : Shared Input Surface Store where
  ops := {
    State := Nat
    Event := Nat
    step := fun _ op => match op with | .execute i => action i }
  failed := fun _ {_} op s t es => match op with
    | .execute i => (s = t ∧ es = []) ∨ action i s success t es
  current := 0
  previous := Fin.elim0
  initial := surfaceInvariant
  represents := fun s w => s = w ∧ 0 < s
  recover := fun _ => Eq
  action := fun c => action c.input
  invariant := surfaceInvariant
  authorized := fun _ _ => True

def program : HttpServer.RuntimeProgram Store := fun i => .call (.execute i) .pure

theorem transitions : Transition.Refines EndpointSpec api model := by
  refine ⟨rfl, ?_⟩
  rintro ⟨metaData, i⟩ s out t events ⟨hs, rfl, rfl, rfl⟩ _
  have ht := positive i s hs
  cases i with
  | add p => exact ⟨.noContent, _, rfl, rfl, rfl, rfl, hs, ht, rfl, rfl, rfl, rfl⟩
  | health p => exact ⟨.noContent, _, rfl, rfl, rfl, rfl, hs, ht, rfl, rfl, rfl, rfl⟩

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
  · exact ⟨1, Nat.zero_lt_one⟩
  · exact fun w h => ⟨w, rfl, h⟩
  · exact fun _ _ h => ⟨success, _, _, h, rfl, rfl, rfl⟩
  · exact fun _ _ _ _ h e => ⟨h.1.trans e, h.2⟩
  · rintro c s _ _ t _ ⟨rfl, hs⟩ step
    exact ⟨t, step, rfl, step.2.2.1.symm ▸ positive c.input s hs⟩
  · rintro c s _ t _ ⟨rfl, hs⟩ failure
    rcases failure with ⟨rfl, rfl⟩ | committed
    · exact .inl ⟨⟨rfl, hs⟩, rfl⟩
    exact .inr ⟨success, t, committed, rfl, committed.2.2.1.symm ▸ positive c.input s hs⟩

def app : SharedApplication model where
  handle := program
  correct := {
    serial := live.1
    reviewedInvariant := rfl
    transitions := transitions
    endpoints := model.certify api generators program live.1 live.2
      (Transition.outputs EndpointSpec rfl transitions)
      (fun _ _ _ _ _ _ denied => False.elim (denied trivial))
      (fun _ _ h => h.2)
      (fun _ _ w h => ⟨⟨w, rfl⟩, fun _ e => ⟨h.1.trans e, h.2⟩⟩) }
  failureStatus := fun _ _ => .internalServerError
  failureAllowed := by intro e _; cases e <;> exact ⟨rfl, trivial⟩
  properties := ⟨{}⟩

example : app.service.handle = program := rfl
example : app.service.step = PddHttp.Transition.step EndpointSpec api := rfl

example : app.service.invariant = surfaceInvariant := rfl

-- A weaker model cannot supply the certificate, even with the same program.
example : ¬ SharedContract { model with invariant := fun _ => True } program := by
  intro h
  have bad : surfaceInvariant 0 := (congrFun h.reviewedInvariant 0).mp trivial
  exact Nat.lt_irrefl 0 bad

example (h : StoreHandler model.storeProtocol String) : List String → IO UInt32 :=
  PddHttp.EntryPoint.runShared app h

example : model.StartsAt model.storeProtocol 1 1 :=
  ⟨rfl, Nat.zero_lt_one, rfl, Nat.zero_lt_one⟩

example : ¬model.StartsAt model.storeProtocol 0 0 := by
  intro start
  exact Nat.lt_irrefl 0 start.initial

-- Keeping the operation type while changing any one of the adapter laws
-- must not let a certificate for another physical model reach the server.
example (_raw : FallibleEffectHandler Store String)
    (_step : StoreHandler { model.storeProtocol with
      ops := { model.ops with step := fun _ _ _ _ _ _ => False } } String)
    (_failed : StoreHandler { model.storeProtocol with failed := fun _ {_} _ _ _ _ => False } String)
    (_recovery : StoreHandler { model.storeProtocol with recover := fun _ _ _ => False } String) :
    True := by
  fail_if_success have _ := PddHttp.EntryPoint.runShared app _raw
  fail_if_success have _ := PddHttp.EntryPoint.runShared app _step
  fail_if_success have _ := PddHttp.EntryPoint.runShared app _failed
  fail_if_success have _ := PddHttp.EntryPoint.runShared app _recovery
  trivial

end Counter
