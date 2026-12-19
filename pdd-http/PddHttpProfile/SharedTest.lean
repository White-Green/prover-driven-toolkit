import PddHttpProfile.Shared

/-! A shared positive counter, updated only by permitted requests. The
    operation publishes a receipt before returning its status. -/
namespace PddHttp.SharedTest
open PddCore History StatusSpec Std.Http

def route (method : Method) (_ : RequestTarget) : Option Unit :=
  if method == .post then some () else none

def decode (raw : Request String) :
    Except String (Option Unit × Request (Option Bool)) := do
  let op := route raw.line.method raw.line.uri
  match op with
  | some () => pure (op, { line := raw.line, body := some (raw.body == "increment") })
  | none => pure (op, { line := raw.line, body := none })

def status (increment : Bool) : Status := if increment then .noContent else .forbidden

def api : StatusSpec Bool where
  endpoint := fun i _ reply => reply = status i
  encode := fun _ result => .ok { line := { status := result.response }, body := ByteArray.empty }
  Endpoint := Unit
  endpointOf := fun _ => ()
  operation := route
  decode := decode
  decoded := by pdd_verify_decoding decode route
  unrecognized := by
    intro raw h
    simp only [decode, h]
    rfl

inductive CounterOp : Type → Type where
  | record (increment : Bool) : CounterOp Output

abbrev store : ProtocolSemantics CounterOp where
  State := Nat
  Event := Unit
  step := fun _ operation before out after events =>
    match operation with
    | .record i =>
      out = .ok { response := status i } ∧
      after = (if i then before + 1 else before) ∧
      events = (if i then [()] else [])

abbrev model : Shared Bool Nat CounterOp where
  ops := store
  failed := fun ctx {_} op before after events =>
    (after = before ∧ events = []) ∨ ∃ value, store.step ctx op before value after events
  current := 0
  previous := Fin.elim0
  initial := (· = 1)
  represents := fun count w => count = w ∧ 0 < count
  recover := fun _ => Eq
  action := fun c s out t events =>
    out = .ok { response := status c.input } ∧
    t = (if c.input then s + 1 else s) ∧
    events = (if c.input then [()] else [])
  invariant := (0 < ·)
  authorized := fun c _ => c.input = true

def program : Program Bool CounterOp := fun i => .call (.record i) .pure

theorem live :
    model.Concurrent program ∧ CanServe model.ops model.failed (model.dispatch program) model.initial := by
  unfold Shared.Concurrent
  have actual : model.dispatch program =
      (fun c => EffectProgram.call (CounterOp.record c.input) .pure) := by
    funext c
    simp [Shared.dispatch, Shared.archived, program]
  rw [actual]
  apply atomicLinearizable
  · exact ⟨1, rfl⟩
  · intro w hw
    exact ⟨1, Eq.symm hw, Nat.zero_lt_one⟩
  · intro c w hw
    exact ⟨.ok { response := status c.input }, if c.input then 2 else 1,
      if c.input then [()] else [], rfl, by rw [show w = 1 from hw], rfl⟩
  · intro actor s w w' hs recovered
    exact ⟨hs.1.trans recovered, hs.2⟩
  · intro c s w out w' es before step
    rcases before with ⟨rfl, positive⟩
    obtain ⟨result, after, published⟩ := step
    refine ⟨w', ⟨result, after, published⟩, rfl, ?_⟩
    rw [after]
    split
    · exact Nat.zero_lt_succ _
    exact positive
  · intro c s w w' es before failure
    rcases failure with ⟨rfl, rfl⟩ | ⟨out, step⟩
    · exact .inl ⟨before, rfl⟩
    rcases before with ⟨rfl, positive⟩
    obtain ⟨result, after, published⟩ := step
    refine .inr ⟨out, w', ⟨result, after, published⟩, rfl, ?_⟩
    rw [after]
    split
    · exact Nat.zero_lt_succ _
    exact positive

theorem accepted : model.Obligations api spec_recommended program := by
  apply model.certify api spec_recommended program live.1 live.2
  · intro c s out t events action _
    exact ⟨status c.input, _, action.1, rfl, rfl, rfl⟩
  · intro c s out t events action denied
    obtain ⟨result, after, published⟩ := action
    simp [show c.input = false from Bool.eq_false_iff.mpr denied, status]
      at result after published
    exact ⟨after, published, .forbidden, result, .inr rfl⟩
  · exact fun _ _ represented => represented.2
  · intro actor s w represented
    exact ⟨⟨w, rfl⟩, fun _ h => ⟨represented.1.trans h, represented.2⟩⟩

/-- The two pending requests are on the same server. After an outer
    error the second still runs and publishes its own receipt and reply.
    Neither a restart nor request deduplication is implied. -/
def call (id : InvocationId) : Call Bool := ⟨⟨id, 7, 0, .application, none⟩, true⟩

def continueAfter (events : List Unit) : List (Observation Bool Output Unit) :=
  .invoke (call 0) :: .invoke (call 1) ::
    publish 0 events [.failed 0, .effect 1 (), .reply 1 (.ok { response := .noContent })]

theorem failureAndSuccess (middle : Nat) (events : List Unit)
    (failed : model.failed (call 0).context (.record true) 1 middle events) :
    Serial model.action 0 [] 1 (continueAfter events) (middle + 1) := by
  have run : Run model.ops model.failed (model.dispatch program) model.recover 0 [] 1
      (continueAfter events) (middle + 1) := by
    refine .invoke 7 0 true (.invoke 7 0 true ?_)
    refine .fail (ops := model.ops) (failed := model.failed)
      [(call 1, program true)] [] (call 0) (.record true) .pure
      (events := events) (middle := middle)
      (tail := [.effect 1 (), .reply 1 (.ok { response := .noContent })]) failed ?_
    refine .perform (ops := model.ops) [] [] (call 1) (.record true) .pure (.ok { response := .noContent })
      (events := [()]) (middle := middle + 1)
      (tail := [.reply 1 (.ok { response := .noContent })]) ⟨rfl, rfl, rfl⟩ ?_
    exact .reply [] [] (call 1) _ .stop
  have safety := (accepted.required .failure (by simp [spec_recommended])).2
  obtain ⟨_, serial, rfl, _⟩ := safety 1 1 rfl ⟨rfl, Nat.zero_lt_one⟩ _ _ run 0
    (by simp [continueAfter, publish])
  exact serial

example : Serial model.action 0 [] 1 (continueAfter []) 2 :=
  failureAndSuccess 1 [] (.inl ⟨rfl, rfl⟩)

example : Serial model.action 0 [] 1 (continueAfter [()]) 3 :=
  failureAndSuccess 2 [()] (.inr ⟨.ok { response := .noContent }, rfl, rfl, rfl⟩)

/-- Handler outputs alone cannot detect a broken adapter. Even with only
    the failure generator selected, corrupting the counter is rejected. -/
example : ¬ ({ model with failed := fun _ {_} _ _ _ _ => True }).Obligations api
    [spec_failure] program := by
  intro certificate
  have run : Run model.ops (fun _ {_} _ _ _ _ => True) (model.dispatch program) model.recover
      0 [] 1 [.invoke (call 0), .failed 0] 0 :=
    .invoke 7 0 true (.fail (ops := model.ops) (failed := fun _ {_} _ _ _ _ => True)
      [] [] (call 0) (.record true) .pure
      (events := []) (middle := 0) trivial .stop)
  have safety := (certificate.required .failure (by simp)).2
  obtain ⟨_, _, rfl, impossible⟩ := safety 1 1 rfl ⟨rfl, Nat.zero_lt_one⟩ _ _ run 0 (by simp)
  exact Nat.lt_irrefl 0 impossible

example : ¬ ({ model with initial := fun _ => False }).Obligations api [] program := by
  intro certificate
  obtain ⟨_, impossible⟩ := certificate.contract.nonempty
  exact impossible

example : ¬ ({ model with recover := fun _ _ _ => False }).Obligations api
    [spec_recovery] program := by
  intro certificate
  have recovery := (certificate.required .recovery (by simp)).2
  obtain ⟨_, impossible⟩ := (recovery 9 1 1 ⟨rfl, Nat.zero_lt_one⟩).1
  exact impossible

example : ¬ ({ model with authorized := fun _ _ => False }).Obligations api
    [spec_authorization] program := by
  intro certificate
  have policy := (certificate.required .authorization (by simp)).2
  let call : Call Bool := ⟨⟨0, 9, 0, .application, none⟩, true⟩
  have impossible : 2 = 1 :=
    (policy call 1 (.ok { response := .noContent }) 2 [()] ⟨rfl, rfl, rfl⟩ id).1
  contradiction

def wrong : Program Bool CounterOp := fun _ => .pure (.ok { response := .ok })

/-- Both predecessor ranks have implementations. Neither can replace
    the current candidate, even with an empty generator list. -/
abbrev pinned := { model with current := 2, previous := fun _ => program }

example (actor : ActorId) :
    pinned.dispatch wrong ⟨⟨0, actor, 1, .application, none⟩, true⟩ = program true :=
  pinned.dispatch_previous wrong _ (show 1 < 2 by decide)

example (actor : ActorId) :
    pinned.dispatch wrong ⟨⟨0, actor, 3, .application, none⟩, true⟩ = wrong true := rfl

example : ¬ pinned.Obligations api [] wrong := by
  intro certificate
  let call : Call Bool := ⟨⟨0, 9, 2, .application, none⟩, true⟩
  let reply : Output := .ok { response := .ok }
  have run : Run pinned.ops pinned.failed (pinned.dispatch wrong) pinned.recover 0 [] 1
      [.invoke call, .reply 0 reply] 1 :=
    .invoke 9 2 true (.reply [] [] call reply .stop)
  obtain ⟨⟨c, member, _, ok⟩, _⟩ := certificate.contract.outputs 1 rfl _ _ run
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨status, _, eq, valid, _⟩ := ok rfl
  unfold reply at eq
  cases eq
  contradiction

end PddHttp.SharedTest
