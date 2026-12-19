import PddCore.Protocol

/-!
Whole-request semantics. Each server may have its own locals in the physical
world. All servers, revisions and endpoints operate on the same world. A
primitive operation may emit zero or more *public* effects. Storage-internal
events need not be public. Calls, replies, failures, restarts and their order are fixed
by the scheduler, never by an application-specific history projection.
-/

namespace PddHttp
open PddCore

structure Call (Input : Type) where
  context : InvocationMeta
  input : Input

inductive Observation (Input Output Event : Type) where
  | invoke (call : Call Input)
  | effect (id : InvocationId) (event : Event)
  | reply (id : InvocationId) (output : Output)
  | failed (id : InvocationId)
  | restart (actor : ActorId)
  | recovered
  | external (event : Event)

namespace History

variable {Input Output Event State : Type} {Op : Type → Type}

abbrev Frame (Input Output : Type) (Op : Type → Type) :=
  Call Input × EffectProgram Op Output

abbrev Dispatch (Input Output : Type) (Op : Type → Type) :=
  Call Input → EffectProgram Op Output

def publish (id : InvocationId) (events : List Event) (tail : List (Observation Input Output Event)) :=
  events.map (Observation.effect id) ++ tail

/-- The outer error branch of a fallible adapter. There is no value with
    which to resume the continuation. A missing acknowledgement may still
    leave a state change and public effects. -/
abbrev Failed (ops : ProtocolSemantics Op) :=
  InvocationMeta → {α : Type} → Op α → ops.State → ops.State → List ops.Event → Prop

/-- A finite prefix can end at any point, including between commit and
    response. A restart drops only the affected server's continuations. -/
inductive Run (ops : ProtocolSemantics Op) (failed : Failed ops) (dispatch : Dispatch Input Output Op)
    (recover : ActorId → ops.State → ops.State → Prop) :
    Nat → List (Frame Input Output Op) → ops.State →
    List (Observation Input Output ops.Event) → ops.State → Prop where
  | stop : Run ops failed dispatch recover n pending state [] state
  | invoke (actor : ActorId) (version : ReleaseVersion) (input : Input)
      (rest : Run ops failed dispatch recover (n + 1)
        ((⟨⟨n, actor, version, .application, none⟩, input⟩,
          dispatch ⟨⟨n, actor, version, .application, none⟩, input⟩) :: pending)
        state tail final) :
      Run ops failed dispatch recover n pending state
        (.invoke ⟨⟨n, actor, version, .application, none⟩, input⟩ :: tail) final
  | perform (left right : List (Frame Input Output Op)) (c : Call Input)
      {α : Type} (op : Op α) (next : α → EffectProgram Op Output) (value : α)
      (step : ops.step c.context op state value middle events)
      (rest : Run ops failed dispatch recover n (left ++ (c, next value) :: right) middle tail final) :
      Run ops failed dispatch recover n (left ++ (c, .call op next) :: right)
        state (publish c.context.id events tail) final
  | fail (left right : List (Frame Input Output Op)) (c : Call Input)
      {α : Type} (op : Op α) (next : α → EffectProgram Op Output)
      (failure : failed c.context op state middle events)
      (rest : Run ops failed dispatch recover n (left ++ right) middle tail final) :
      Run ops failed dispatch recover n (left ++ (c, .call op next) :: right)
        state (publish c.context.id events (.failed c.context.id :: tail)) final
  | reply (left right : List (Frame Input Output Op)) (c : Call Input) (out : Output)
      (rest : Run ops failed dispatch recover n (left ++ right) state tail final) :
      Run ops failed dispatch recover n (left ++ (c, .pure out) :: right)
        state (.reply c.context.id out :: tail) final
  | restart (actor : ActorId) (recovers : recover actor state middle)
      (rest : Run ops failed dispatch recover n
        (pending.filter fun frame => frame.1.context.actor != actor) middle tail final) :
      Run ops failed dispatch recover n pending state (.restart actor :: tail) final

abbrev Transaction (Input Output State Event : Type) :=
  Call Input → State → Output → State → List Event → Prop

abbrev Slot (Input Output : Type) := Call Input × Option Output

/-- `commit` is the only request state transition. It changes one uncommitted
    slot to a ready reply between that request's invocation and its response.
    There is no second commit for the same slot, even after a lost reply.
    A deployment handoff can bind the allocator and every pending slot at
    the end of the prefix, including those already committed without a reply. -/
inductive SerialTo (environment : State → Event → State → Prop)
    (action : Transaction Input Output State Event)
    (terminal : Nat → List (Slot Input Output) → Prop) :
    Nat → List (Slot Input Output) → State →
    List (Observation Input Output Event) → State → Prop where
  | stop (done : terminal n pending := by trivial) :
      SerialTo environment action terminal n pending state [] state
  | invoke (actor : ActorId) (version : ReleaseVersion) (input : Input)
      (rest : SerialTo environment action terminal (n + 1)
        ((⟨⟨n, actor, version, .application, none⟩, input⟩, none) :: pending)
        state tail final) :
      SerialTo environment action terminal n pending state
        (.invoke ⟨⟨n, actor, version, .application, none⟩, input⟩ :: tail) final
  | commit (left right : List (Slot Input Output)) (c : Call Input) (out : Output)
      (step : action c state out middle events)
      (rest : SerialTo environment action terminal n (left ++ (c, some out) :: right) middle tail final) :
      SerialTo environment action terminal n (left ++ (c, none) :: right) state
        (publish c.context.id events tail) final
  | reply (left right : List (Slot Input Output)) (c : Call Input) (out : Output)
      (rest : SerialTo environment action terminal n (left ++ right) state tail final) :
      SerialTo environment action terminal n (left ++ (c, some out) :: right) state
        (.reply c.context.id out :: tail) final
  /-- The call may have committed once or not at all. Dropping the slot
      cannot itself change state or publish events, and bars a later commit. -/
  | fail (left right : List (Slot Input Output)) (c : Call Input) (out : Option Output)
      (rest : SerialTo environment action terminal n (left ++ right) state tail final) :
      SerialTo environment action terminal n (left ++ (c, out) :: right) state
        (.failed c.context.id :: tail) final
  | restart (actor : ActorId)
      (rest : SerialTo environment action terminal n
        (pending.filter fun slot => slot.1.context.actor != actor) state tail final) :
      SerialTo environment action terminal n pending state (.restart actor :: tail) final
  /-- A full deployment recovery drops all outstanding continuations. -/
  | recover (rest : SerialTo environment action terminal n [] state tail final) :
      SerialTo environment action terminal n pending state (.recovered :: tail) final
  /-- A change independent of request execution needs its own reviewed rule. -/
  | external (event : Event) (step : environment state event middle)
      (rest : SerialTo environment action terminal n pending middle tail final) :
      SerialTo environment action terminal n pending state (.external event :: tail) final

abbrev SerialWith (environment : State → Event → State → Prop)
    (action : Transaction Input Output State Event) :=
  SerialTo environment action (fun _ _ => True)

abbrev Serial (action : Transaction Input Output State Event) :=
  SerialWith (fun _ _ _ => False) action

end History

open History

/-- The caller supplies the reviewed effect semantics, the entrypoints actually
    dispatched, and all initial physical states admitted by the previous
    release. The existential witness must explain the *same* public history,
    including every reply and externally visible effect. -/
def Linearizable {Input Output State : Type} {Op : Type → Type}
    (ops : ProtocolSemantics Op) (failed : Failed ops) (dispatch : Dispatch Input Output Op)
    (recover : ActorId → ops.State → ops.State → Prop)
    (initial : ops.State → Prop) (represents : State → ops.State → Prop)
    (action : Transaction Input Output State ops.Event) : Prop :=
  (∃ world, initial world) ∧
  (∀ world, initial world → ∃ s, represents s world) ∧
  ∀ world s, initial world → represents s world →
    ∀ history final, Run ops failed dispatch recover 0 [] world history final →
      ∃ t, Serial action 0 [] s history t ∧ represents t final

namespace History

variable {Input Output State Event : Type} {Op : Type → Type}

/-- Safety alone cannot rule out a completely blocked backend. Each isolated
    request must admit a complete run on every supported server and version.
    This does not assume fairness of an infinite concurrent schedule. -/
def CanServe (ops : ProtocolSemantics Op) (failed : Failed ops) (dispatch : Dispatch Input Output Op)
    (initial : ops.State → Prop) : Prop :=
  ∀ w, initial w → ∀ actor version i, ∃ out final events,
    Run ops failed dispatch (fun _ _ _ => False) 0 [] w
      (.invoke ⟨⟨0, actor, version, .application, none⟩, i⟩ ::
        publish 0 events [.reply 0 out]) final

/-- A stateless service can be run on any number of servers without changing
    the observable state. A successful call publishes its reply only. -/
def readOnly (allowed : Input → Output → Prop) :
    Transaction Input Output State Event :=
  fun c s out t events => allowed c.input out ∧ s = t ∧ events = []

private def asSlot (result : EffectProgram Op Output → Option Output)
    (f : Frame Input Output Op) : Slot Input Output := (f.1, result f.2)

private abbrev idle : Frame Input Output Op → Slot Input Output := asSlot (fun _ => none)

private theorem filterSlots (result : EffectProgram Op Output → Option Output)
    (actor : ActorId) (frames : List (Frame Input Output Op)) :
    (frames.map (asSlot result)).filter (fun slot => slot.1.context.actor != actor) =
      (frames.filter fun frame => frame.1.context.actor != actor).map (asSlot result) := by
  induction frames with
  | nil => rfl
  | cons frame frames ih =>
    by_cases h : frame.fst.context.actor = actor <;> simp [asSlot, h, ih]

private def committed : EffectProgram Op Output → Option Output
  | .pure out => some out
  | .call _ _ => none

/-- A failed primitive must preserve the abstraction without public effects,
    or implement the very same whole action as a successful one. -/
def AtomicFailure (ops : ProtocolSemantics Op) (failed : Failed ops)
    (command : Call Input → Op Output)
    (represents : State → ops.State → Prop)
    (action : Transaction Input Output State ops.Event) : Prop :=
  ∀ c s w w' events, represents s w → failed c.context (command c) w w' events →
    (represents s w' ∧ events = []) ∨
    (∃ out t, action c s out t events ∧ represents t w')

private theorem replayAtomic
    (ops : ProtocolSemantics Op) (failed : Failed ops)
    (command : Call Input → Op Output)
    (recover : ActorId → ops.State → ops.State → Prop)
    (represents : State → ops.State → Prop)
    (action : Transaction Input Output State ops.Event)
    (stable : ∀ actor s w w', represents s w → recover actor w w' → represents s w')
    (correct : ∀ c s w out w' events, represents s w →
      ops.step c.context (command c) w out w' events →
      ∃ t, action c s out t events ∧ represents t w')
    (onFailure : AtomicFailure ops failed command represents action)
    {n pending before trace final}
    (run : Run ops failed (fun c => .call (command c) .pure) recover n pending before trace final)
    (shape : ∀ f ∈ pending, f.2 = .call (command f.1) .pure ∨ ∃ out, f.2 = .pure out)
    {s} (repr : represents s before) :
    ∃ t, Serial action n (pending.map (asSlot committed)) s trace t ∧ represents t final := by
  induction run generalizing s with
  | stop => exact ⟨s, .stop, repr⟩
  | invoke actor version input _ ih =>
    obtain ⟨t, rest, same⟩ := ih (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | mem
      · exact .inl rfl
      exact shape _ mem) repr
    exact ⟨t, .invoke actor version input rest, same⟩
  | perform left right c op next value step rest ih =>
    rcases shape (c, .call op next) (by simp) with eq | ⟨_, eq⟩
    · change EffectProgram.call op next = .call (command c) .pure at eq
      obtain ⟨rfl, e, k⟩ := EffectProgram.call.inj eq
      have e' := eq_of_heq e
      have k' := eq_of_heq k
      subst op next
      obtain ⟨u, transfer, after⟩ := correct c _ _ _ _ _ repr step
      obtain ⟨t, suffix, same⟩ := ih (by
        intro f hf
        simp only [List.mem_append, List.mem_cons] at hf
        rcases hf with member | rfl | member
        · exact shape f (List.mem_append_left _ member)
        · exact .inr ⟨_, rfl⟩
        exact shape f (List.mem_append_right _ (List.mem_cons_of_mem _ member))) after
      rw [List.map_append, List.map_cons] at suffix ⊢
      exact ⟨t, .commit _ _ c _ transfer suffix, same⟩
    · cases eq
  | fail left right c op next failure rest ih =>
    rcases shape (c, .call op next) (by simp) with eq | ⟨_, eq⟩
    · change EffectProgram.call op next = .call (command c) .pure at eq
      obtain ⟨rfl, e, k⟩ := EffectProgram.call.inj eq
      have e' := eq_of_heq e
      have k' := eq_of_heq k
      subst op next
      have remains : ∀ f ∈ left ++ right, f.2 = .call (command f.1) .pure ∨ ∃ out, f.2 = .pure out := by
        intro f hf
        apply shape
        simp only [List.mem_append, List.mem_cons] at hf ⊢
        exact hf.imp_right Or.inr
      rw [List.map_append, List.map_cons]
      rcases onFailure c _ _ _ _ repr failure with ⟨after, rfl⟩ | ⟨out, u, transfer, after⟩
      · obtain ⟨t, suffix, same⟩ := ih remains after
        rw [List.map_append] at suffix
        exact ⟨t, .fail _ _ c none suffix, same⟩
      · obtain ⟨t, suffix, same⟩ := ih remains after
        rw [List.map_append] at suffix
        exact ⟨t, .commit _ _ c out transfer (.fail _ _ c (some out) suffix), same⟩
    · cases eq
  | reply left right c out rest ih =>
    obtain ⟨t, suffix, same⟩ := ih (by
      intro f hf
      apply shape
      simp only [List.mem_append, List.mem_cons] at hf ⊢
      exact hf.imp_right Or.inr) repr
    rw [List.map_append] at suffix
    rw [List.map_append, List.map_cons]
    exact ⟨t, .reply _ _ c out suffix, same⟩
  | restart actor recovers rest ih =>
    obtain ⟨t, suffix, same⟩ := ih (fun f hf => shape f (List.mem_filter.mp hf).1)
      (stable _ _ _ _ repr recovers)
    refine ⟨t, .restart actor ?_, same⟩
    rw [filterSlots]
    exact suffix

/-- An atomic store command can implement a whole request. Every outcome of
    the *actual* primitive must refine the abstract operation, including its
    events, and every supported request must be enabled. A split read/modify/
    write program cannot be certified by this rule. -/
theorem atomicLinearizable
    (ops : ProtocolSemantics Op) (failed : Failed ops)
    (command : Call Input → Op Output)
    (recover : ActorId → ops.State → ops.State → Prop)
    (initial : ops.State → Prop) (represents : State → ops.State → Prop)
    (action : Transaction Input Output State ops.Event)
    (nonempty : ∃ w, initial w)
    (defined : ∀ w, initial w → ∃ s, represents s w)
    (enabled : ∀ c w, initial w → ∃ out w' events, ops.step c.context (command c) w out w' events)
    (stable : ∀ actor s w w', represents s w → recover actor w w' → represents s w')
    (correct : ∀ c s w out w' events, represents s w →
      ops.step c.context (command c) w out w' events →
      ∃ t, action c s out t events ∧ represents t w')
    (onFailure : AtomicFailure ops failed command represents action) :
    Linearizable ops failed (fun c => .call (command c) .pure) recover initial represents action ∧
      CanServe ops failed (fun c => .call (command c) .pure) initial := by
  refine ⟨⟨nonempty, defined, ?_⟩, ?_⟩
  · intro world s _ repr history final run
    exact replayAtomic ops failed command recover represents action stable correct onFailure run (by simp) repr
  · intro w start actor version i
    let c : Call Input := ⟨⟨0, actor, version, .application, none⟩, i⟩
    obtain ⟨out, final, events, step⟩ := enabled c w start
    exact ⟨out, final, events, .invoke actor version i
      (.perform [] [] c (command c) .pure out (events := events)
        (tail := [.reply 0 out]) step (.reply [] [] c out .stop))⟩

private theorem replayPure
    (ops : ProtocolSemantics Op) (failed : Failed ops)
    (recover : ActorId → ops.State → ops.State → Prop)
    (observe : ops.State → State)
    (stable : ∀ actor w w', recover actor w w' → observe w = observe w')
    (program : Input → EffectProgram Op Output) (allowed : Input → Output → Prop)
    (correct : ∀ i, ∃ o, program i = .pure o ∧ allowed i o)
    {n pending before trace final}
    (run : Run ops failed (fun c => program c.input) recover n pending before trace final)
    (fresh : ∀ f ∈ pending, f.2 = program f.1.input) :
    observe before = observe final ∧
    Serial (readOnly allowed) n (pending.map idle) (observe before) trace (observe final) := by
  induction run with
  | stop => exact ⟨rfl, .stop⟩
  | invoke actor version input _ ih =>
    obtain ⟨preserves, suffix⟩ := ih (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | mem
      · rfl
      exact fresh _ mem)
    exact ⟨preserves, .invoke actor version input suffix⟩
  | perform left right c op next value step rest ih
  | fail left right c op next failure rest ih =>
    have eq := fresh (c, .call op next) (by simp)
    obtain ⟨o, ho, _⟩ := correct c.input
    cases eq.trans ho
  | reply left right c out rest ih =>
    have eq := fresh (c, .pure out) (by simp)
    obtain ⟨o, ho, allowedOut⟩ := correct c.input
    have same : out = o := EffectProgram.pure.inj (eq.trans ho)
    subst o
    obtain ⟨preserves, suffix⟩ := ih (by
      intro f hf
      apply fresh
      simp only [List.mem_append, List.mem_cons] at hf ⊢
      exact hf.imp_right Or.inr)
    rw [List.map_append] at suffix
    rw [List.map_append, List.map_cons]
    exact ⟨preserves, .commit (left.map idle) (right.map idle) c out
      (events := []) ⟨allowedOut, rfl, rfl⟩ (.reply _ _ _ _ suffix)⟩
  | restart actor recovers rest ih =>
    obtain ⟨preserves, suffix⟩ := ih (fun f hf => fresh f (List.mem_filter.mp hf).1)
    rw [stable _ _ _ recovers]
    refine ⟨preserves, .restart actor ?_⟩
    rw [idle, filterSlots]
    exact suffix

/-- A local proof for a *pure* typed HTTP handler suffices even for arbitrary
    interleavings, failures and all shared-store interpretations. -/
theorem pureLinearizable
    (ops : ProtocolSemantics Op) (failed : Failed ops) [Nonempty ops.State]
    (recover : ActorId → ops.State → ops.State → Prop)
    (observe : ops.State → State)
    (stable : ∀ actor w w', recover actor w w' → observe w = observe w')
    (program : Input → EffectProgram Op Output) (allowed : Input → Output → Prop)
    (correct : ∀ i, ∃ o, program i = .pure o ∧ allowed i o) :
    Linearizable ops failed (fun c => program c.input) recover (fun _ => True)
      (fun s w => observe w = s) (readOnly allowed) := by
  refine ⟨Nonempty.elim (inferInstance : Nonempty ops.State) (fun w => ⟨w, trivial⟩),
    fun w _ => ⟨observe w, rfl⟩, ?_⟩
  intro w s _ represented history final run
  subst s
  exact ⟨observe final, (replayPure ops failed recover observe stable program allowed correct
    run (by simp)).2, rfl⟩

theorem purePreserves
    (ops : ProtocolSemantics Op) (failed : Failed ops)
    (recover : ActorId → ops.State → ops.State → Prop)
    (observe : ops.State → State)
    (stable : ∀ actor w w', recover actor w w' → observe w = observe w')
    (program : Input → EffectProgram Op Output) (allowed : Input → Output → Prop)
    (correct : ∀ i, ∃ o, program i = .pure o ∧ allowed i o)
    {before trace final}
    (run : Run ops failed (fun c => program c.input) recover 0 [] before trace final) :
    observe before = observe final :=
  (replayPure ops failed recover observe stable program allowed correct run (by simp)).1

end History

end PddHttp
