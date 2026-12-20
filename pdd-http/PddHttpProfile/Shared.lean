import PddHttpProfile.Recommended

/-!
HTTP with persistent effects. The reviewed model fixes the store
semantics, deployment versions and abstract transactions. A candidate supplies
the *program* argument of `Shared.Obligations`. The current release cannot be
replaced by another program through the model's dispatch table.

Version ranks are local to the deployments admitted to run concurrently.
The model explicitly supplies a program for each rank below `current`.
Ranks are independent of archive names and the number of older releases
whose persisted data can be read. The model must explicitly adapt any
heterogeneous request and operation types to the shared vocabulary. All
versions share the same physical world and can interleave, including
different endpoints, in-flight requests and interrupted replies.
-/

namespace PddHttp
open PddCore History StatusSpec

structure Shared (Input State : Type) (Op : Type → Type) (R : Type := Std.Http.Status) where
  ops : ProtocolSemantics Op
  /-- All outer adapter failures, including committed writes with a lost acknowledgement. -/
  failed : History.Failed ops
  /-- Number of older releases allowed to run alongside the candidate. -/
  current : ReleaseVersion
  /-- The complete co-running set, indexed from oldest to newest.
      Use `Fin.elim0` when only the candidate can run. -/
  previous : Fin current → Program Input Op R
  initial : ops.State → Prop
  represents : State → ops.State → Prop
  recover : ActorId → ops.State → ops.State → Prop
  action : Transaction Input (Output R) State ops.Event
  invariant : State → Prop
  authorized : Call Input → State → Prop

namespace Shared
variable {Input State Event R : Type} {Op : Type → Type}

/-- Match every reply to its invocation by the scheduler-issued ID. The
    scheduler never reuses an ID, even after a server restart. Pending calls
    need not have replied at the end of a finite prefix. -/
def Replies (allowed : Call Input → (Output R) → Prop) (calls : List (Call Input)) :
    List (Observation Input (Output R) Event) → Prop
  | [] => True
  | .invoke c :: tail => Replies allowed (c :: calls) tail
  | .reply id out :: tail =>
    (∃ c ∈ calls, c.context.id = id ∧ allowed c out) ∧ Replies allowed calls tail
  | _ :: tail => Replies allowed calls tail

private theorem repliesPublish {allowed : Call Input → (Output R) → Prop}
    {calls tail} (id : InvocationId) (events : List Event)
    (suffix : Replies allowed calls tail) :
    Replies allowed calls (publish id events tail) := by
  induction events with
  | nil => exact suffix
  | cons event tail h => exact h

private theorem repliesOfSerial
    {action : Transaction Input (Output R) State Event}
    {allowed : Call Input → (Output R) → Prop}
    (correct : ∀ c s out t events, action c s out t events → allowed c out)
    {n pending s history t} (serial : Serial action n pending s history t)
    (calls : List (Call Input))
    (known : ∀ slot ∈ pending, slot.1 ∈ calls ∧
      ∀ out, slot.2 = some out → allowed slot.1 out) :
    Replies allowed calls history := by
  induction serial generalizing calls with
  | stop => trivial
  | invoke actor version input rest ih =>
    apply ih
    intro slot mem
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact ⟨.head _, fun _ eq => nomatch eq⟩
    obtain ⟨seen, valid⟩ := known _ inTail
    exact ⟨.tail _ seen, valid⟩
  | commit left right c out step rest ih =>
    have suffix := ih calls (by
      intro slot mem
      simp only [List.mem_append, List.mem_cons] at mem
      rcases mem with before | rfl | after
      · exact known _ (List.mem_append_left _ before)
      · refine ⟨(known (c, none) (by simp)).1, ?_⟩
        intro value eq
        cases eq
        exact correct _ _ _ _ _ step
      exact known _ (List.mem_append_right _ (.tail _ after)))
    exact repliesPublish _ _ suffix
  | fail left right c out rest ih =>
    apply ih calls
    intro slot mem
    apply known
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    exact mem.imp_right Or.inr
  | reply left right c out rest ih =>
    obtain ⟨seen, valid⟩ := known (c, some out) (by simp)
    refine ⟨⟨c, seen, rfl, valid _ rfl⟩, ih calls ?_⟩
    intro slot mem
    apply known
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    exact mem.imp_right Or.inr
  | restart actor rest ih =>
    exact ih calls fun _ mem => known _ (List.mem_filter.mp mem).1
  | recover _ ih => exact ih calls (by simp)
  | external _ impossible _ _ => contradiction

private theorem withoutRestarts
    {ops : ProtocolSemantics Op} {failed : Failed ops} {dispatch : Dispatch Input (Output R) Op}
    {n pending w history final}
    (run : Run ops failed dispatch (fun _ _ _ => False) n pending w history final)
    (recover : ActorId → ops.State → ops.State → Prop) :
    Run ops failed dispatch recover n pending w history final := by
  induction run with
  | stop => exact .stop
  | invoke actor version input rest ih => exact .invoke _ _ _ ih
  | perform left right c op next value step rest ih =>
    exact .perform left right c op next value step ih
  | fail left right c op next failure rest ih => exact .fail left right c op next failure ih
  | reply left right c out rest ih => exact .reply left right c out ih
  | restart _ impossible _ _ => contradiction

variable (m : Shared Input State Op R)

/-- The exact physical semantics used by the concurrent history proof. -/
abbrev storeProtocol : StoreProtocol Op := ⟨m.ops, m.failed, m.recover⟩

/-- A reviewed bootstrap must be covered by the certified application's
    initial worlds, with its intended surface state. Existing stores also
    require coverage of the corresponding deployment history. -/
structure StartsAt (protocol : StoreProtocol Op) (world : protocol.ops.State)
    (surface : State) : Prop where
  same : protocol = m.storeProtocol
  initial : m.initial (cast (congrArg (fun p => p.ops.State) same) world)
  represents : m.represents surface (cast (congrArg (fun p => p.ops.State) same) world)

/-- Every admitted predecessor has an implementation. For all scheduler
    labels at or above the current rank the candidate must satisfy the
    current endpoint relation. -/
def archived (version : ReleaseVersion) : Option (Program Input Op R) :=
  if h : version < m.current then some (m.previous ⟨version, h⟩) else none

def dispatch (program : Program Input Op R) : Dispatch Input (Output R) Op :=
  fun c => ((m.archived c.context.release).getD program) c.input

theorem dispatch_previous (program : Program Input Op R) (c : Call Input)
    (h : c.context.release < m.current) :
    m.dispatch program c = m.previous ⟨c.context.release, h⟩ c.input := by
  simp [dispatch, archived, h]

theorem dispatch_current (program : Program Input Op R) (c : Call Input)
    (h : c.context.release = m.current) : m.dispatch program c = program c.input := by
  simp [dispatch, archived, h]

def Outputs (program : Program Input Op R) (allowed : Input → (Output R) → Prop) : Prop :=
  ∀ w, m.initial w → ∀ history final,
    Run m.ops m.failed (m.dispatch program) m.recover 0 [] w history final →
      Replies (fun c out => m.archived c.context.release = none → allowed c.input out) [] history

variable [HasStatus R]

/-- Non-vacuity is mandatory even for an empty generator list. In particular
    the current version must be able to complete each typed request on every
    server from every admitted initial world. All observed current replies
    must agree with the reviewed endpoint statement and actual encoder. -/
structure Contract (api : StatusSpec Input R) (program : Program Input Op R) : Prop where
  nonempty : ∃ w, m.initial w
  defined : ∀ w, m.initial w → ∃ s, m.represents s w
  current : ∀ w, m.initial w → ∀ actor i, ∃ out final events,
    Run m.ops m.failed (m.dispatch program) (fun _ _ _ => False) 0 [] w
      (.invoke ⟨⟨0, actor, m.current, .application, none⟩, i⟩ ::
        publish 0 events [.reply 0 out]) final
  outputs : m.Outputs program api.Allowed

def Concurrent (program : Program Input Op R) : Prop :=
  Linearizable m.ops m.failed (m.dispatch program) m.recover m.initial m.represents m.action

/-- A failed invocation must have a serial explanation together with every
    other invocation, including the suffix that ran after the failure. The
    transport policy separately constrains the HTTP error response. -/
def FailureSafety (program : Program Input Op R) : Prop :=
  ∀ w s, m.initial w → m.represents s w →
    ∀ history final, Run m.ops m.failed (m.dispatch program) m.recover 0 [] w history final →
      ∀ id, Observation.failed id ∈ history →
        ∃ t, Serial m.action 0 [] s history t ∧ m.represents t final

/-- Denials expose neither public effects nor state changes. This applies
    to the abstract transition even when the response is lost. -/
def Authorization : Prop :=
  ∀ c s out t events, m.action c s out t events → ¬ m.authorized c s →
    t = s ∧ events = [] ∧
      ∃ reply, out = .ok {response := reply} ∧
        (httpStatus reply = .unauthorized ∨ httpStatus reply = .forbidden)

/-- A restart is possible at every represented state and preserves its
    abstraction. A policy with no recovery steps cannot pass this check. -/
def Recovery : Prop :=
  ∀ actor s w, m.represents s w →
    (∃ w', m.recover actor w w') ∧
    (∀ w', m.recover actor w w' → m.represents s w')

/-- Atomicity requires a whole-call serial explanation without crashes.
    Linearizability includes the model's restart transitions. Progress means
    an isolated complete run for every release, not fair scheduling. -/
def Claim (api : StatusSpec Input R) (program : Program Input Op R) : SpecGenerator → Prop
  | .endpoint => m.Outputs program fun i out =>
      ∀ result, out = .ok result → api.endpoint i () result.response
  | .routing =>
    ∀ raw op req, api.decode raw = .ok (op, req) →
      op = api.operation raw.line.method raw.line.uri ∧ req.line = raw.line ∧
      req.body.map api.endpointOf = op ∧
      m.Outputs program (fun i out => req.body = some i → api.Allowed i out)
  | .request => api.Claim program .request
  | .response => m.Outputs program fun i out =>
      ∀ result, out = .ok result → ∃ reply,
        api.encode i result = .ok reply ∧ reply.line.status = httpStatus result.response
  | .failure =>
    (m.Outputs program fun _ out => ∀ error, out ≠ .error error) ∧ m.FailureSafety program
  | .authorization => m.Concurrent program ∧ m.Authorization
  | .invariant =>
    ∀ w, m.initial w → ∀ history final,
      Run m.ops m.failed (m.dispatch program) m.recover 0 [] w history final →
        (∃ t, m.represents t final) ∧ ∀ t, m.represents t final → m.invariant t
  | .atomicity =>
    Linearizable m.ops m.failed (m.dispatch program) (fun _ _ _ => False) m.initial m.represents m.action
  | .linearizability => m.Concurrent program
  | .recovery => m.Concurrent program ∧ m.Recovery
  | .progress => CanServe m.ops m.failed (m.dispatch program) m.initial

structure Obligations (api : StatusSpec Input R) (selected : List SpecGenerator)
    (program : Program Input Op R) : Prop where
  contract : m.Contract api program
  required : ∀ generator ∈ selected, m.Claim api program generator

omit [HasStatus R] in
private theorem outputsFromAction (program : Program Input Op R)
    (linear : m.Concurrent program) {allowed : Input → (Output R) → Prop}
    (correct : ∀ c s out t events, m.action c s out t events →
      m.archived c.context.release = none → allowed c.input out) :
    m.Outputs program allowed := by
  intro w hw history final run
  obtain ⟨s, represented⟩ := linear.2.1 w hw
  obtain ⟨_, serial, _⟩ := linear.2.2 w s hw represented history final run
  exact repliesOfSerial correct serial [] (by simp)

/-- Discharge the recommended list from one shared linearizability proof.
    In particular, the endpoint proof concerns the reviewed transaction's
    *actual outputs*. No purity assumption or process-local lock is used. -/
theorem certify (api : StatusSpec Input R) (selected : List SpecGenerator)
    (program : Program Input Op R)
    (linear : m.Concurrent program)
    (progress : CanServe m.ops m.failed (m.dispatch program) m.initial)
    (endpoint : ∀ c s out t events, m.action c s out t events →
      m.archived c.context.release = none → api.Allowed c.input out)
    (authorization : m.Authorization)
    (invariant : ∀ s w, m.represents s w → m.invariant s)
    (recovery : m.Recovery) :
    m.Obligations api selected program := by
  refine ⟨⟨linear.1, linear.2.1, fun w hw actor => progress w hw actor m.current,
    m.outputsFromAction program linear endpoint⟩, ?_⟩
  intro generator _
  cases generator <;> unfold Claim
  case endpoint =>
    apply m.outputsFromAction program linear
    intro c s out t events step current result h
    obtain ⟨_, _, eq, valid, _⟩ := endpoint c s out t events step current
    cases h.symm.trans eq
    exact valid
  case routing =>
    intro raw op req h
    obtain ⟨same, line, body⟩ := api.decoded raw op req h
    exact ⟨same, line, body, m.outputsFromAction program linear
      (fun c s out t es step current _ => endpoint c s out t es step current)⟩
  case request =>
    refine ⟨fun _ _ h => PddHttpProfile.Server.rejectsBadRequest_of_error h, ?_⟩
    intro raw h
    exact ⟨api.unrecognized raw h, fun _ _ _ _ _ _ _ => rfl⟩
  case response =>
    apply m.outputsFromAction program linear
    intro c s out t events step current result h
    obtain ⟨_, reply, eq, _, encodes, same⟩ := endpoint c s out t events step current
    cases h.symm.trans eq
    exact ⟨reply, encodes, same⟩
  case failure =>
    refine ⟨?_, fun w s hw repr history final run _ _ =>
      linear.2.2 w s hw repr history final run⟩
    apply m.outputsFromAction program linear
    intro c s out t events step current error h
    obtain ⟨_, _, eq, _⟩ := endpoint c s out t events step current
    cases h.symm.trans eq
  case authorization => exact ⟨linear, authorization⟩
  case invariant =>
    intro w hw history final run
    obtain ⟨s, represented⟩ := linear.2.1 w hw
    obtain ⟨t, _, same⟩ := linear.2.2 w s hw represented history final run
    exact ⟨⟨t, same⟩, fun u => invariant u final⟩
  case atomicity =>
    exact ⟨linear.1, linear.2.1, fun w s hw represented history final run =>
      linear.2.2 w s hw represented history final (withoutRestarts run m.recover)⟩
  case linearizability => exact linear
  case recovery => exact ⟨linear, recovery⟩
  case progress => exact progress

end Shared
end PddHttp
