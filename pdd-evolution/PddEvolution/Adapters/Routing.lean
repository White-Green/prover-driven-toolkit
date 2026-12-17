import PddEvolution.Adapters.Distribution

namespace PddEvolution.Routing

/-- Each backend revision chooses its own continuation type. A running job can
    retain its original implementation across a switch to a different backend.
    The frontend which issued the request owns its reply decoder. -/
structure Protocol where
  Front : Type
  Back : Type
  Input : Type
  Request : Type
  Reply : Type
  Answer : Type
  Failure : Type
  Work : Back → Type
  encode : Front → Input → Request
  accept : (rev : Back) → Request → Work rev
  serve : (rev : Back) → Work rev → Reply
  decode : Front → Reply → Except Failure Answer

structure Envelope (p : Protocol) (Tab : Type) where
  id : Nat
  tab : Tab
  front : p.Front
  input : p.Input
  request : p.Request

structure InFlight (p : Protocol) (Tab : Type) where
  envelope : Envelope p Tab
  backend : p.Back
  work : p.Work backend

structure Receipt (p : Protocol) (Tab : Type) where
  id : Nat
  tab : Tab
  front : p.Front
  backend : p.Back
  input : p.Input
  outcome : Except p.Failure p.Answer

def InFlight.finish (job : InFlight p Tab) : Receipt p Tab :=
  { id := job.envelope.id, tab := job.envelope.tab, front := job.envelope.front,
    backend := job.backend, input := job.envelope.input,
    outcome := p.decode job.envelope.front (p.serve job.backend job.work) }

structure State (p : Protocol) (Place Tab : Type) where
  clients : Distribution.State Place Tab p.Front
  servers : Distribution.State Unit Unit p.Back
  nextId : Nat := 0
  queued : List (Envelope p Tab) := []
  active : List (InFlight p Tab) := []

inductive Command (p : Protocol) where
  | publishFront (rev : p.Front)
  | publishBack (rev : p.Back)
  | installBack (rev : p.Back)
  | routeTo (rev : p.Back)
  | withdrawBack (rev : p.Back)

inductive ClientAction (p : Protocol) (Place Tab : Type) where
  | install (place : Place) (rev : p.Front)
  | activate (place : Place) (rev : p.Front)
  | launch (place : Place) (tab : Tab)
  | close (tab : Tab)
  | reload (tab : Tab)

inductive Traffic (p : Protocol) (Tab : Type) where
  | send (tab : Tab) (input : p.Input)
  /-- The scheduler can deliver any queued request. -/
  | dispatch (index : Nat)
  /-- In-flight handlers may complete in any order. -/
  | complete (index : Nat)

inductive Event (p : Protocol) (Place Tab : Type) where
  | command (cmd : Command p) (accepted : Bool)
  | client (action : ClientAction p Place Tab)
  | sent (envelope : Envelope p Tab)
  | routed (id : Nat) (backend : p.Back)
  | completed (receipt : Receipt p Tab)

inductive Capability (p : Protocol) (Tab : Type) : Type → Type where
  | command (cmd : Command p) : Capability p Tab Bool
  | selectedBackend : Capability p Tab (Option p.Back)
  | runningFrontend (tab : Tab) : Capability p Tab (Option p.Front)

variable {p : Protocol} {Place Tab : Type}
  [DecidableEq Place] [DecidableEq Tab] [DecidableEq p.Front] [DecidableEq p.Back]

def State.empty : State p Place Tab :=
  ⟨Distribution.empty, Distribution.empty, 0, [], []⟩

private def State.serverCommand (s : State p Place Tab) (cmd : Distribution.Command Unit p.Back) :
    Option (State p Place Tab) := do
  let servers ← Distribution.apply s.servers cmd
  return {s with servers}

/-- The operator controls publication and the backend route. Activating a
    frontend on a user's device requires a separate ClientAction. -/
def State.command (s : State p Place Tab) : Command p → Option (State p Place Tab)
  | .publishFront r => do
    let clients ← Distribution.apply s.clients (.publish r)
    return {s with clients}
  | .publishBack r => s.serverCommand (.publish r)
  | .installBack r => s.serverCommand (.install () r)
  | .routeTo r => s.serverCommand (.activate () r)
  | .withdrawBack r => s.serverCommand (.withdraw () r)

def State.clientAction (s : State p Place Tab) (action : ClientAction p Place Tab) :
    Option (State p Place Tab) := do
  let clients ← match action with
    | .install place rev => Distribution.apply s.clients (.install place rev)
    | .activate place rev => Distribution.apply s.clients (.activate place rev)
    | .launch place tab => Distribution.launch s.clients place tab
    | .close tab => do
      guard (s.clients.running tab).isSome
      pure (Distribution.stop s.clients tab)
    | .reload tab => do
      let (place, _) ← s.clients.running tab
      Distribution.launch (Distribution.stop s.clients tab) place tab
  return {s with clients}

def State.traffic (s : State p Place Tab) (action : Traffic p Tab) :
    Option (Event p Place Tab × State p Place Tab) := do
  match action with
  | .send tab input =>
    let (_, front) ← s.clients.running tab
    let request : Envelope p Tab := ⟨s.nextId, tab, front, input, p.encode front input⟩
    return (.sent request, {s with nextId := s.nextId+1, queued := s.queued ++ [request]})
  | .dispatch i =>
    let request ← s.queued[i]?
    let backend ← s.servers.selected ()
    let job : InFlight p Tab := ⟨request, backend, p.accept backend request.request⟩
    return (.routed request.id backend, {s with queued := s.queued.eraseIdx i, active := s.active ++ [job]})
  | .complete i =>
    let job ← s.active[i]?
    return (.completed job.finish, {s with active := s.active.eraseIdx i})

def handler : ObservedHandler (Capability p Tab) (State p Place Tab) (Event p Place Tab) :=
  fun op s => match op with
    | .command cmd =>
      match s.command cmd with
      | some s' => (true, [.command cmd true], s')
      | none => (false, [.command cmd false], s)
    | .selectedBackend => (s.servers.selected (), [], s)
    | .runningFrontend tab => ((s.clients.running tab).map Prod.snd, [], s)

def platform (initial : State p Place Tab → Prop)
    (userMay : ClientAction p Place Tab → Prop) :
    Platform (Capability p Tab) (State p Place Tab) (Event p Place Tab) where
  initial := initial
  perform := fun op w value events next => handler op w = (value, events, next)
  application := fun w events next =>
    ∃ action event, w.traffic action = some (event, next) ∧ events = [event]
  environment := fun w events sig next =>
    ∃ action, userMay action ∧ w.clientAction action = some next ∧ events = [.client action] ∧ sig = .preserve

theorem handlerAgrees (initial : State p Place Tab → Prop) (userMay : ClientAction p Place Tab → Prop) :
    ObservedHandler.agrees handler (platform initial userMay) := fun _ _ => rfl

omit [DecidableEq Tab] in
/-- A successful cutover only changes routing for requests dispatched later.
    Both the queued wire payloads and already accepted backend work are preserved. -/
theorem routePreservesRequests {s t : State p Place Tab} (switched : s.command (.routeTo rev) = some t) :
    t.queued = s.queued ∧ t.active = s.active ∧ t.clients.running = s.clients.running := by
  unfold State.command State.serverCommand at switched
  cases h : Distribution.apply s.servers (.activate () rev) <;> simp [h] at switched
  subst t
  exact ⟨rfl, rfl, rfl⟩

end PddEvolution.Routing
