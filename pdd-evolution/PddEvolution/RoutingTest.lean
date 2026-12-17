import PddEvolution.Adapters.Routing

namespace PddEvolution.RoutingTest

open Routing

inductive Front where | legacy | current
  deriving DecidableEq, Repr

inductive Back where | legacy | bridge | current
  deriving DecidableEq, Repr

inductive Failure where | unsupported | malformed
  deriving DecidableEq, Repr

/-- Preview which permission bits the service will grant. Both revisions
    implement the same policy using distinct binary request and reply formats. -/
def grant (requested : UInt8) : UInt8 := requested &&& 0x3f

def encode : Front → UInt8 → List UInt8
  | .legacy, bits => [0x10, bits]
  | .current, bits => [0x20, 0x01, bits]

inductive NewWork where
  | preview (bits : UInt8)
  | reject

def Work : Back → Type
  | .legacy => Option UInt8
  | .bridge => Option (Front × UInt8)
  | .current => NewWork

def accept : (back : Back) → List UInt8 → Work back
  | .legacy, [0x10, bits] => some bits
  | .legacy, _ => none
  | .bridge, [0x10, bits] => some (.legacy, bits)
  | .bridge, [0x20, 0x01, bits] => some (.current, bits)
  | .bridge, _ => none
  | .current, [0x20, 0x01, bits] => .preview bits
  | .current, _ => .reject

def serve : (back : Back) → Work back → List UInt8
  | .legacy, some bits => [0x11, grant bits]
  | .bridge, some (.legacy, bits) => [0x11, grant bits]
  | .bridge, some (.current, bits) => [0x21, 0x01, grant bits]
  | .current, .preview bits => [0x21, 0x01, grant bits]
  | .legacy, none | .bridge, none | .current, .reject => [0xff]

def decode : Front → List UInt8 → Except Failure UInt8
  | _, [0xff] => .error .unsupported
  | .legacy, [0x11, bits] => .ok bits
  | .current, [0x21, 0x01, bits] => .ok bits
  | _, _ => .error .malformed

abbrev wire : Protocol where
  Front := Front
  Back := Back
  Input := UInt8
  Request := List UInt8
  Reply := List UInt8
  Answer := UInt8
  Failure := Failure
  Work := Work
  encode := encode
  accept := accept
  serve := serve
  decode := decode

def roundTrip (front : Front) (back : Back) (bits : UInt8) : Except Failure UInt8 :=
  decode front (serve back (accept back (encode front bits)))

theorem bridgeMeetsContract (front : Front) (bits : UInt8) :
    roundTrip front .bridge bits = .ok (grant bits) := by cases front <;> rfl

example (bits : UInt8) :
    roundTrip .legacy .legacy bits = .ok (grant bits) ∧
    roundTrip .current .current bits = .ok (grant bits) ∧
    roundTrip .current .legacy bits = .error .unsupported ∧
    roundTrip .legacy .current bits = .error .unsupported := ⟨rfl, rfl, rfl, rfl⟩

example : decode .current [0x11, 0x07] = .error .malformed := rfl

inductive Tab where | old | fresh
  deriving DecidableEq, Repr

abbrev World := State wire Unit Tab
abbrev Notice := Event wire Unit Tab

def host := Routing.platform (p := wire) (Place := Unit) (Tab := Tab)
  (fun w => w = State.empty) (fun _ => True)

inductive TurnSpec where
  | operator (cmd : Command wire)
  | user (action : ClientAction wire Unit Tab)
  | traffic (action : Traffic wire Tab)

/-- Rejected operator commands invalidate a planned execution. The actual
    handler also reports the refused command as an observable event. -/
def enact (w : World) : TurnSpec → Option (List Notice × World)
  | .operator cmd => do
    let (accepted, events, next) := Routing.handler (.command cmd) w
    guard accepted
    return (events, next)
  | .user action => do
    let next ← w.clientAction action
    return ([.client action], next)
  | .traffic action => do
    let (event, next) ← w.traffic action
    return ([event], next)

theorem userActionIsEnvironmental {w t : World} (ok : w.clientAction a = some t) :
    host.environment w [.client a] .preserve t := ⟨a, trivial, ok, rfl, rfl⟩

theorem trafficIsApplication {w t : World} (ok : w.traffic a = some (e,t)) :
    host.application w [e] t := ⟨a, e, ok, rfl⟩

example : ObservedHandler.agrees (Routing.handler (p := wire) (Place := Unit) (Tab := Tab)) host :=
  Routing.handlerAgrees (p := wire) _ _

def execute (w : World) : List TurnSpec → Option (List Notice × World)
  | [] => some ([], w)
  | step :: rest => do
    let (events, next) ← enact w step
    let (following, final) ← execute next rest
    return (events ++ following, final)

def baseline : List TurnSpec := [
  .operator (.publishBack .legacy), .operator (.installBack .legacy), .operator (.routeTo .legacy),
  .operator (.publishFront .legacy), .user (.install () .legacy), .user (.activate () .legacy),
  .user (.launch () .old)]

def newFrontend : List TurnSpec := [
  .operator (.publishFront .current), .user (.install () .current), .user (.activate () .current),
  .user (.launch () .fresh)]

def route (back : Back) : List TurnSpec := [
  .operator (.publishBack back), .operator (.installBack back), .operator (.routeTo back)]

def observations (steps : List TurnSpec) :
    Option (List (Nat × Tab × Front × Back × UInt8 × Except Failure UInt8)) := do
  let (events, _) ← execute State.empty steps
  return events.filterMap fun
    | .completed r => some (r.id, r.tab, r.front, r.backend, r.input, r.outcome)
    | _ => none

-- Requests 0 and 1 are sent before the backend change. Request 0 is already
-- accepted by the old backend. Request 1 is overtaken in the queue by 2.
-- The original tab issues request 3 after the newer frontend is selected.
-- Pending work survives switching to the final server and reloading the tab.
def bridgedRollout : List TurnSpec :=
  baseline ++ [.traffic (.send .old 0xc5), .traffic (.dispatch 0), .traffic (.send .old 0xa6)] ++
  route .bridge ++ newFrontend ++ [
    .traffic (.send .fresh 0x47), .traffic (.dispatch 1), .traffic (.dispatch 0),
    .traffic (.send .old 0xc8), .traffic (.dispatch 0), .user (.reload .old)] ++
  route .current ++ [
    .operator (.withdrawBack .legacy), .operator (.withdrawBack .bridge),
    .traffic (.complete 1), .traffic (.complete 0), .traffic (.complete 1), .traffic (.complete 0),
    .traffic (.send .old 0xe9), .traffic (.dispatch 0), .traffic (.complete 0)]

example : observations bridgedRollout = some [
    (2, .fresh, .current, .bridge, 0x47, .ok 7),
    (0, .old, .legacy, .legacy, 0xc5, .ok 5),
    (3, .old, .legacy, .bridge, 0xc8, .ok 8),
    (1, .old, .legacy, .bridge, 0xa6, .ok 38),
    (4, .old, .current, .current, 0xe9, .ok 41)] := rfl

-- Publishing the frontend first allows a user to activate it immediately.
-- Installing the bridge after dispatch cannot change the pinned legacy job.
def prematureActivation : List TurnSpec :=
  baseline ++ newFrontend ++ [.traffic (.send .fresh 0x47), .traffic (.dispatch 0)] ++
  route .bridge ++ [.traffic (.complete 0)]

example : observations prematureActivation = some [
    (0, .fresh, .current, .legacy, 0x47, .error .unsupported)] := rfl

-- Conversely, a published frontend with no user activation can coexist with
-- the old route; a refused installation or activation cannot create a job.
example : observations (baseline ++ [.operator (.publishFront .current),
    .traffic (.send .old 0xc5), .traffic (.dispatch 0), .traffic (.complete 0)]) =
    some [(0, .old, .legacy, .legacy, 0xc5, .ok 5)] := rfl

example : (Routing.handler (p := wire) (Place := Unit) (.command (.routeTo .bridge))
    (State.empty : World)).1 = false := rfl
example : (execute State.empty [.user (.install () .current)]).isNone := rfl
example : (execute State.empty [.operator (.publishFront .current),
    .user (.activate () .current)]).isNone := rfl

end PddEvolution.RoutingTest
