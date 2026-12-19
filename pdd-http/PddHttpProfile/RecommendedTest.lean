import PddHttpProfile.Recommended

/-! Compile-time checks. Two independently running servers may both observe
    the last unit of inventory. Each individual operation obeys its store
    contract, but publishing two receipts has no legal serial explanation. -/

namespace PddHttp.RecommendedTest
open PddCore History

inductive StoreOp : Type → Type where
  | read : StoreOp Bool
  | sell : StoreOp Unit
  | take : StoreOp Bool

def store : ProtocolSemantics StoreOp where
  State := Bool
  Event := Unit
  step := fun _ op before result after events =>
    match op with
    | .read => result = before ∧ after = before ∧ events = []
    | .sell => after = false ∧ events = [()]
    | .take => result = before ∧ after = false ∧ events = if before then [()] else []

/-- Failed primitives may have rolled back, or applied their writes before
    the adapter lost the acknowledgement. -/
abbrev failure : Failed store := fun ctx {_} op before after events =>
  (after = before ∧ events = []) ∨ ∃ value, store.step ctx op before value after events

def ifAvailable : Bool → EffectProgram StoreOp Bool
  | false => .pure false
  | true => .call .sell (fun _ => .pure true)

def checkout : Dispatch Unit Bool StoreOp :=
  fun _ => .call .read ifAvailable

def accept : Transaction Unit Bool Bool Unit :=
  fun _ before out after events =>
    out = before ∧ after = false ∧ events = if before then [()] else []

def first : Call Unit := ⟨⟨0, 10, 1, .application, none⟩, ()⟩
def second : Call Unit := ⟨⟨1, 20, 2, .application, none⟩, ()⟩

def trace : List (Observation Unit Bool Unit) :=
  [.invoke first, .invoke second, .effect 1 (), .effect 0 (), .reply 1 true, .reply 0 true]

theorem race : Run store failure checkout (fun _ _ _ => False) 0 [] true trace false := by
  refine .invoke 10 1 () (.invoke 20 2 () ?_)
  refine .perform [] [(first, checkout first)] second .read ifAvailable true
    (events := []) (middle := true) ⟨rfl, rfl, rfl⟩ ?_
  refine .perform [(second, ifAvailable true)] [] first .read ifAvailable true
    (events := []) (middle := true) ⟨rfl, rfl, rfl⟩ ?_
  refine .perform (ops := store) [] [(first, ifAvailable true)] second .sell (fun _ => .pure true) ()
    (events := [()]) (middle := false) (tail := [.effect 0 (), .reply 1 true, .reply 0 true])
    ⟨rfl, rfl⟩ ?_
  refine .perform (ops := store) [(second, .pure true)] [] first .sell (fun _ => .pure true) ()
    (events := [()]) (middle := false) (tail := [.reply 1 true, .reply 0 true]) ⟨rfl, rfl⟩ ?_
  exact .reply [] [(first, .pure true)] second true (.reply [] [] first true .stop)

def receipts : List (Observation Unit Bool Unit) → Nat
  | [] => 0
  | .effect _ _ :: tail => receipts tail + 1
  | _ :: tail => receipts tail

theorem conserved (run : Serial accept n frames stock events final) :
    receipts events + final.toNat = stock.toNat := by
  induction run with
  | stop => exact Nat.zero_add _
  | invoke _ _ _ _ ih | reply _ _ _ _ _ ih | restart _ _ ih | fail _ _ _ _ _ ih => exact ih
  | recover _ ih => exact ih
  | external _ impossible _ _ => contradiction
  | commit left right c out step rest ih =>
    rcases step with ⟨rfl, rfl, rfl⟩
    cases out <;> simp [publish, receipts] at ih ⊢
    all_goals simp [ih.1, ih.2]

theorem doubleSaleRejected :
    ¬ Linearizable store failure checkout (fun _ _ _ => False) (· = true) Eq accept := by
  intro certificate
  obtain ⟨s, serial, same⟩ := certificate.2.2 true true rfl rfl trace false race
  subst s
  have impossible := conserved serial
  contradiction

/-- The same abstract sale is implementable as a single store action, even if
    either process dies after publishing the receipt and before responding. -/
def atomicCheckout : Dispatch Unit Bool StoreOp := fun _ => .call .take .pure

theorem atomicCheckoutAccepted :
    Linearizable store failure atomicCheckout (fun _ => Eq) (fun _ => True) Eq accept ∧
      CanServe store failure atomicCheckout (fun _ => True) := by
  apply atomicLinearizable store failure (fun _ : Call Unit => .take)
  · exact ⟨true, trivial⟩
  · exact fun w _ => ⟨w, rfl⟩
  · intro _ w _
    change Bool at w
    exact ⟨w, false, if w then [()] else [], rfl, rfl, rfl⟩
  · exact fun _ _ _ _ h r => h.trans r
  · intro c s w out w' events repr step
    subst s
    exact ⟨w', step, rfl⟩
  · intro c s w w' events repr failed
    subst s
    rcases failed with ⟨rfl, rfl⟩ | ⟨out, step⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨out, w', step, rfl⟩

example : Serial accept 0 [] true [.invoke first, .effect 0 (), .restart 10] false := by
  have lost : Run store failure atomicCheckout (fun _ => Eq) 0 [] true
      [.invoke first, .effect 0 (), .restart 10] false :=
    .invoke 10 1 () (.perform (ops := store) [] [] first .take .pure true
      (events := [()]) (tail := [.restart 10]) (middle := false)
      ⟨rfl, rfl, rfl⟩ (.restart 10 rfl .stop))
  obtain ⟨_, serial, rfl⟩ := atomicCheckoutAccepted.1.2.2 true true trivial rfl _ _ lost
  exact serial

/-- Losing the stock without emitting the required receipt cannot be hidden
    by returning an outer adapter error. -/
example : ¬ Linearizable store (fun _ {_} _ _ _ _ => True) atomicCheckout
    (fun _ => Eq) (fun _ => True) Eq accept := by
  intro certificate
  have corrupt : Run store (fun _ {_} _ _ _ _ => True) atomicCheckout (fun _ => Eq)
      0 [] true [.invoke first, .failed 0] false :=
    .invoke 10 1 () (.fail (ops := store) [] [] first .take .pure
      (middle := false) (events := []) trivial .stop)
  obtain ⟨_, serial, rfl⟩ := certificate.2.2 true true trivial rfl _ _ corrupt
  have impossible := conserved serial
  contradiction

/-- A release cut may leave both an uncommitted request and a committed
    one whose response is still pending. The successor inherits those exact
    slots and uses the next unused invocation id. -/
def handoff (n : Nat) (pending : List (Slot Unit Bool)) : Prop :=
  n = 2 ∧ pending = [(second, none), (first, some true)]

example : SerialTo (fun _ _ _ => False) accept handoff 0 [] true
    [.invoke first, .invoke second, .effect 0 ()] false :=
  .invoke 10 1 () (.invoke 20 2 ()
    (.commit [(second, none)] [] first true (events := [()]) (tail := []) (middle := false)
      ⟨rfl, rfl, rfl⟩ (.stop ⟨rfl, rfl⟩)))

/-- A recovery loses pending calls, not their already committed writes
    or the invocation allocator. A later restock needs an external rule. -/
def restock : Bool → Unit → Bool → Prop := fun s _ t => s = false ∧ t = true

def recovery : List (Observation Unit Bool Unit) :=
  [.invoke first, .effect 0 (), .recovered, .external (), .invoke second, .effect 1 (), .reply 1 true]

example : SerialWith restock accept 0 [] true recovery false := by
  refine .invoke 10 1 () (.commit [] [] first true (middle := false) (events := [()])
    (tail := [.recovered, .external (), .invoke second, .effect 1 (), .reply 1 true])
    ⟨rfl, rfl, rfl⟩ ?_)
  refine .recover (.external () (middle := true) ⟨rfl, rfl⟩ (.invoke 20 2 () ?_))
  exact .commit [] [] second true (middle := false) (events := [()]) (tail := [.reply 1 true])
    ⟨rfl, rfl, rfl⟩ (.reply [] [] second true .stop)

example : ¬ Serial accept 0 [] true recovery false := by
  intro serial
  have impossible := conserved serial
  contradiction

open Std.Http

def route (method : Method) (_ : RequestTarget) : Option Unit :=
  if method == .get then some () else none

def decode (raw : Request String) :
    Except String (Option Unit × Request (Option Unit)) := do
  let op := route raw.line.method raw.line.uri
  match op with
  | some () =>
    if !raw.body.isEmpty then throw "GET does not accept a body"
    pure (op, { line := raw.line, body := some () })
  | none => pure (op, { line := raw.line, body := none })

def health : StatusSpec Unit where
  endpoint := fun _ _ status => status = .noContent
  encode := fun _ result => .ok { line := { status := result.response }, body := ByteArray.empty }
  Endpoint := Unit
  endpointOf := id
  operation := route
  decode := decode
  decoded := by pdd_verify_decoding decode route
  unrecognized := by
    intro raw h
    simp only [decode, h]
    rfl

/-- A generated branch cannot return a successful decode without an input
    for the matched operation. -/
def misplaced (raw : Request String) :
    Except String (Option Unit × Request (Option Unit)) := do
  let op := route raw.line.method raw.line.uri
  pure (op, { line := raw.line, body := none })

example : ¬ (∀ raw op req, misplaced raw = .ok (op, req) →
    op = route raw.line.method raw.line.uri ∧ req.line = raw.line ∧ req.body.map id = op) := by
  intro accepted
  let get : Request String :=
    { line := { method := .get, uri := .parse! "/", version := .v11 }, body := "" }
  have impossible : (none : Option Unit) = some () := (accepted get _ _ rfl).2.2
  contradiction

def ok : StatusSpec.Program Unit StoreOp := fun _ => .pure (.ok { response := .noContent })

theorem recommendedHolds : health.Obligations spec_recommended ok :=
  health.certify _ _ fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

example : health.Claim ok spec_linearizability :=
  recommendedHolds.required _ (by simp [spec_recommended])

example : health.Obligations [spec_atomicity, spec_progress] ok :=
  health.certify _ _ recommendedHolds.contract

example : ¬ health.Obligations [] (fun _ => (EffectProgram.pure (.ok { response := .ok }) :
    EffectProgram StoreOp StatusSpec.Output)) := by
  intro wronglyAccepted
  obtain ⟨status, _, eq, h, _⟩ := wronglyAccepted.contract ()
  cases eq
  contradiction

end PddHttp.RecommendedTest
