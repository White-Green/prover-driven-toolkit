import PddEvolution.Controller

namespace PddEvolution.ReplicatedConfig

/-- Provider contract for a versioned configuration with asynchronous reads.
    A conditional request compares its generation when it actually takes
    effect. Providers with only a preflight read require a weaker contract. -/
structure Snapshot (Value : Type) where
  generation : Nat
  value : Value
deriving DecidableEq, Repr

structure Request (Value : Type) where
  expected : Option Nat
  value : Value
deriving DecidableEq, Repr

structure State (Node Value : Type) where
  current : Snapshot Value
  replica : Node → Snapshot Value
  pending : List (Request Value)

inductive Reply where
  | accepted
  | unknown
deriving DecidableEq, Repr

inductive Effect (Node Value : Type) : Type → Type where
  | read (node : Node) : Effect Node Value (Snapshot Value)
  | submit (request : Request Value) : Effect Node Value Reply

inductive Event (Node Value : Type) where
  | read (node : Node) (snapshot : Snapshot Value)
  | submitted (request : Request Value) (reply : Reply)
  | delivered (request : Request Value) (applied : Bool)
  | propagated (node : Node) (snapshot : Snapshot Value)
deriving DecidableEq, Repr

variable {N V : Type}

def apply (request : Request V) (s : Snapshot V) : Bool × Snapshot V :=
  if request.expected.all (· == s.generation) then (true, ⟨s.generation + 1, request.value⟩)
  else (false, s)

theorem stale_request_preserves (generation : Nat) (value : V) (s : Snapshot V)
    (stale : generation ≠ s.generation) : apply ⟨some generation, value⟩ s = (false, s) := by
  simp [apply, stale]

/-- A lost response permits both outcomes. The caller observes the same reply
    whether the request was discarded or enqueued for later delivery. -/
inductive Perform : {α : Type} → Effect N V α → State N V → α →
    List (Event N V) → State N V → Prop where
  | read (s : State N V) (n : N) :
      Perform (.read n) s (s.replica n) [.read n (s.replica n)] s
  | enqueued (s : State N V) (req : Request V) (reply : Reply) :
      Perform (.submit req) s reply [.submitted req reply] {s with pending := req :: s.pending}
  | dropped (s : State N V) (req : Request V) :
      Perform (.submit req) s .unknown [.submitted req .unknown] s

inductive External [DecidableEq N] :
    State N V → List (Event N V) → Signal → State N V → Prop where
  | deliver (s : State N V) (left right : List (Request V)) (req : Request V)
      (queued : s.pending = left ++ req :: right) :
      External s [.delivered req (apply req s.current).1] .preserve
        {s with pending := left ++ right, current := (apply req s.current).2}
  | propagate (s : State N V) (node : N) :
      External s [.propagated node s.current] .preserve
        {s with replica := fun n => if n = node then s.current else s.replica n}
  | restart (s : State N V) : External s [] .restart s

def platform [DecidableEq N] (initial : State N V → Prop)
    (application : State N V → List (Event N V) → State N V → Prop) :
    Platform (Effect N V) (State N V) (Event N V) where
  initial := initial
  perform := Perform
  environment := External
  application := application

end PddEvolution.ReplicatedConfig
