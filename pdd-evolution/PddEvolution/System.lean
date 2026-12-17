import Std

namespace PddEvolution

universe u v

structure System (State : Type u) (Event : Type v) where
  initial : State → Prop
  step : State → Event → State → Prop

variable {S : Type u} {E : Type v} {sys : System S E}

/-- Finite prefixes include a system which has not yet made its first move. -/
inductive Prefix (sys : System S E) : S → List E → S → Prop where
  | nil (s) : Prefix sys s [] s
  | cons (step : sys.step a e b) (tail : Prefix sys b es c) : Prefix sys a (e :: es) c

theorem Prefix.append (first : Prefix sys a xs b) (second : Prefix sys b ys c) :
    Prefix sys a (xs ++ ys) c := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

def Reachable (sys : System S E) (s : S) : Prop :=
  ∃ a events, sys.initial a ∧ Prefix sys a events s

theorem Reachable.next (reachable : Reachable sys a) (step : sys.step a e b) :
    Reachable sys b := by
  obtain ⟨start, xs, initial, path⟩ := reachable
  exact ⟨start, xs ++ [e], initial, path.append (.cons step (.nil b))⟩

theorem Prefix.invariant {P : S → Prop} (path : Prefix sys a es b)
    (initial : P a) (preserve : ∀ {s e t}, P s → sys.step s e t → P t) : P b := by
  induction path with
  | nil => exact initial
  | cons step _ ih => exact ih (preserve initial step)

/-- State-bearing prefixes distinguish two executions with identical events. -/
inductive Walk (sys : System S E) : S → List (E × S) → Prop where
  | nil (s) : Walk sys s []
  | cons (step : sys.step a e b) (tail : Walk sys b steps) : Walk sys a ((e, b) :: steps)

def endState (start : S) : List (E × S) → S
  | [] => start
  | (_, next) :: rest => endState next rest

theorem Walk.toPrefix (walk : Walk sys a steps) :
    Prefix sys a (steps.map Prod.fst) (endState a steps) := by
  induction walk with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step ih

theorem Prefix.exists_walk (path : Prefix sys a es b) :
    ∃ steps, Walk sys a steps ∧ steps.map Prod.fst = es ∧ endState a steps = b := by
  induction path with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | @cons a e b es c step _ ih =>
    obtain ⟨xs, walk, rfl, rfl⟩ := ih
    exact ⟨(e,b) :: xs, .cons step walk, rfl, rfl⟩

def DeadEnd (sys : System S E) (s : S) : Prop := ∀ e t, ¬ sys.step s e t

structure InfiniteRun (sys : System S E) where
  state : Nat → S
  event : Nat → E
  valid : ∀ n, sys.step (state n) (event n) (state (n+1))

inductive MaximalRun (sys : System S E) (start : S) where
  | finite (steps : List (E × S)) (valid : Walk sys start steps)
      (ended : DeadEnd sys (endState start steps))
  | infinite (run : InfiniteRun sys) (starts : run.state 0 = start)

def MaximalRun.extendsWalk (run : MaximalRun sys start) (steps : List (E × S)) : Prop :=
  match run with
  | .finite entire _ _ => ∃ rest, entire = steps ++ rest
  | .infinite stream _ =>
    ∀ (i : Nat) (h : i < steps.length), steps[i] = (stream.event i, stream.state (i+1))

private theorem Walk.headStep (walk : Walk sys a ((e, b) :: xs)) : sys.step a e b := by
  cases walk; assumption

private theorem Walk.remaining (walk : Walk sys a ((e, b) :: xs)) : Walk sys b xs := by
  cases walk; assumption

private def InfiniteRun.prependStep (step : sys.step a e b)
    (tail : InfiniteRun sys) (joins : tail.state 0 = b) :
    {stream : InfiniteRun sys // stream.state 0 = a} :=
  ⟨{ state := fun | 0 => a | n+1 => tail.state n
     event := fun | 0 => e | n+1 => tail.event n
     valid := fun | 0 => by change sys.step a e (tail.state 0); rwa [joins]
                  | n+1 => tail.valid n }, rfl⟩

/-- Resume an exact finite execution with an infinite suffix. Recursion on
    the explicit state-bearing list keeps states and events executable. -/
def Walk.prependInfinite {start : S} {steps : List (E × S)}
    (w : Walk sys start steps) (tail : InfiniteRun sys) (joins : tail.state 0 = endState start steps) :
    {stream : InfiniteRun sys // stream.state 0 = start} :=
  match steps with
  | [] => ⟨tail, joins⟩
  | (_, _) :: rest =>
    let suffix := Walk.prependInfinite (steps := rest) w.remaining tail joins
    InfiniteRun.prependStep w.headStep suffix.val suffix.property

theorem Walk.prependInfinite_state_add {start : S} {steps : List (E × S)}
    (w : Walk sys start steps) (tail : InfiniteRun sys) (joins : tail.state 0 = endState start steps)
    (n : Nat) : (w.prependInfinite tail joins).val.state (steps.length + n) = tail.state n := by
  induction steps generalizing start with
  | nil => simp [prependInfinite]
  | cons entry rest ih =>
    obtain ⟨e, b⟩ := entry
    simpa only [List.length_cons, Nat.succ_add, prependInfinite, InfiniteRun.prependStep]
      using ih w.remaining joins

theorem Walk.prependInfinite_event_add {start : S} {steps : List (E × S)}
    (w : Walk sys start steps) (tail : InfiniteRun sys) (joins : tail.state 0 = endState start steps)
    (n : Nat) : (w.prependInfinite tail joins).val.event (steps.length + n) = tail.event n := by
  induction steps generalizing start with
  | nil => simp [prependInfinite]
  | cons entry rest ih =>
    obtain ⟨e, b⟩ := entry
    simpa only [List.length_cons, Nat.succ_add, prependInfinite, InfiniteRun.prependStep]
      using ih w.remaining joins

theorem Walk.prependInfinite_extends {start : S} {steps : List (E × S)}
    (w : Walk sys start steps) (tail : InfiniteRun sys) (joins : tail.state 0 = endState start steps) :
    (MaximalRun.infinite (w.prependInfinite tail joins).val (w.prependInfinite tail joins).property).extendsWalk steps := by
  change ∀ i (hi : i < steps.length), _ = _
  induction steps generalizing start with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
  | cons entry rest ih =>
    obtain ⟨e, b⟩ := entry
    intro i hi
    cases i with
    | zero =>
      change (e,b) = (e, (w.remaining.prependInfinite tail joins).val.state 0)
      rw [(w.remaining.prependInfinite tail joins).property]
    | succ j =>
      exact ih w.remaining joins j (Nat.lt_of_succ_lt_succ hi)

end PddEvolution
