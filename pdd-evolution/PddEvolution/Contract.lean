import PddEvolution.System

namespace PddEvolution

universe u v w
variable {S : Type u} {E : Type v} {O : Type w} {sys : System S E}

/-- Check the public transcript at every finite cut, including cuts inside the update. -/
def Safety (sys : System S E) (observe : E → List O) (allowed : List O → Prop) : Prop :=
  ∀ a es b, sys.initial a → Prefix sys a es b → allowed (es.flatMap observe)

/-- If an action stays enabled from some point onward, it eventually gets a turn.
    The action of interest can belong to the scheduler or to an external provider. -/
def WeakFair (stream : InfiniteRun sys) (enabled : S → Prop) (taken : S → E → S → Prop) : Prop :=
  ∀ n, (∀ k, n ≤ k → enabled (stream.state k)) →
    ∃ k, n ≤ k ∧ taken (stream.state k) (stream.event k) (stream.state (k+1))

structure ProgressPolicy (sys : System S E) where
  assumeStart : S → Prop
  fair : InfiniteRun sys → Prop
  target : S → Prop
  permittedExit : S → Prop

/-- A finite deadlock participates even if no future environment event occurs. -/
def MaximalRun.fairFor (run : MaximalRun sys start) (p : ProgressPolicy sys) : Prop :=
  match run with
  | .finite .. => True
  | .infinite stream _ => p.fair stream

def MaximalRun.eventually (run : MaximalRun sys start) (p : S → Prop) : Prop :=
  match run with
  | .finite steps _ _ => ∃ s, s ∈ start :: steps.map Prod.snd ∧ p s
  | .infinite stream _ => ∃ n, p (stream.state n)

def MaximalRun.eventuallyAlways (run : MaximalRun sys start) (p : S → Prop) : Prop :=
  match run with
  | .finite steps _ _ => p (endState start steps)
  | .infinite stream _ => ∃ n, ∀ k, n ≤ k → p (stream.state k)

def Progress (sys : System S E) (p : ProgressPolicy sys) : Prop :=
  ∀ start, sys.initial start → p.assumeStart start → ∀ run : MaximalRun sys start,
    run.fairFor p → run.eventually (fun s => p.target s ∨ p.permittedExit s)

/-- A finite rank may be reset during failures. Once the environment
    stabilizes, recurrent service that strictly decreases positive ranks
    forces an observation with rank zero. -/
theorem recurrentDescent (rank : Nat → Nat) (first : Nat)
    (bounded : ∀ k, first ≤ k → rank (k+1) ≤ rank k)
    (served : ∀ n, first ≤ n → ∃ k, n ≤ k ∧ (rank k = 0 ∨ rank (k+1) < rank k)) :
    ∃ k, first ≤ k ∧ rank k = 0 := by
  have monotone (a b : Nat) (h : first ≤ a) (le : a ≤ b) : rank b ≤ rank a := by
    induction le with
    | refl => exact Nat.le_refl _
    | step le ih => exact Nat.le_trans (bounded _ (Nat.le_trans h le)) ih
  have desc (fuel n : Nat) (h : first ≤ n) (limit : rank n ≤ fuel) : ∃ k, first ≤ k ∧ rank k = 0 := by
    induction fuel generalizing n with
    | zero => exact ⟨n,h,by omega⟩
    | succ fuel ih =>
      obtain ⟨k, bound, zero | lower⟩ := served n h
      · exact ⟨k,Nat.le_trans h bound,zero⟩
      · have := monotone n k h bound
        exact ih (k+1) (by omega) (by omega)
  exact desc _ first (Nat.le_refl _) (Nat.le_refl _)

/-- The target must persist on a suffix, or a policy-permitted exit must persist.
    Alternating indefinitely between the two cannot certify stable retirement. -/
def StableProgress (sys : System S E) (p : ProgressPolicy sys) : Prop :=
  ∀ start, sys.initial start → p.assumeStart start → ∀ run : MaximalRun sys start,
    run.fairFor p → run.eventuallyAlways p.target ∨ run.eventuallyAlways p.permittedExit

/-- Rule out an empty initial domain and fairness assumptions that exclude every
    continuation of a possible finite run. Prefixes carry the actual states even
    when several choices emit the same observation. -/
def Nonvacuous (sys : System S E) (p : ProgressPolicy sys) : Prop :=
  (∃ s, sys.initial s ∧ p.assumeStart s) ∧
  ∀ s, sys.initial s → p.assumeStart s → ∀ steps, Walk sys s steps →
    ∃ run : MaximalRun sys s, run.extendsWalk steps ∧ run.fairFor p

structure UpdateCertificate (sys : System S E) (observe : E → List O)
    (allowed : List O → Prop) (p : ProgressPolicy sys) : Prop where
  safe : Safety sys observe allowed
  nonvacuous : Nonvacuous sys p
  progress : Progress sys p

/-- Relate independently quantified executions, for example two initial secrets
    with equal public inputs. The policy specifies the coupling and public view. -/
def Hypercontract (sys : System S E) (Index : Type w)
    (assumptions guarantees :
      (start : Index → S) → ((i : Index) → MaximalRun sys (start i)) → Prop) : Prop :=
  ∀ start runs, (∀ i, sys.initial (start i)) → assumptions start runs → guarantees start runs

end PddEvolution
