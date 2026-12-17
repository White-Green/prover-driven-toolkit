import PddEvolution.Atomic

namespace PddEvolution

universe u v w x y

/-- A sufficient proof rule for an application that *chooses* a single atomic
    transaction. Conversion is a partial relation, not a postulated total
    operation. Failure, acknowledgement loss, retries and ordinary operations
    are distinct transitions and can interleave arbitrarily. -/
structure OneShot (Old : Type u) (New : Type v) (Obs : Type w) where
  ordinaryOld : Old → Obs → Old → Prop
  ordinaryNew : New → Obs → New → Prop
  convert : Old → New → Prop
  approved : Old → New → Prop

namespace OneShot

variable {Old : Type u} {New : Type v} {Obs : Type w}
  {Prev : Type x} {Event : Type y}
  (job : OneShot Old New Obs)

inductive Step :
    AtomicState Old New → UpdateOutcome Obs → AtomicState Old New → Prop
  | old (action : job.ordinaryOld a obs b) : Step (.before a) (.ordinary obs) (.before b)
  | new (action : job.ordinaryNew a obs b) : Step (.after a) (.ordinary obs) (.after b)
  | apply (converted : job.convert a b) : Step (.before a) .success (.after b)
  | lost (converted : job.convert a b) : Step (.before a) .unknown (.after b)
  | rollback : Step (.before a) .notApplied (.before a)
  | interrupt : Step s .unknown s
  | retry : Step (.after a) .success (.after a)

variable (previous : System Prev Event) (cut : Prev → Prop) (source : Prev → Old → Prop)

def carry (p : Prev) (s : AtomicState Old New) : Prop :=
  ∃ a, source p a ∧ s = .before a

def system := previous.continueFrom cut (carry (New := New) source) job.Step

def complete : AtomicState Old New → Prop
  | .before _ => False
  | .after _ => True

def spec : AtomicSpec (job.system previous cut source) Old New Obs where
  before s a := s = .before a
  after s a := s = .after a
  oldStep a event b := ∃ o, event = some o ∧ job.ordinaryOld a o b
  newStep a event b := ∃ o, event = some o ∧ job.ordinaryNew a o b
  migrate := job.approved
  observe e := [e]
  completed := complete
  healthy _ e _ := e = .success
  fair run := ∀ n, ∃ k, n ≤ k ∧ run.event k = .success

def model : AtomicModel where
  Previous := Prev
  PreviousEvent := Event
  State := AtomicState Old New
  Event := UpdateOutcome Obs
  Old := Old
  New := New
  Obs := Obs
  previous := previous
  cut := cut
  carry := carry source
  step := job.Step
  spec := job.spec previous cut source

theorem safe (conforms : ∀ a b, job.convert a b → job.approved a b) :
    AtomicSafety (job.spec previous cut source) := by
  apply AtomicSafety.ofSteps
  · rintro _ ⟨_, _, _, a, _, rfl⟩
    exact ⟨a, rfl, id⟩
  · intro a e b x _ matchA step
    have hx : a = x := by
      cases x with
      | before => exact matchA.1
      | after => exact matchA
    subst x
    refine ⟨b, ?_, ?_⟩
    · cases step with
      | old h => exact .old (observation := some _) ⟨_, rfl, h⟩ (.nil _)
      | new h => exact .new (observation := some _) ⟨_, rfl, h⟩ (.nil _)
      | apply h => exact .switch (conforms _ _ h) (.success (.nil _))
      | lost h => exact .switch (conforms _ _ h) (.unknown (.nil _))
      | rollback => exact .notApplied (.nil _)
      | interrupt => exact .unknown (.nil _)
      | retry => exact .success (.nil _)
    · cases b with
      | before => exact ⟨rfl, id⟩
      | after => rfl

private theorem persists {a e b} (step : job.Step a e b) (done : complete a) : complete b := by
  cases step <;> first | exact done | trivial

private theorem completes {a b} (step : job.Step a .success b) : complete b := by
  cases step <;> trivial

theorem stable : StableProgress (job.system previous cut source) (job.spec previous cut source).policy := by
  intro start _ _ run fair
  cases run with
  | finite _ _ dead => exact (dead .unknown _ Step.interrupt).elim
  | infinite r _ =>
    obtain ⟨k, _, served⟩ := fair 0
    have step := r.valid k
    rw [served] at step
    refine .inl ⟨k+1, ?_⟩
    intro n later
    induction later with
    | refl => exact completes job step
    | step _ ih => exact persists job (r.valid _) ih

private def serviced {sys : System (AtomicState Old New) (UpdateOutcome Obs)}
    (first : sys.step s .success (.after b)) (retry : sys.step (.after b) .success (.after b)) :
    InfiniteRun sys where
  state n := match n with | 0 => s | _+1 => .after b
  event _ := .success
  valid n := by cases n <;> assumption

theorem certified
    (seed : ∃ p, Reachable previous p ∧ cut p)
    (covered : previous.CoversCut cut source)
    (total : ∀ a, ∃ b, job.convert a b)
    (conforms : ∀ a b, job.convert a b → job.approved a b) :
    (job.model previous cut source).Certified := by
  let sys := job.system previous cut source
  have serve (s : AtomicState Old New) : ∃ b, sys.step s .success (.after b) := by
    cases s with
    | before a => obtain ⟨b, h⟩ := total a; exact ⟨b, .apply h⟩
    | after b => exact ⟨b, .retry⟩
  refine ⟨?_, job.safe previous cut source conforms, job.stable previous cut source, ?_, ?_, ?_⟩
  · intro p reached eligible
    obtain ⟨a, h⟩ := covered p reached eligible
    exact ⟨.before a, a, h, rfl⟩
  · constructor
    · obtain ⟨p, reached, eligible⟩ := seed
      obtain ⟨a, h⟩ := covered p reached eligible
      exact ⟨.before a, ⟨p, reached, eligible, a, h, rfl⟩, trivial⟩
    · intro s _ _ steps walk
      change Walk sys s steps at walk
      obtain ⟨b, first⟩ := serve (endState s steps)
      let tail := serviced (sys := sys) first Step.retry
      have join : tail.state 0 = endState s steps := rfl
      refine ⟨_, walk.prependInfinite_extends tail join, ?_⟩
      intro n
      exact ⟨steps.length + n, Nat.le_add_left _ _, walk.prependInfinite_event_add tail join n⟩
  · intro s _
    obtain ⟨b, first⟩ := serve s
    exact ⟨[.success], .after b, .cons ⟨first,rfl⟩ (.nil _), trivial⟩
  · intro s _
    obtain ⟨b, first⟩ := serve s
    exact ⟨[.success], .after b, .cons ⟨first,rfl⟩ (.nil _), trivial, List.mem_cons_self⟩

end OneShot
end PddEvolution
