import PddEvolution.Release

namespace PddEvolution.AtomicTest

private inductive Phase where
  | ready
  | staged
  | visible

private inductive Step : Phase → Bool → Phase → Prop where
  | prepare : Step .ready false .staged
  | publish : Step .staged true .visible

private def sys : System Phase Bool := ⟨(· = .ready), Step⟩

private def contract (system : System Phase Bool) : AtomicSpec system Nat Nat Unit where
  before s n := s ≠ .visible ∧ n = 0
  after s n := s = .visible ∧ n = 1
  oldStep _ _ _ := False
  newStep _ _ _ := False
  migrate old new := new = old + 1
  observe e := if e then [.success] else []
  completed s := s = .visible
  healthy _ _ _ := True
  fair _ := True

private theorem safe : AtomicSafety (contract sys) := by
  apply AtomicSafety.ofSteps
  · rintro _ rfl
    exact ⟨0, ⟨(fun h => nomatch h), rfl⟩, fun h => nomatch h⟩
  intro a e b x _ related step
  change Step a e b at step
  cases x with
  | after _ => cases step <;> cases related.1
  | before n =>
    obtain ⟨⟨_, rfl⟩, _⟩ := related
    cases step
    · exact ⟨.before 0, .nil _, ⟨(fun h => nomatch h), rfl⟩, fun h => nomatch h⟩
    · exact ⟨.after 1, .switch rfl (.success (.nil _)), rfl, rfl⟩

private def path : List (Bool × Phase) := [(false, .staged), (true, .visible)]

private theorem finalDead : DeadEnd sys .visible := by
  intro e s h
  cases h

private def complete : MaximalRun sys .ready :=
  .finite path (.cons Step.prepare (.cons Step.publish (.nil _))) finalDead

/-- Two physical steps, just one logical update. The hidden staging state
    admits a healthy continuation just like the original starting state. -/
private theorem verified : AtomicUpdate sys (contract sys) where
  safety := safe
  progress := by
    rintro _ rfl _ run _
    left
    cases run with
    | finite steps _ dead =>
      change endState Phase.ready steps = .visible
      cases h : endState Phase.ready steps <;> rw [h] at dead
      · exact False.elim (dead _ _ Step.prepare)
      · exact False.elim (dead _ _ Step.publish)
    | infinite stream starts =>
      have first := stream.valid 0
      rw [starts] at first
      have one : stream.state 1 = .staged := by
        generalize stream.event 0 = e, stream.state (0+1) = s at first ⊢
        cases first
        rfl
      have second := stream.valid 1
      rw [one] at second
      have two : stream.state 2 = .visible := by
        generalize stream.event 1 = e, stream.state (1+1) = s at second ⊢
        cases second
        rfl
      have last := stream.valid 2
      rw [two] at last
      exact False.elim (finalDead _ _ last)
  nonvacuous := by
    refine ⟨⟨.ready, rfl, trivial⟩, ?_⟩
    rintro _ rfl _ steps walk
    refine ⟨complete, ?_, trivial⟩
    change ∃ rest, path = steps ++ rest
    cases walk with
    | nil => exact ⟨path, rfl⟩
    | cons first tail =>
      cases first
      cases tail with
      | nil => exact ⟨[(true, .visible)], rfl⟩
      | cons second rest =>
        cases second
        cases rest with
        | nil => exact ⟨[], rfl⟩
        | cons impossible _ => cases impossible
  recoverable := by
    intro s _
    cases s with
    | ready => exact ⟨_, .visible, .cons ⟨Step.prepare, trivial⟩
        (.cons ⟨Step.publish, trivial⟩ (.nil _)), rfl⟩
    | staged => exact ⟨_, .visible, .cons ⟨Step.publish, trivial⟩ (.nil _), rfl⟩
    | visible => exact ⟨_, .visible, .nil _, rfl⟩
  reports := by
    rintro _ rfl
    exact ⟨_, .visible, .cons ⟨Step.prepare, trivial⟩
      (.cons ⟨Step.publish, trivial⟩ (.nil _)), rfl, by decide⟩

private def amount : AtomicState Nat Nat → Nat
  | .before n => n + 1
  | .after n => n

private theorem balance {x y events} (trace : AtomicTrace (contract sys) x events y) :
    amount x = amount y := by
  induction trace with
  | nil => rfl
  | old h _ _ | new h _ _ => exact False.elim h
  | switch h _ ih => exact Eq.trans (Eq.symm h) ih
  | success _ ih | notApplied _ ih | unknown _ ih => exact ih

example : AtomicTrace (contract sys) (.before 0) [.unknown, .success, .success] (.after 1) :=
  .switch rfl (.unknown (.success (.success (.nil _))))

example : ¬ AtomicTrace (contract sys) (.before 0) [.unknown, .success] (.after 2) := by
  intro duplicate
  cases balance duplicate

example : ¬ AtomicTrace (contract sys) (.before 0) [.success] (.after 0) := by
  intro omitted
  cases balance omitted

private def stuck : System Phase Bool := ⟨(· = .ready), fun _ _ _ => False⟩

example : ¬ AtomicUpdate stuck (contract stuck) := by
  intro bad
  obtain ⟨_, _, path, done⟩ := bad.recoverable .ready ⟨_, _, rfl, .nil _⟩
  cases path with
  | nil => cases done
  | cons step _ => exact step.1

end PddEvolution.AtomicTest
