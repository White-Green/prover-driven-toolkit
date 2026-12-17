import PddPersist.Evolution

namespace PddPersist.DeploymentTest

open PddCore Deployment

private inductive Install : Type → Type where
  | commit : Install Unit

private def archive (_ : Unit) : Release where
  Input := Unit
  Output := fun _ => Unit
  Op := Install
  run _ := EffectProgram.perform .commit

private def job : OneShot archive Unit Bool Bool where
  revision := ()
  input _ := ()
  applied _ installed := installed
  isCommit _ committed := committed

private def commit (before after : Bool) (events : List Bool) : Prop :=
  after = true ∧ events = (if before then [] else [true])

private def model : Model archive Bool Bool Bool where
  initial c := c.phase = false ∧ c.world = false ∧ c.pending = [] ∧ c.nextId = 0
  admit phase _ _ := phase = false
  effect _ _ _ before _ after events := commit before after events
  failed _ _ _ before after events := (after = before ∧ events = []) ∨ commit before after events
  rollout c phase := c.world = true ∧ phase = true
  recover before after := after = before

private theorem commitBalance {before after : Bool} {events : List Bool}
    (h : commit before after events) :
    before.toNat + events.countP id = after.toNat := by
  obtain ⟨rfl, rfl⟩ := h
  cases before <;> decide

private theorem valid : job.Valid model where
  balance := by
    intro _ c obs after _ step
    cases step with
    | perform _ _ _ _ _ _ _ change => exact commitBalance change
    | fail _ _ _ _ _ _ _ failure =>
      rcases failure with ⟨rfl, rfl⟩ | committed
      · simp [job, OneShot.commits]
      · exact commitBalance committed
    | recover _ h => cases h; simp [job, OneShot.commits]
    | interrupt _ _ h | environment _ h => exact False.elim h
    | admit | finish | rollout => simp [job, OneShot.commits]
  origin := by
    intro _ _ _ _ _ step counted
    cases step with
    | perform _ _ _ call _ _ _ _ | fail _ _ _ call _ _ _ _ =>
      rcases call with ⟨_, _, ⟨⟩, ⟨⟩⟩
      rfl
    | environment _ h => exact False.elim h
    | admit | finish | rollout | recover | interrupt => simp [OneShot.commits] at counted

/-- Covers all interleavings, retries, rollouts, failures and crashes. -/
example (h : Reach model a) (run : Trace model a xs b) : job.commitCount () xs ≤ 1 :=
  valid.atMostOnce job () run h

/-- The error branch can durably commit without a return from the job. Its retry
    can return successfully, but the whole trace reports only one commit. -/
example :
    ∃ a xs b, Reach model a ∧ Trace model a xs b ∧
      a.world = false ∧ b.phase = true ∧ job.commitCount () xs = 1 := by
  let boot : Config archive Bool Bool := ⟨false, false, [], 0⟩
  let first : Call archive := ⟨0, 7, (), ()⟩
  let retry : Call archive := ⟨1, 8, (), ()⟩
  have root : Reach model boot := .initial ⟨rfl, rfl, rfl, rfl⟩
  let start := Step.admit (m := model) boot 7 () () rfl
  let lost : ∀ {s : Config archive Bool Bool}, s.pending = [first.start] → s.world = false →
      Step model s (.failed first [true]) {s with world := true, pending := []} := by
    intro s pending fresh
    exact .fail s [] [] first .commit _ pending (Or.inr ⟨rfl, by simp [fresh]⟩)
  let cut : Config archive Bool Bool := ⟨true, true, [], 2⟩
  let observations : List (Observation archive Bool Bool) :=
    [.admitted first, .failed first [true], .recovered, .admitted retry,
     .performed retry [], .returned retry (), .deployed true]
  have run : Trace model boot observations cut := by
    apply Trace.cons start
    apply Trace.cons (lost rfl rfl)
    apply Trace.cons (.recover _ rfl)
    apply Trace.cons (Step.admit (m := model) ⟨false, true, [], 1⟩ 8 () () rfl)
    apply Trace.cons (Step.perform (m := model) ⟨false, true, [retry.start], 2⟩ [] [] retry .commit _ rfl (value := ()) (after := true)
      (events := []) ⟨rfl, rfl⟩)
    apply Trace.cons (Step.finish (m := model) ⟨false, true, [⟨retry, .pure ()⟩], 2⟩ [] [] retry () rfl)
    exact .cons (.rollout _ true ⟨rfl, rfl⟩) (.nil _)
  exact ⟨boot, observations, cut, root, run, rfl, rfl, valid.exactlyOnce job () run root rfl rfl⟩

example : ¬ (∃ value : Bool, value = true ∧ value = false) := by
  rintro ⟨_, ht, hf⟩
  cases ht.symm.trans hf

/- The logical schema does not change across A, B, C. A alone accepts the
   old write. It can finish under B, and its value must still reach C. -/
private abbrev Machine := Config archive Bool Bool
private def retired : Model archive Bool Bool Bool :=
  {model with admit := fun _ _ _ => False}
private def eraB := retired.following model.system (fun _ => True) Eq Eq Eq
private def eraC := retired.following eraB (fun _ => True) Eq Eq Eq
private def writer : Call archive := ⟨0, 7, (), ()⟩
private def busy : Machine := ⟨false, false, [writer.start], 1⟩
private def written : Machine := ⟨false, true, [], 1⟩

private theorem acceptedInA : PddEvolution.Reachable model.system busy :=
  reach_iff_evolution.mp (.next (.initial ⟨rfl, rfl, rfl, rfl⟩)
    (Step.admit (m := model) ⟨false, false, [], 0⟩ 7 () () rfl))

private theorem retainedInB : PddEvolution.Reachable eraB written := by
  refine ⟨busy, [.performed writer [true], .returned writer ()],
    ⟨busy, acceptedInA, trivial, .refl _⟩, ?_⟩
  apply PddEvolution.Prefix.cons (Step.perform (m := retired) busy [] [] writer .commit _
    rfl (value := ()) (after := true) (events := [true]) ⟨rfl, rfl⟩)
  exact .cons (Step.finish (m := retired) ⟨false, true, [⟨writer, .pure ()⟩], 1⟩ [] []
    writer () rfl) (.nil _)

example : eraC.initial written := ⟨written, retainedInB, trivial, .refl _⟩

/- Run through the same Epoch/Handoff/Model.initial types as the archived
   TODO driver. Only A accepts the operation. It commits and returns under B,
   so merely replaying B on a fresh database cannot justify C's input. -/
private def stored (m : Model archive Bool Bool Bool) : Epoch :=
  ⟨Unit, archive, Bool, Bool, Bool, m, (fun _ => True), Bool, id⟩

private def handoff (m : Model archive Bool Bool Bool) :
    Handoff (stored m) archive Bool Bool := ⟨Eq, Eq, Eq, Bool, id⟩

private theorem carried (m : Model archive Bool Bool Bool) (c : Machine) :
    (handoff m).related c c :=
  ⟨rfl, ⟨rfl, .inr HEq.rfl⟩, .refl _, rfl⟩

/-- Even a total but incorrect adapter cannot discard the old data. -/
example : ¬ ({ handoff model with world := fun _ b => b = false } :
    Handoff (stored model) archive Bool Bool).related written (⟨false, false, [], 1⟩ : Machine) := by
  intro moved
  rcases moved.worldMatches.2 with eq | eq
  · have impossible : Unit = Empty := congrArg Epoch.Revision eq
    exact Empty.elim (cast impossible ())
  · have impossible : true = false := eq_of_heq eq
    contradiction

private def successor (m : Model archive Bool Bool Bool) : Model archive Bool Bool Bool :=
  { retired with initial := (handoff m).starts }

example (m : Model archive Bool Bool Bool) : (handoff m).Covered :=
  fun c _ _ => ⟨c, carried m c⟩

private def forcePhase : Handoff (stored model) archive Bool Bool :=
  { handoff model with phase := fun _ next => next = true }

private def keepPhase (old : (stored model).State) (next : Machine) :=
  old.phase = next.phase

-- Totality alone does not rule out skipping the authorized first phase.
example : forcePhase.Covered := by
  intro c _ _
  exact ⟨{c with phase := true}, rfl, ⟨rfl, .inr HEq.rfl⟩, .refl _, rfl⟩

example : ¬ forcePhase.Certified keepPhase := by
  intro valid
  have invalid : false = true := valid.permitted busy (reach_iff_evolution.mpr acceptedInA)
    trivial {busy with phase := true} ⟨rfl, ⟨rfl, .inr HEq.rfl⟩, .refl _, rfl⟩
  contradiction

example : (handoff model).Certified keepPhase :=
  ⟨fun c _ _ => ⟨c, carried model c⟩, fun _ _ _ _ link => link.phaseMatches⟩

example : forcePhase.Certified (fun _ next => next.phase = true) :=
  ⟨fun c _ _ => ⟨{c with phase := true}, rfl, ⟨rfl, .inr HEq.rfl⟩, .refl _, rfl⟩,
    fun _ _ _ _ link => link.phaseMatches⟩

private theorem inheritedInB : Reach (successor model) busy :=
  .initial ⟨busy, reach_iff_evolution.mpr acceptedInA, trivial, carried model _⟩

example : Reach (successor (successor model)) written := by
  let b := successor model
  let pending : Machine := ⟨false, true, [⟨writer, .pure ()⟩], 1⟩
  have commit : Step b busy (.performed writer [true]) pending :=
    .perform _ [] [] writer .commit _ rfl (value := ()) (after := true)
      (events := [true]) ⟨rfl, rfl⟩
  have reply : Step b pending (.returned writer ()) written := .finish _ [] [] writer () rfl
  exact .initial ⟨written, .next (.next inheritedInB commit) reply, trivial, carried b _⟩

example : ¬ model.system.CoversCut (fun _ => True)
    (fun a (b : Machine) => PhysicalCarry Eq Eq Eq a b ∧ b.pending = []) := by
  intro covered
  obtain ⟨_, carry, empty⟩ := covered _ acceptedInA trivial
  cases carry.drained empty

example : ¬ eraB.CoversCut (fun _ => True)
    (fun a (b : Machine) => PhysicalCarry Eq Eq Eq a b ∧ b.world = false) := by
  intro covered
  obtain ⟨_, carry, decoded⟩ := covered _ retainedInB trivial
  cases carry.worldMatches.trans decoded

example : ¬ Reach retired written := by
  intro reached
  have inv := Reach.invariant (m := retired) (P := fun c => c.world = false ∧ c.pending = [])
    (fun _ h => ⟨h.2.1, h.2.2.1⟩) (by
      intro a _ b _ prior step
      cases step with
      | admit _ _ _ _ enabled _ => exact False.elim enabled
      | perform _ _ _ _ _ _ scheduled _
      | fail _ _ _ _ _ _ scheduled _
      | finish _ _ _ _ _ scheduled =>
        rw [prior.2] at scheduled
        simp at scheduled
      | rollout => exact prior
      | recover _ h => exact ⟨Eq.trans h prior.1, rfl⟩
      | interrupt _ _ h | environment _ h => exact False.elim h) reached
  cases inv.1

end PddPersist.DeploymentTest
