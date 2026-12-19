import PddPersist.Rolling

namespace PddPersist.RollingTest

open PddCore Deployment Deployment.Rolling

private inductive Input where
  | read | upgrade
deriving DecidableEq

private inductive Op : Type → Type where
  | execute : Op Bool

private def releases (_ : Edition) : Release where
  Input := Input
  Output _ := Bool
  Op := Op
  run _ := EffectProgram.perform .execute

private structure World where
  migrated : Bool := false
  stopped : Option Edition := none

private abbrev State := Config releases Phase World

private def policy : Policy releases World where
  edition r i := match i with
    | .read => some r
    | .upgrade => none
  migrated w := w.migrated = true
  retired e w := w.stopped = some e

private def boot : State := ⟨.original, {}, [], 0⟩

private def job : OneShot releases Unit World Bool where
  revision := .bridge
  input _ := .upgrade
  applied _ w := w.migrated
  isCommit _ := id

private def install (call : Call releases) :=
  call.revision = Edition.bridge ∧ @Eq Input call.input .upgrade

private instance (call : Call releases) : Decidable (install call) := by
  unfold install
  infer_instance

private def change (call : Call releases) (w t : World) (events : List Bool) : Prop :=
  if install call then
    t = { w with migrated := true } ∧ events = if w.migrated then [] else [true]
  else t = w ∧ events = []

private def model : Model releases Phase World Bool where
  initial c := c = boot
  admit := policy.admit (fun phase r i =>
    phase = .migrating ∧ r = .bridge ∧ i = .upgrade)
  effect call _ op w value t events := match op with
    | .execute => value = w.migrated ∧ change call w t events
  failed call _ _ w t events := change call w t events
  rollout := policy.Advance
  recover w t := t = w
  environment w ev t := ev = false ∧ ∃ e, t = { w with stopped := some e }

private theorem checked : policy.Checked model where
  servers e := ⟨e, .read, rfl⟩
  initial c h := by
    change c = boot at h
    subst c
    exact ⟨.inl rfl, by simp [Policy.Pending, boot]⟩
  admission := by
    intro phase r i e role
    simp [model, Policy.admit, role]
  rollout _ _ _ enabled := enabled

private def old : Call releases := ⟨0, 5, .original, .read⟩
private def first : Call releases := ⟨1, 8, .bridge, .upgrade⟩
private def retry : Call releases := ⟨2, 9, .bridge, .upgrade⟩

private def mixed : State := { boot with phase := .mixed12 }
private def busy : State := ⟨.migrating, {}, [old.start], 1⟩
private def lost : State := ⟨.migrating, { migrated := true }, [old.start], 2⟩
private def drained : State := ⟨.migrating, { migrated := true, stopped := some .original }, [], 3⟩

private theorem begin : Reach model mixed :=
  .next (.initial (start := boot) rfl) (.rollout _ _ (.mix rfl))

private theorem enter : Reach model busy := by
  have admitted := Step.admit (m := model) mixed 5 .original .read trivial
  exact .next (.next begin admitted) (.rollout _ _ (.migrate rfl))

private theorem interrupted : Trace model busy [.admitted first, .failed first [true]] lost := by
  apply Trace.cons (Step.admit (m := model) busy 8 .bridge .upgrade ⟨rfl, rfl, rfl⟩)
  exact .cons (.fail _ [] [old.start] first .execute .pure rfl
    (by simp [model, change, install, first, busy])) (.nil _)

/-- Retry after the lost acknowledgement commits nothing a second time. The
    outstanding old request sees the new store and returns before cutover. -/
private theorem resumed : Trace model lost
    [.admitted retry, .performed retry [], .returned retry true,
     .performed old [], .returned old true, .external false] drained := by
  apply Trace.cons (Step.admit (m := model) lost 9 .bridge .upgrade ⟨rfl, rfl, rfl⟩)
  apply Trace.cons (Step.perform (m := model) _ [] [old.start] retry .execute .pure
    rfl (value := true) (after := lost.world) (events := [])
    ⟨rfl, by simp [change, install, retry, lost]⟩)
  apply Trace.cons (Step.finish (m := model) _ [] [old.start] retry true rfl)
  apply Trace.cons (Step.perform (m := model) _ [] [] old .execute .pure
    rfl (value := true) (after := lost.world) (events := [])
    ⟨rfl, by simp [change, install, old]⟩)
  apply Trace.cons (Step.finish (m := model) _ [] [] old true rfl)
  exact .cons (.environment _ ⟨rfl, .original, rfl⟩) (.nil _)

private theorem advance : model.rollout drained .mixed23 :=
  .cutover rfl rfl rfl (by simp [Policy.Drained, drained])

private theorem phases (phase : Phase) : ∃ c, Reach model c ∧ c.phase = phase := by
  have next := Reach.next ((interrupted.append resumed).reachable enter)
    (Step.rollout _ _ advance)
  cases phase with
  | original => exact ⟨boot, .initial rfl, rfl⟩
  | mixed12 => exact ⟨_, begin, rfl⟩
  | migrating => exact ⟨_, enter, rfl⟩
  | mixed23 => exact ⟨_, next, rfl⟩
  | current =>
    have stop := Step.environment (m := model) { drained with phase := .mixed23 }
      (event := false) (after := { drained.world with stopped := some .bridge })
      ⟨rfl, .bridge, rfl⟩
    exact ⟨_, .next (.next next stop)
      (.rollout _ _ (.finish rfl rfl (by simp [Policy.Drained, drained]))), rfl⟩

private theorem healthy : policy.Healthy model := by
  apply Policy.Healthy.ofProgress checked
  · intro phase _ _ _ _ _
    obtain ⟨c, reached, stage⟩ := phases phase
    exact ⟨c, 0, reached, stage, trivial⟩
  · intro c _ call e server _ op _ _
    cases op
    have no : ¬ install call := by
      rintro ⟨_, upgrade⟩
      simp [Policy.request, policy, upgrade] at server
    exact ⟨c.world.migrated, c.world, [], rfl, by simp [change, no]⟩

example : ¬ model.admit .migrating .original .read := id
example : ¬ model.admit .mixed23 .original .read := id
example : model.admit .migrating .bridge .read := trivial
example : model.admit .mixed23 .current .read := trivial

example : ¬ model.rollout { lost with world.stopped := some .original } .mixed23 := by
  intro enabled
  cases enabled with
  | cutover _ _ _ empty => exact empty old.start (.head _) rfl

example : ¬ model.rollout { drained with world.migrated := false } .mixed23 := by
  intro enabled
  cases enabled with
  | cutover _ done _ _ => cases done

example : ∃ out d xs, Trace model lost (xs ++ [.returned old out]) d := by
  obtain ⟨xs, out, d, _, path⟩ :=
    healthy.resume lost (interrupted.reachable enter) old.start (.head _) .original rfl
  exact ⟨out, d, xs, path⟩

private theorem balance {call : Call releases} {w t : World} {events : List Bool}
    (step : change call w t events) :
    w.migrated.toNat + events.countP id = t.migrated.toNat := by
  unfold change at step
  split at step
  · obtain ⟨rfl, rfl⟩ := step
    cases w.migrated <;> simp
  · obtain ⟨rfl, rfl⟩ := step
    simp

private theorem source {call : Call releases} {w t : World} {events : List Bool}
    (step : change call w t events) (positive : 0 < events.countP id) :
    (⟨call.revision, call.input⟩ : (r : Edition) × (releases r).Input) =
      ⟨.bridge, .upgrade⟩ := by
  unfold change at step
  split at step
  · rename_i which
    rcases call with ⟨_, _, rev, input⟩
    obtain ⟨rfl, rfl⟩ := which
    rfl
  · simp [step.2] at positive

private theorem valid : job.Valid model where
  balance := by
    intro key c obs d _ step
    cases step with
    | perform _ _ _ _ op _ _ h => cases op; exact balance h.2
    | fail _ _ _ _ _ _ _ h => exact balance h
    | recover _ h => cases h; simp [OneShot.commits]
    | environment _ h => obtain ⟨rfl, _, rfl⟩ := h; simp [OneShot.commits, job]
    | interrupt _ _ h => exact False.elim h
    | admit | finish | rollout => simp [OneShot.commits]
  origin := by
    intro key c obs d _ step positive
    cases step with
    | perform _ _ _ _ op _ _ h => cases op; exact source h.2 positive
    | fail _ _ _ _ _ _ _ h => exact source h positive
    | environment _ h => obtain ⟨rfl, _⟩ := h; simp [OneShot.commits, job] at positive
    | admit | finish | rollout | recover | interrupt => simp [OneShot.commits] at positive

example (path : Trace model busy xs c) (allowed : model.rollout c .mixed23) :
    job.commitCount () xs = 1 := by
  simpa [job, busy] using checked.cutoverCommits job () valid
    (fun _ _ h => h) enter path allowed

example (path : Trace model lost xs c) (allowed : model.rollout c .mixed23) :
    job.commitCount () xs = 0 := by
  simpa [job, lost] using checked.cutoverCommits job () valid
    (fun _ _ h => h) (interrupted.reachable enter) path allowed

/-- Reject an implementation that lets old requests fail but cannot finish
    one normally after format conversion. Admission checks alone miss this. -/
private def broken : Model releases Phase World Bool :=
  { model with effect := fun call _ op w out t events =>
      (call.revision = .original → w.migrated = false) ∧ model.effect call op w out t events }

private theorem stalled : Reach broken lost := by
  have r : Reach broken mixed := .next (.initial (start := boot) rfl) (.rollout _ _ (.mix rfl))
  have h := Step.admit (m := broken) mixed 5 .original .read trivial
  have q : Reach broken busy := .next (.next r h) (.rollout _ _ (.migrate rfl))
  have submitted := Step.admit (m := broken) busy 8 .bridge .upgrade ⟨rfl, rfl, rfl⟩
  exact .next (.next q submitted) (.fail _ [] [old.start] first .execute .pure rfl (events := [true])
    (by simp [broken, model, change, install, first, busy]))

private theorem blocked {obs d} (step : Step broken lost obs d) (normal : Policy.normal obs) :
    False := by
  cases step with
  | perform _ left right call op next queued effect =>
    have h : (⟨call, .call op next⟩ : Frame releases) ∈ lost.pending := by
      rw [queued]; simp
    have eq := congrArg (fun f => f.call.revision) (List.mem_singleton.mp h)
    cases effect.1 eq
  | finish _ left right call value queued =>
    have h : (⟨call, .pure value⟩ : Frame releases) ∈ lost.pending := by
      rw [queued]; simp
    cases List.mem_singleton.mp h
  | _ => exact normal

example : ¬ policy.Healthy broken := by
  intro ok
  obtain ⟨xs, out, d, normal, path⟩ :=
    ok.resume lost stalled old.start (.head _) .original rfl
  cases xs with
  | nil => cases path with | cons step _ => exact blocked step trivial
  | cons obs tail =>
    cases path with
    | cons step _ => exact blocked step (normal _ (.head _))

end PddPersist.RollingTest
