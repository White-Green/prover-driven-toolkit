import PddPersist.Deployment

/-!
A rolling deployment is a policy on the existing deployment machine. It does
not replace the archived dispatchers, handoff, pending calls, actor readiness,
failure or recovery semantics. Non-request entries (e.g. migration retries)
keep their own admission rules.
-/

namespace PddPersist.Deployment.Rolling

open PddCore

inductive Edition where
  | original | bridge | current
deriving DecidableEq, Repr

inductive Phase where
  | original | mixed12 | migrating | mixed23 | current
deriving DecidableEq, Repr

def Phase.accepts : Phase → Edition → Prop
  | .original, .original
  | .mixed12, .original | .mixed12, .bridge
  | .migrating, .bridge
  | .mixed23, .bridge | .mixed23, .current
  | .current, .current => True
  | _, _ => False

/-- Stopping admissions does not cancel a request or change its contract. -/
def Phase.live (p : Phase) (e : Edition) : Prop :=
  p.accepts e ∨ (p = .migrating ∧ e = .original)

variable {Rev World Event : Type} {rs : Rev → Release}

/-- The reviewed request classifier identifies server entries in a dependent
    dispatch table. `none` is for non-server work. Physical cutover conditions
    are supplied by the deployment adapter, independently of the store used. -/
structure Policy (rs : Rev → Release) (World : Type) where
  edition : (r : Rev) → (rs r).Input → Option Edition
  migrated : World → Prop
  retired : Edition → World → Prop

namespace Policy

variable (p : Policy rs World)

def request (call : Call rs) := p.edition call.revision call.input

def admit (jobs : Phase → (r : Rev) → (rs r).Input → Prop)
    (phase : Phase) (r : Rev) (i : (rs r).Input) : Prop :=
  match p.edition r i with
  | some e => phase.accepts e
  | none => jobs phase r i

def Pending (c : Config rs Phase World) : Prop :=
  ∀ f ∈ c.pending, ∀ e, p.request f.call = some e → c.phase.live e

def Drained (c : Config rs Phase World) (e : Edition) : Prop :=
  ∀ f ∈ c.pending, p.request f.call ≠ some e

/-- A phase change preserves all remaining work. A retiring edition must
    already be stopped and have no pending requests. Migration attempts, lost
    acknowledgements and retries are ordinary transitions within a phase. -/
inductive Advance (p : Policy rs World) (c : Config rs Phase World) : Phase → Prop where
  | mix (stage : c.phase = .original) : p.Advance c .mixed12
  | migrate (stage : c.phase = .mixed12) : p.Advance c .migrating
  | cutover (stage : c.phase = .migrating) (done : p.migrated c.world)
      (stopped : p.retired .original c.world) (empty : p.Drained c .original) :
      p.Advance c .mixed23
  | finish (stage : c.phase = .mixed23) (stopped : p.retired .bridge c.world)
      (empty : p.Drained c .bridge) : p.Advance c .current

/-- Only reachable rollouts need to respect the policy. The initial pending
    calls come from the actual handoff; they need not form an empty queue. -/
structure Checked (m : Model rs Phase World Event) : Prop where
  servers : ∀ e, ∃ r i, p.edition r i = some e
  initial : ∀ c, m.initial c →
    (c.phase = .original ∨ c.phase = .current) ∧ p.Pending c
  admission : ∀ phase r i e, p.edition r i = some e →
    (m.admit phase r i ↔ phase.accepts e)
  rollout : ∀ c next, Reach m c → m.rollout c next → p.Advance c next

/-- Each server input can actually be admitted in each phase serving it. -/
def Available (m : Model rs Phase World Event) : Prop :=
  ∀ phase r i e, p.edition r i = some e → phase.accepts e →
    ∃ c actor, Reach m c ∧ c.phase = phase ∧ m.ready c actor r i

/-- Other pending calls may need to progress first, for instance to release a
    lock. Restarting, cancelling or admitting a replacement is not progress. -/
def normal : Observation rs Phase Event → Prop
  | .performed .. | .returned .. => True
  | _ => False

/-- Even after a migration, every pending request has a finite healthy path
    to its own reply. Failures and other interleavings are still possible.
    Reply correctness is checked separately against the server specification. -/
structure Healthy (m : Model rs Phase World Event) : Prop extends p.Checked m where
  available : p.Available m
  resume : ∀ c, Reach m c → ∀ f ∈ c.pending, ∀ e, p.request f.call = some e →
    ∃ (events : List (Observation rs Phase Event)) (out : f.call.Output)
      (d : Config rs Phase World),
      (∀ obs ∈ events, normal obs) ∧ Trace m c (events ++ [.returned f.call out]) d

/-- A sufficient proof rule for adapters whose individual effects can always
    make progress without scheduling a different request first. -/
def Progress (m : Model rs Phase World Event) : Prop :=
  ∀ c, Reach m c → ∀ (call : Call rs) e, p.request call = some e →
    ∀ {α : Type} (op : (rs call.revision).Op α)
      (next : α → EffectProgram (rs call.revision).Op call.Output),
      (⟨call, .call op next⟩ : Frame rs) ∈ c.pending →
      ∃ value after events, m.effect call op c.world value after events

variable {p} {m : Model rs Phase World Event} {c d : Config rs Phase World}

private theorem Advance.pending {phase : Phase} (advance : p.Advance c phase)
    (before : p.Pending c) : p.Pending { c with phase } := by
  intro f member e entry
  have old := before f member e entry
  change phase.live e
  cases advance with
  | mix stage | migrate stage =>
    rw [stage] at old
    cases e <;> simp_all [Phase.live, Phase.accepts]
  | cutover stage _ _ drained | finish stage _ drained =>
    have gone := drained f member
    rw [stage] at old
    cases e <;> simp_all [Phase.live, Phase.accepts]

/-- All reached pending requests have live contracts, even across rollouts,
    individual failures, actor interruption or full recovery. -/
theorem Checked.pending (checked : p.Checked m) (reached : Reach m c) : p.Pending c := by
  induction reached with
  | initial h => exact (checked.initial _ h).2
  | next reached step ih =>
    cases step with
    | admit _ _ r i enabled _ =>
      intro f member e entry
      rcases List.mem_cons.mp member with rfl | rest
      · exact .inl ((checked.admission _ r i e entry).mp enabled)
      exact ih _ rest _ entry
    | perform c left right call op next scheduled _ =>
      intro f member e entry
      simp only [List.mem_append, List.mem_cons] at member
      rcases member with l | rfl | r
      · exact ih _ (scheduled ▸ List.mem_append_left _ l) _ entry
      · exact ih ⟨call, .call op next⟩ (by rw [scheduled]; simp) _ entry
      exact ih _ (scheduled ▸ List.mem_append_right _ (.tail _ r)) _ entry
    | fail _ _ _ _ _ _ scheduled _ | finish _ _ _ _ _ scheduled =>
      intro f member e entry
      apply ih f _ e entry
      rw [scheduled]
      exact (List.mem_append.mp member).elim (List.mem_append_left _)
        (fun r => List.mem_append_right _ (.tail _ r))
    | rollout _ _ enabled => exact (checked.rollout _ _ reached enabled).pending ih
    | recover => simp [Pending]
    | interrupt => exact fun f mem => ih f (List.mem_filter.mp mem).1
    | environment => exact ih

theorem Checked.retired (checked : p.Checked m) (reached : Reach m c)
    (stage : c.phase = .mixed23 ∨ c.phase = .current) : p.Drained c .original := by
  intro f mem old
  have live := checked.pending reached f mem _ old
  rcases stage with h | h <;> simp [h, Phase.live, Phase.accepts] at live

/-- A one-shot migration with a valid durable marker has exactly one effective
    commit before cutover if it was needed, zero if it had already committed.
    The count includes failed acknowledgements and every intervening retry. -/
theorem Checked.cutoverCommits {Key : Type} (checked : p.Checked m)
    (job : OneShot rs Key World Event) (key : Key) (valid : job.Valid m)
    (marker : ∀ c, Reach m c → p.migrated c.world → job.applied key c.world = true)
    (reached : Reach m c) (path : Trace m c events d) (enabled : m.rollout d .mixed23) :
    (job.applied key c.world).toNat + job.commitCount key events = 1 := by
  have atCut := path.reachable reached
  have done : p.migrated d.world := by
    cases checked.rollout _ _ atCut enabled with
    | cutover _ h _ _ => exact h
  simpa [marker _ atCut done] using valid.traceBalance job key path reached

/-- A healthy completion can be scheduled in the very same deployment trace,
    with the original call identity and residual program. No other frame must
    be discarded to do so. This is an existence result, not a scheduling rule. -/
theorem Progress.finish (progress : p.Progress m) (reached : Reach m c)
    (left right : List (Frame rs)) (call : Call rs) (e : Edition)
    (server : p.request call = some e)
    (remaining : EffectProgram (rs call.revision).Op call.Output)
    (scheduled : c.pending = left ++ ⟨call, remaining⟩ :: right) :
    ∃ (events : List (List Event)) (out : call.Output) (after : World),
      Trace m c (events.map (.performed call ·) ++ [.returned call out])
        { c with world := after, pending := left ++ right } := by
  induction remaining generalizing c with
  | pure value =>
    exact ⟨[], value, _, .cons (.finish _ left right call value scheduled) (.nil _)⟩
  | call op next ih =>
    obtain ⟨value, after, events, effect⟩ :=
      progress c reached call e server op next (by rw [scheduled]; simp)
    have step := Step.perform (m := m) c left right call op next scheduled effect
    obtain ⟨tail, out, final, path⟩ := ih value (.next reached step) rfl
    exact ⟨events :: tail, out, final, .cons step path⟩

theorem Healthy.ofProgress (checked : p.Checked m) (available : p.Available m)
    (progress : p.Progress m) : p.Healthy m where
  toChecked := checked
  available := available
  resume := by
    intro c reached frame mem e server
    obtain ⟨left, right, eq⟩ := List.append_of_mem mem
    obtain ⟨events, out, _, path⟩ :=
      progress.finish reached left right frame.call e server frame.remaining eq
    refine ⟨_, out, _, ?_, path⟩
    intro obs seen
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp seen
    trivial

end Policy
end PddPersist.Deployment.Rolling
