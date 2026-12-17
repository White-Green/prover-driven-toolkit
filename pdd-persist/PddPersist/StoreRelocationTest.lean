import PddPersist.Refinement

namespace PddPersist.StoreRelocationTest

open PddCore

private inductive Cell : Type → Type where
  | read : Cell (Option Nat)
  | write (value : Option Nat) : Cell Unit

private def cell : EffectSemantics Cell where
  State := Option Nat
  Event := Empty
  step
    | .read, before, value, after, events => value = before ∧ after = before ∧ events = []
    | .write value, _, _, after, events => after = value ∧ events = []

private abbrev stores := cell.sum cell

private inductive Placement where | source | destination

/-- The implementation selects the store for the application requests. -/
private def serve (placement : Placement) (request : Cell α) : EffectProgram (EffectSum Cell Cell) α :=
  match placement with
  | .source => EffectProgram.perform (.left request)
  | .destination => EffectProgram.perform (.right request)

/-- The observation is fixed by the actual read request of each shipped implementation. -/
private def represents (placement : Placement) :=
  Representation.ofReader (effectExecutionModel stores) (serve placement .read)

private def contents (placement : Placement) (world : stores.State) : Option Nat :=
  match placement with | .source => world.1 | .destination => world.2

private theorem actualRead (placement : Placement) (world : stores.State) :
    EffectProgramRuns stores (serve placement .read) world (contents placement world) world [] := by
  cases world with
  | mk left right =>
    cases placement with
    | source => exact .call _ _ _ _ _ _ _ [] [] (.left _ _ _ _ _ [] ⟨rfl, rfl, rfl⟩) (.pure _ _)
    | destination => exact .call _ _ _ _ _ _ _ [] [] (.right _ _ _ _ _ [] ⟨rfl, rfl, rfl⟩) (.pure _ _)

private theorem readResult {before after : stores.State} {result trace} (placement : Placement)
    (run : EffectProgramRuns stores (serve placement .read) before result after trace) :
    result = contents placement before ∧ after = before := by
  cases placement <;> cases run with
  | call _ _ _ _ _ _ _ _ _ op done =>
    cases done
    cases op <;> rename_i step <;> obtain ⟨rfl, rfl, rfl⟩ := step <;> exact ⟨rfl, rfl⟩

private theorem represents_iff {value : Nat} {world : stores.State} (placement : Placement) :
    represents placement value world ↔ contents placement world = some value := by
  constructor
  · rintro ⟨⟨_, run⟩, _⟩
    exact (readResult placement run).1.symm
  · intro eq
    refine ⟨⟨[], eq ▸ actualRead placement world⟩, ?_⟩
    intro observed after trace run
    obtain ⟨read, same⟩ := readResult placement run
    exact ⟨Option.some.inj (read.trans eq), same⟩

/-- Every successful response of the shipped read returns the represented value. -/
example (placement : Placement) (represented : represents placement value before)
    (run : EffectProgramRuns stores (serve placement .read) before (some reply) after trace) :
    reply = value ∧ after = before := represented.2 reply after trace run

/-- A different served reader is detectable while the two copies disagree. -/
example : ¬ (∀ (world : stores.State) (value returned : Nat), represents .destination value world →
    EffectProgramRuns stores (serve .source .read) world (some returned) world [] → returned = value) := by
  intro agreement
  have mismatch := agreement (some 3, some 7) 7 3 ((represents_iff .destination).2 rfl)
    (actualRead .source (some 3, some 7))
  contradiction

private def retire : EffectProgram (EffectSum Cell Cell) Unit :=
  EffectProgram.perform (.left (.write none))

private def copyThenRetire (value : Option Nat) : EffectProgram (EffectSum Cell Cell) Unit :=
  .call (.right (.write value)) fun _ => retire

private def relocate : EffectProgram (EffectSum Cell Cell) Unit :=
  .call (.left .read) copyThenRetire

private theorem callRuns {op : EffectSum Cell Cell α} {next : α → EffectProgram (EffectSum Cell Cell) β}
    (run : EffectProgramRuns stores (.call op next) before result after events) :
    ∃ value middle firstEvents restEvents, stores.step op before value middle firstEvents ∧
      EffectProgramRuns stores (next value) middle result after restEvents := by
  cases run with
  | call _ _ _ _ _ _ _ _ _ first rest => exact ⟨_, _, _, _, first, rest⟩

private theorem pureEnd (run : EffectProgramRuns stores (.pure value) before result after events) :
    after = before := by cases run; rfl

/-- Every completed run copies the actual source value, including when the destination held a stale value. -/
example {payload : Nat} {before after : stores.State} {events}
    (source : represents .source payload before)
    (run : EffectProgramRuns stores relocate before () after events) :
    represents .destination payload after ∧ after.1 = none := by
  have old := (represents_iff .source).1 source
  obtain ⟨_, _, _, _, read, rest⟩ := callRuns run
  obtain ⟨_, _, _, _, copy, rest⟩ := callRuns rest
  obtain ⟨_, _, _, _, clear, done⟩ := callRuns rest
  obtain rfl := pureEnd done
  cases read with
  | left _ _ _ _ _ _ observed =>
    obtain ⟨rfl, rfl, rfl⟩ := observed
    cases copy with
    | right _ _ _ _ _ _ wrote =>
      obtain ⟨rfl, rfl⟩ := wrote
      cases clear with
      | left _ _ _ _ _ _ removed =>
        obtain ⟨rfl, rfl⟩ := removed
        exact ⟨(represents_iff .destination).2 old, rfl⟩

/-- The scheduler can stop after copying but before clearing the source.
    Both placements represent the same payload, and the invocation has not returned. -/
example (context : InvocationMeta) (payload : Nat) (previous : Option Nat) :
    ∃ cut : ProtocolExecutionPrefix stores.toProtocolSemantics,
      cut.invocations = [⟨context, Unit, relocate⟩] ∧
      cut.initial = (some payload, previous) ∧
      ProtocolConcurrentPrefix stores.toProtocolSemantics cut ∧
      cut.terminal.completed = [] ∧
      represents .source payload cut.terminal.state ∧ represents .destination payload cut.terminal.state := by
  let initial := (some payload, previous)
  let invoked : List (ProtocolEventEnvelope stores.toProtocolSemantics) :=
    [⟨0, context, .invoked⟩]
  let started := ProtocolSchedulerStep.start (semantics := stores.toProtocolSemantics)
    [] [] [] ⟨context, Unit, relocate⟩ initial [] 0 []
  let read := ProtocolSchedulerStep.perform (semantics := stores.toProtocolSemantics)
    [] [] context (.left .read) copyThenRetire (some payload) initial initial [] [] 1 invoked []
    (SumEffectStep.left _ _ _ _ _ [] ⟨rfl, rfl, rfl⟩)
  let copy := ProtocolSchedulerStep.perform (semantics := stores.toProtocolSemantics)
    [] [] context (.right (.write (some payload))) (fun _ => retire) () initial (some payload, some payload)
    [] [] 1 invoked [] (SumEffectStep.right _ _ _ _ _ [] ⟨rfl, rfl⟩)
  refine ⟨⟨_, _, _⟩, rfl, rfl, ⟨by simp, .tail started (.tail read (.tail copy (.refl _)))⟩,
    rfl, (represents_iff .source).2 rfl, (represents_iff .destination).2 rfl⟩

end PddPersist.StoreRelocationTest
