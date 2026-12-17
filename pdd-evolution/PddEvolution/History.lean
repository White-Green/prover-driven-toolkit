import PddEvolution.Contract

namespace PddEvolution

universe u v w x y z
variable {Old : Type u} {OldEvent : Type v} {Concrete : Type w}
  {New : Type x} {NewEvent : Type y} {O : Type z}

/-- The environment supplies the possible concrete configurations at a cut.
    The complete old path is available when an earlier observation constrains
    outstanding requests or continuations. Several concrete configurations may
    have had identical public observations. -/
structure Boundary (old : System Old OldEvent) (Concrete : Type w) (New : Type x) where
  possible : Old → List (OldEvent × Old) → Concrete → Prop
  represents : Concrete → New → Prop

variable {old : System Old OldEvent} (boundary : Boundary old Concrete New)

def Boundary.atCut (next : New) : Prop :=
  ∃ start steps actual, old.initial start ∧ Walk old start steps ∧
    boundary.possible start steps actual ∧ boundary.represents actual next

/-- Use every admitted representation as an initial state of the update.
    This also carries pending actors if New includes the scheduler state. -/
def Boundary.system (step : New → NewEvent → New → Prop) : System New NewEvent where
  initial := boundary.atCut
  step := step

/-- Require an interpretation for *each* possible concrete carryover. The
    first field additionally rules out a configuration with no possible
    concrete witness on any of the specified archived executions. -/
structure Boundary.Coverage : Prop where
  inhabited : ∀ start steps, old.initial start → Walk old start steps →
    ∃ actual, boundary.possible start steps actual
  represented : ∀ start steps actual, old.initial start → Walk old start steps →
    boundary.possible start steps actual → ∃ next, boundary.represents actual next

theorem Boundary.coversActual (covered : boundary.Coverage) (init : old.initial start)
    (past : Walk old start steps) (possible : boundary.possible start steps actual) :
    ∃ next, boundary.represents actual next ∧ boundary.atCut next := by
  obtain ⟨next, interpretation⟩ := covered.represented _ _ _ init past possible
  exact ⟨next, interpretation, start, steps, actual, init, past, possible, interpretation⟩

/-- For an enlarged model that can replay the old era, the *specific*
    archived observable history must reach every related new configuration. -/
structure HistoryRefinement (enlarged : System New NewEvent)
    (oldView : OldEvent → List O) (newView : NewEvent → List O) : Prop where
  coverage : boundary.Coverage
  replay : ∀ start steps actual next, old.initial start → Walk old start steps →
    boundary.possible start steps actual → boundary.represents actual next →
    ∃ root events, enlarged.initial root ∧ Prefix enlarged root events next ∧
      events.flatMap newView = (steps.map Prod.fst).flatMap oldView

theorem HistoryRefinement.reachable {enlarged : System New NewEvent}
    {oldView : OldEvent → List O} {newView : NewEvent → List O}
    (refinement : HistoryRefinement boundary enlarged oldView newView) (cut : boundary.atCut next) :
    Reachable enlarged next := by
  obtain ⟨start, steps, actual, hi, run, possible, related⟩ := cut
  obtain ⟨root, events, initial, path, _⟩ := refinement.replay _ _ _ _ hi run possible related
  exact ⟨root, events, initial, path⟩

/-- Expose the complete public prefix across the cut. A contract may correlate
    pre-update responses with post-update observations. -/
def HistoricalSafety (nextStep : New → NewEvent → New → Prop)
    (oldView : OldEvent → List O) (newView : NewEvent → List O)
    (allowed : List O → Prop) : Prop :=
  ∀ start steps actual next events final, old.initial start → Walk old start steps →
    boundary.possible start steps actual → boundary.represents actual next →
    Prefix (boundary.system nextStep) next events final →
    allowed ((steps.map Prod.fst).flatMap oldView ++ events.flatMap newView)

/-- Each deployment extends the *already extended* predecessor system. Only
    the oldest system has a fresh initial state. The cut predicate records the
    reviewed timing condition (for example, which phases admit a successor).
    Every possible handoff at every eligible cut is an initial configuration. -/
def System.continueFrom (previous : System Old OldEvent) (cut : Old → Prop)
    (carry : Old → New → Prop) (step : New → NewEvent → New → Prop) :
    System New NewEvent where
  initial next := ∃ last, Reachable previous last ∧ cut last ∧ carry last next
  step := step

/-- Never discard a reachable predecessor simply because the new model
    cannot decode its state or retain its continuations. -/
def System.CoversCut (previous : System Old OldEvent) (cut : Old → Prop)
    (carry : Old → New → Prop) : Prop :=
  ∀ last, Reachable previous last → cut last → ∃ next, carry last next

theorem System.CoversCut.initial {cut : Old → Prop} {carry : Old → New → Prop}
    (covered : old.CoversCut cut carry) (step : New → NewEvent → New → Prop)
    (reached : Reachable old last) (eligible : cut last) :
    ∃ next, carry last next ∧ (old.continueFrom cut carry step).initial next := by
  obtain ⟨next, h⟩ := covered last reached eligible
  exact ⟨next, h, last, reached, eligible, h⟩

/-- Recover both walks, including all intermediate states, without requiring
    the runtime to store a log. Apply recursively to expose earlier eras. -/
theorem System.reachable_continueFrom {cut : Old → Prop} {carry : Old → New → Prop}
    {step : New → NewEvent → New → Prop} :
    Reachable (old.continueFrom cut carry step) final ↔
      ∃ start past next future, old.initial start ∧ Walk old start past ∧
        cut (endState start past) ∧ carry (endState start past) next ∧
        Walk (old.continueFrom cut carry step) next future ∧ endState next future = final := by
  constructor
  · rintro ⟨next, _, ⟨last, ⟨start, _, init, path⟩, eligible, carried⟩, rest⟩
    obtain ⟨past, before, _, h⟩ := path.exists_walk
    obtain ⟨future, after, _, rfl⟩ := rest.exists_walk
    exact ⟨start, past, next, future, init, before, h.symm ▸ eligible, h.symm ▸ carried, after, rfl⟩
  · rintro ⟨start, past, next, future, init, before, eligible, carried, after, rfl⟩
    exact ⟨next, _, ⟨_, ⟨start, _, init, before.toPrefix⟩, eligible, carried⟩, after.toPrefix⟩

/-- A path-sensitive boundary that covers every concrete possibility also
    covers cuts when the handoff is determined by the last configuration. -/
theorem Boundary.Coverage.coversCut {boundary : Boundary old Concrete New}
    (covered : boundary.Coverage) {cut : Old → Prop} {carry : Old → New → Prop}
    (preserve : ∀ start steps actual next, old.initial start → Walk old start steps →
      cut (endState start steps) → boundary.possible start steps actual →
      boundary.represents actual next → carry (endState start steps) next) :
    old.CoversCut cut carry := by
  rintro last ⟨start, _, init, path⟩ eligible
  obtain ⟨steps, past, _, rfl⟩ := path.exists_walk
  obtain ⟨actual, possible⟩ := covered.inhabited _ _ init past
  obtain ⟨next, related⟩ := covered.represented _ _ _ init past possible
  exact ⟨next, preserve _ _ _ _ init past eligible possible related⟩

end PddEvolution
