import PddCore.Transition

namespace PddPersist

/-- A successful operation must admit an explanation against a reviewed
    observation of the actual databases. Keys are fixed by the input and
    pre-state. In particular the compiler cannot pick different records
    for the read-back. A partial reader must account for omitted effects
    separately (e.g. append-only history in an application's frame). -/
def ObservedCommit {World Keys : Type} (spec : PddCore.ActionSpec)
    (keys : spec.Action → World → Keys → Prop)
    (observe : Keys → World → spec.State → Prop)
    (published : Keys → World → spec.State → Prop)
    (action : spec.Action) (before : World) (result : spec.Result action) (after : World) : Prop :=
  ∃ selection source target, keys action before selection ∧
    observe selection before source ∧ published selection after target ∧
    spec.step action source result target

end PddPersist
