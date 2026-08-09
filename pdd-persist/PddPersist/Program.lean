import PddCore.Application
import PddCore.Transition

namespace PddPersist

/-- The only primitive operation available to a logical persistence program. -/
inductive StoreEffect (spec : PddCore.ActionSpec) : Type -> Type where
  | execute (action : spec.Action) : StoreEffect spec (spec.Result action)

abbrev StoreM (spec : PddCore.ActionSpec) :=
  PddCore.EffectProgram (StoreEffect spec)

def execute
    (spec : PddCore.ActionSpec)
    (action : spec.Action)
    : StoreM spec (spec.Result action) :=
  PddCore.EffectProgram.perform (.execute action)

/-- Persistence uses Core's generic abstract transition event. -/
abbrev LogicalEvent (spec : PddCore.ActionSpec) :=
  PddCore.TransitionEvent spec

/-- Store effects as one component of a larger closed effect vocabulary. -/
inductive StoreEffectStep (spec : PddCore.ActionSpec) :
    {result : Type} ->
    StoreEffect spec result ->
    spec.State ->
    result ->
    spec.State ->
    List (LogicalEvent spec) ->
    Prop where
  | execute
      (action : spec.Action)
      (before after : spec.State)
      (result : spec.Result action)
      (valid : spec.step action before result after) :
      StoreEffectStep spec (.execute action) before result after
        [{ action := action
           result := result
           before := before
           after := after }]

abbrev effectSemantics
    (spec : PddCore.ActionSpec)
    : PddCore.EffectSemantics (StoreEffect spec) where
  State := spec.State
  Event := LogicalEvent spec
  step := StoreEffectStep spec

end PddPersist
