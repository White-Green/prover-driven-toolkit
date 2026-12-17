import PddPersist.Deployment

namespace PddPersist.Deployment

open PddCore

variable {Rev Phase World Event : Type} {rs : Rev → Release}

/-- Carry the source invocation in the erased vocabulary. The legacy adapter
    API receives ordinary metadata while the deployment interpretation retains
    the input, release-specific effect and dependent result type. -/
abbrev Tagged (rs : Rev → Release) (α : Type) := (call : Call rs) × (rs call.revision).Op α

def Frame.invocation (version : Rev → ReleaseVersion) (frame : Frame rs) : Invocation (Tagged rs) :=
  { context := frame.call.context version
    resultType := frame.call.Output
    program := frame.remaining.hoist (fun op => ⟨frame.call, op⟩) }

def Model.protocol (m : Model rs Phase World Event) (version : Rev → ReleaseVersion) :
    ProtocolSemantics (Tagged rs) where
  State := World
  Event := Event
  step context tagged before result after events :=
    context = tagged.1.context version ∧ m.effect tagged.1 tagged.2 before result after events

def Observation.incoming (version : Rev → ReleaseVersion) :
    Observation rs Phase Event → List (Invocation (Tagged rs))
  | .admitted call => [call.start.invocation version]
  | _ => []

def Observation.isSchedulerStep : Observation rs Phase Event → Prop
  | .admitted _ | .performed _ _ | .returned _ _ => True
  | _ => False

/-- Erasing a successful application step gives a step of the existing PDD
    scheduler with the same store and live continuations. Admission supplies
    the newly accepted entry in its waiting list. History can start with any
    existing events and completions, so consecutive fragments can be composed. -/
theorem Step.protocolStep {m : Model rs Phase World Event}
    (version : Rev → ReleaseVersion) (step : Step m a obs b) (ordinary : obs.isSchedulerStep)
    (completed : List (CompletedInvocation (Tagged rs))) (eid : EventId)
    (events : List (ProtocolEventEnvelope (m.protocol version))) :
    ∃ final : ProtocolSchedulerState (m.protocol version),
      ProtocolSchedulerStep (m.protocol version)
        { state := a.world, waiting := obs.incoming version,
          pending := a.pending.map (Frame.invocation version),
          completed, nextEventId := eid, events } final ∧
      final.waiting = [] ∧ final.state = b.world ∧
      final.pending = b.pending.map (Frame.invocation version) := by
  cases step with
  | admit c actor r i _ _ =>
    exact ⟨_, .start [] [] _ _ _ _ _ _, rfl, rfl, rfl⟩
  | perform c left right call op next scheduled effect =>
    rename_i α value after emitted
    rw [scheduled]
    simp only [List.map_append, List.map_cons]
    have runs := ProtocolSchedulerStep.perform (semantics := m.protocol version)
      (left.map (Frame.invocation version)) (right.map (Frame.invocation version))
      (call.context version) ⟨call, op⟩
      (fun result => (next result).hoist (fun action => ⟨call, action⟩))
      value a.world after emitted completed eid events [] ⟨rfl, effect⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append] at runs
    exact ⟨_, runs, rfl, rfl, rfl⟩
  | finish c left right call value scheduled =>
    rw [scheduled]
    simp only [List.map_append, List.map_cons]
    have runs := ProtocolSchedulerStep.finish (semantics := m.protocol version)
      (left.map (Frame.invocation version)) (right.map (Frame.invocation version))
      (call.context version) value a.world completed eid events []
    simp only [List.append_assoc, List.cons_append, List.nil_append] at runs
    exact ⟨_, runs, rfl, rfl, rfl⟩
  | fail | rollout | recover | interrupt | environment => exact False.elim ordinary

end PddPersist.Deployment
