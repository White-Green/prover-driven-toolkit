import PddEvolution.Controller

namespace PddEvolution

variable {Op : Type → Type} {World : Type u} {Event : Type v} {Local Exit : Type}

/-- The adapter fixes the public observation of an actual primitive, including
    effects that may have occurred before a typed failure was reported. -/
structure NativeView (Op : Type → Type) (World : Type u) (Event : Type v) where
  world : Void IO.RealWorld → World
  events : {α : Type} → Op α → Void IO.RealWorld → α → Void IO.RealWorld → List Event
  failureEvents : {α : Type} → Op α → Void IO.RealWorld → IO.Error → Void IO.RealWorld → List Event

/-- A native exception identifies the issued operation and the actual final
    world, which may already contain its durable effect. -/
def NativeView.handlerRefines (view : NativeView Op World Event) (handler : PddCore.EffectHandler Op)
    (host : Platform Op World Event) : Prop :=
  ∀ {α} (op : Op α) before,
    match handler.run op before with
    | .ok answer after =>
      host.perform op (view.world before) answer (view.events op before answer after) (view.world after)
    | .error err after =>
      host.interrupted op (view.world before) (view.failureEvents op before err after) (view.world after)

/-- The interpreter and the verified transition consult exactly the same
    controller instruction. The primitive refinement is a premise of the
    runtime adapter, independent of the candidate controller. -/
theorem Controller.tickIO_refines (controller : Controller Op Local Exit) (localState : Local)
    {view : NativeView Op World Event} {handler : PddCore.EffectHandler Op}
    {host : Platform Op World Event} (refines : view.handlerRefines handler host)
    (before : Void IO.RealWorld) :
    match controller.tickIO handler localState before with
    | .ok status after =>
      ∃ events, (match controller.tick localState with
        | .perform op _ =>
          ∃ answer, handler.run op before = .ok answer after ∧ events = view.events op before answer after
        | .delay _ | .stop _ => events = []) ∧
        (host.system controller).step ⟨view.world before, .running localState⟩
          (.controller events) ⟨view.world after, status⟩
    | .error err after =>
      ∃ events, (match controller.tick localState with
        | .perform op _ => handler.run op before = .error err after ∧ events = view.failureEvents op before err after
        | _ => False) ∧
        (host.system controller).step ⟨view.world before, .running localState⟩
          (.controller events) ⟨view.world after, .running controller.initial⟩ := by
  cases instruction : controller.tick localState with
  | perform op next =>
    have h := refines op before
    cases observed : handler.run op before with
    | error err after =>
      simp only [observed] at h
      have failed : controller.tickIO handler localState before = .error err after := by
        rw [tickIO, instruction]
        change EST.bind (handler.run op) (fun a => EST.pure (Control.running (Exit := Exit) (next a))) before = _
        simp only [EST.bind, observed]
      rw [failed]
      exact ⟨_, ⟨observed, rfl⟩, .interrupted instruction h⟩
    | ok answer after =>
      simp only [observed] at h
      have returned : controller.tickIO handler localState before = .ok (.running (next answer)) after := by
        rw [tickIO, instruction]
        change EST.bind (handler.run op) (fun a => EST.pure (Control.running (Exit := Exit) (next a))) before = _
        simp only [EST.bind, observed, EST.pure]
      rw [returned]
      exact ⟨_, ⟨answer, observed, rfl⟩, .controller (instruction ▸ Instruction.Step.perform h)⟩
  | delay next =>
    simp only [tickIO, instruction, Instruction.execute, pure]
    exact ⟨[], rfl, .controller (instruction ▸ Instruction.Step.delay)⟩
  | stop result =>
    simp only [tickIO, instruction, Instruction.execute, pure]
    exact ⟨[], rfl, .controller (instruction ▸ Instruction.Step.stop)⟩

end PddEvolution
