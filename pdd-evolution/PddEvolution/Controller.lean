import PddCore.Runtime
import PddEvolution.System

namespace PddEvolution

inductive Control (Local Exit : Type) where
  | running (localState : Local)
  | stopped (result : Exit)
  deriving DecidableEq, Repr

/-- Each scheduling turn requests at most one capability. A result-dependent
    continuation computes the local state to use on the next turn. -/
inductive Instruction (Op : Type → Type) (Local Exit : Type) where
  | perform {α : Type} (op : Op α) (next : α → Local)
  | delay (next : Local)
  | stop (result : Exit)

structure Controller (Op : Type → Type) (Local Exit : Type) where
  initial : Local
  tick : Local → Instruction Op Local Exit

def Instruction.execute [Monad m] (handle : {α : Type} → Op α → m α) :
    Instruction Op Local Exit → m (Control Local Exit)
  | .perform op next => return .running (next (← handle op))
  | .delay next => pure (.running next)
  | .stop result => pure (.stopped result)

def Controller.tickIO (controller : Controller Op Local Exit) (handler : PddCore.EffectHandler Op)
    (localState : Local) : IO (Control Local Exit) :=
  (controller.tick localState).execute handler.run

/-- Resume from the supplied local checkpoint, executing the same single-turn
    interpreter until the controller stops. A retrying update may run forever. -/
def Controller.runIO (controller : Controller Op Local Exit) (handler : PddCore.EffectHandler Op)
    (localState : Local) : IO Exit :=
  IO.iterate localState fun current => do
    match ← controller.tickIO handler current with
    | .running next => return .inl next
    | .stopped result => return .inr result

inductive Signal where
  | preserve
  | restart
  deriving DecidableEq, Repr

inductive Turn (Event : Type v) where
  | application (events : List Event)
  | environment (events : List Event)
  | controller (events : List Event)
  deriving DecidableEq, Repr

def Turn.events : Turn E → List E
  | .application xs | .environment xs | .controller xs => xs

structure Config (World : Type u) (Local Exit : Type) where
  world : World
  control : Control Local Exit
  deriving DecidableEq, Repr

/-- Application continuations, messages, durable checkpoints and deployed
    code belong to the adapter's World. Restart resets the updater's local
    memory. An adapter specifies what survives in the resulting world. -/
structure Platform (Op : Type → Type) (World : Type u) (Event : Type v) where
  initial : World → Prop
  perform : {α : Type} → Op α → World → α → List Event → World → Prop
  application : World → List Event → World → Prop
  environment : World → List Event → Signal → World → Prop
  /-- The submitted primitive may commit and lose its reply. Its continuation
      has not received a value; a supervisor can restart at the initial tick. -/
  interrupted : {α : Type} → Op α → World → List Event → World → Prop :=
    fun _ _ _ _ => False

variable {Op : Type → Type} {World : Type u} {Event : Type v} {Local Exit : Type}

def Signal.apply (controller : Controller Op Local Exit) (signal : Signal)
    (current : Control Local Exit) : Control Local Exit :=
  match signal with
  | .preserve => current
  | .restart => .running controller.initial

inductive Instruction.Step (host : Platform Op World Event) :
    Instruction Op Local Exit → World → List Event → Config World Local Exit → Prop where
  | perform (observed : host.perform op w response events w') :
      Step host (.perform op next) w events ⟨w', .running (next response)⟩
  | delay : Step host (.delay next) w [] ⟨w, .running next⟩
  | stop : Step host (.stop result) w [] ⟨w, .stopped result⟩

inductive Platform.Step (host : Platform Op World Event) (controller : Controller Op Local Exit) :
    Config World Local Exit → Turn Event → Config World Local Exit → Prop where
  | application (step : host.application w events w') :
      Step host controller ⟨w, status⟩ (.application events) ⟨w', status⟩
  | environment (step : host.environment w events signal w') :
      Step host controller ⟨w, status⟩ (.environment events) ⟨w', signal.apply controller status⟩
  | controller (step : Instruction.Step host (controller.tick localState) w events next) :
      Step host controller ⟨w, .running localState⟩ (.controller events) next
  | interrupted (issued : controller.tick localState = .perform op next)
      (failed : host.interrupted op w events w') :
      Step host controller ⟨w, .running localState⟩ (.controller events) ⟨w', .running controller.initial⟩

def Platform.system (host : Platform Op World Event) (controller : Controller Op Local Exit) :
    System (Config World Local Exit) (Turn Event) where
  initial := fun c => host.initial c.world ∧ c.control = .running controller.initial
  step := host.Step controller

/-- A deterministic handler for tests or pure executable backends. The
    refinement condition below quantifies over every input world. -/
abbrev ObservedHandler (Op : Type → Type) (World : Type u) (Event : Type v) :=
  {α : Type} → Op α → World → α × (List Event × World)

def ObservedHandler.agrees (handler : ObservedHandler Op World Event) (host : Platform Op World Event) :
    Prop :=
  ∀ {α} (op : Op α) w,
    let (response, es, w') := handler op w
    host.perform op w response es w'

def Instruction.runObserved (instruction : Instruction Op Local Exit)
    (handler : ObservedHandler Op World Event) (w : World) : List Event × Config World Local Exit :=
  match instruction with
  | .perform op next => let (answer, es, w') := handler op w
                        (es, ⟨w', .running (next answer)⟩)
  | .delay next => ([], ⟨w, .running next⟩)
  | .stop value => ([], ⟨w, .stopped value⟩)

theorem Instruction.runObserved_sound (instruction : Instruction Op Local Exit)
    {handler : ObservedHandler Op World Event} {host : Platform Op World Event}
    (sound : ObservedHandler.agrees handler host) (w : World) :
    let (events, next) := instruction.runObserved handler w
    Instruction.Step host instruction w events next := by
  cases instruction with
  | perform op next =>
    have h := sound op w
    generalize observed : handler op w = outcome at *
    obtain ⟨response, events, after⟩ := outcome
    simpa [runObserved, observed] using (Step.perform (next := next) h)
  | delay => exact .delay
  | stop => exact .stop

end PddEvolution
