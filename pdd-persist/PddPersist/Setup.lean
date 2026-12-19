import PddCore.Runtime
import PddPersist.Config
import PddPersist.Failure

namespace PddPersist

/-- Reviewed adapter setup. Configuration grants capabilities, but only the
    selected interpreters are opened. The operation type records the choice. -/
structure Setup (cfg : Config) (Op : Type → Type) where
  private mk ::
  Handle : Type
  openResult : IO (Except Failure Handle)
  handler : Handle → PddCore.FallibleEffectHandler Op Failure

namespace Setup

variable {cfg : Config}

def pure {Op : Type → Type} (empty : ∀ {α}, Op α → False) : Setup cfg Op :=
  ⟨Unit, Pure.pure (.ok ()), fun _ => { run := fun op => False.elim (empty op) }⟩

def activate {Handle : Type} (driver : Driver) (_allowed : driver ∈ cfg.drivers)
    (start : IO (Except Failure Handle))
    (interpret : Handle → PddCore.FallibleEffectHandler driver.Op Failure) : Setup cfg driver.Op :=
  ⟨Handle, start, interpret⟩

def sum {Left Right : Type → Type} (left : Setup cfg Left) (right : Setup cfg Right) :
    Setup cfg (PddCore.EffectSum Left Right) :=
  let start : IO (Except Failure (left.Handle × right.Handle)) := do
    match ← left.openResult with
    | .error failure => return .error failure
    | .ok l => return (← right.openResult).map fun r => (l, r)
  ⟨_, start, fun pair => (left.handler pair.1).sum (right.handler pair.2)⟩

/-- The server receives a handler only after the chosen setup succeeds.
    Do not expose adapter diagnostics or substitute an empty store on failure. -/
def run {Op : Type → Type} (setup : Setup cfg Op)
    (serve : PddCore.FallibleEffectHandler Op Failure → List String → IO UInt32)
    (args : List String) : IO UInt32 := do
  match ← setup.openResult with
  | .ok client => serve (setup.handler client) args
  | .error failure =>
    IO.eprintln s!"Persistent store setup failed ({repr failure.kind})"
    return 1

end Setup
end PddPersist
