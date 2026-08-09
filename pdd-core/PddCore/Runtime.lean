import PddCore.Application
import Std.Time

namespace PddCore

/--
A package-owned interpreter for one closed effect vocabulary. Applications
construct `EffectProgram` values; only adapter packages construct handlers.
-/
structure EffectHandler (Op : Type -> Type) where
  run : {result : Type} -> Op result -> IO result

namespace EffectHandler

variable {Left Right : Type -> Type}

def sum
    (left : EffectHandler Left)
    (right : EffectHandler Right)
    : EffectHandler (EffectSum Left Right) where
  run operation :=
    match operation with
    | .left operation => left.run operation
    | .right operation => right.run operation

end EffectHandler

/--
A runtime handler whose adapter failures remain typed data. Native exceptions
must be caught at the adapter boundary before constructing this handler.
-/
structure FallibleEffectHandler (Op : Type -> Type) (Failure : Type) where
  run : {result : Type} -> Op result -> IO (Except Failure result)

namespace FallibleEffectHandler

variable {Left Right : Type -> Type}
variable {LeftFailure RightFailure Failure : Type}

def mapFailure
    (handler : FallibleEffectHandler Left LeftFailure)
    (map : LeftFailure -> Failure)
    : FallibleEffectHandler Left Failure where
  run operation := do
    match ← handler.run operation with
    | .ok value => pure (.ok value)
    | .error failure => pure (.error (map failure))

def sum
    (left : FallibleEffectHandler Left Failure)
    (right : FallibleEffectHandler Right Failure)
    : FallibleEffectHandler (EffectSum Left Right) Failure where
  run operation :=
    match operation with
    | .left operation => left.run operation
    | .right operation => right.run operation

end FallibleEffectHandler

def runEffect
    (handler : EffectHandler Op)
    (program : EffectProgram Op alpha)
    : IO alpha :=
  program.run handler.run

/--
Executes a reified program without turning adapter failures into exceptions.
The continuation is entered only after the primitive operation succeeded.
-/
def runEffectFallible
    (handler : FallibleEffectHandler Op Failure)
    : EffectProgram Op alpha -> IO (Except Failure alpha)
  | .pure value => pure (.ok value)
  | .call operation next => do
      match ← handler.run operation with
      | .ok value => runEffectFallible handler (next value)
      | .error failure => pure (.error failure)

end PddCore
