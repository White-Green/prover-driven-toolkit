namespace PddCore

universe u

/--
A reified effectful computation. The result of an operation is passed to its
continuation, so later operations may depend on values observed at runtime.
-/
inductive EffectProgram (Op : Type u -> Type u) (alpha : Type u) : Type (u + 1) where
  | pure (value : alpha)
  | call {beta : Type u} (operation : Op beta)
      (next : beta -> EffectProgram Op alpha)

namespace EffectProgram

variable {Op TargetOp m : Type u -> Type u}
variable {alpha beta : Type u}

def bind
    (program : EffectProgram Op alpha)
    (next : alpha -> EffectProgram Op beta)
    : EffectProgram Op beta :=
  match program with
  | .pure value => next value
  | .call operation continueWith =>
      .call operation fun result => bind (continueWith result) next

instance : Monad (EffectProgram Op) where
  pure := .pure
  bind := bind

def perform (operation : Op alpha) : EffectProgram Op alpha :=
  .call operation .pure

/-- Replace primitive operations while preserving their result types. -/
def hoist
    (mapOperation : {result : Type u} -> Op result -> TargetOp result)
    (program : EffectProgram Op alpha)
    : EffectProgram TargetOp alpha :=
  match program with
  | .pure value => .pure value
  | .call operation next =>
      .call (mapOperation operation) fun result =>
        hoist mapOperation (next result)

/-- Compile one primitive operation into a target effect program. -/
def interpret
    (handler : {result : Type u} -> Op result -> EffectProgram TargetOp result)
    (program : EffectProgram Op alpha)
    : EffectProgram TargetOp alpha :=
  match program with
  | .pure value => .pure value
  | .call operation next =>
      handler operation >>= fun result =>
        interpret handler (next result)

/-- Execute a reified program through a conventional Lean monad. -/
def run
    [Monad m]
    (handler : {result : Type u} -> Op result -> m result)
    (program : EffectProgram Op alpha)
    : m alpha :=
  match program with
  | .pure value => (Pure.pure value : m alpha)
  | .call operation next =>
      handler operation >>= fun result =>
        run handler (next result)

end EffectProgram

/-- A compositional effect vocabulary for programs that use several adapters. -/
inductive EffectSum
    (Left Right : Type u -> Type u)
    (alpha : Type u)
    : Type u where
  | left (operation : Left alpha)
  | right (operation : Right alpha)

namespace EffectSum

variable {Left Right Target : Type u -> Type u}
variable {alpha : Type u}

def fold
    (left : {result : Type u} -> Left result -> Target result)
    (right : {result : Type u} -> Right result -> Target result)
    : {result : Type u} -> EffectSum Left Right result -> Target result
  | _, .left operation => left operation
  | _, .right operation => right operation

end EffectSum

end PddCore
