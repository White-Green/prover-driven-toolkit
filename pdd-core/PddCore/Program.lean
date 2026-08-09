import Std

namespace PddCore

universe v

/-- A relational account of running an effectful Lean computation. -/
structure ExecutionModel (m : Type -> Type v) where
  State : Type
  Trace : Type
  runs : {alpha : Type} -> m alpha -> State -> alpha -> State -> Trace -> Prop

/-- A possibly dependent request/response interface implemented by one Lean function. -/
structure Program (m : Type -> Type v) where
  Request : Type
  Response : Request -> Type
  run : (request : Request) -> m (Response request)

/-- A contract over externally observable executions of a program. -/
structure ProgramSpec
    {m : Type -> Type v}
    (model : ExecutionModel m)
    (Request : Type)
    (Response : Request -> Type) where
  pre : Request -> model.State -> Prop := fun _ _ => True
  post :
    (request : Request) ->
    model.State ->
    Response request ->
    model.State ->
    model.Trace ->
    Prop

def ProgramSatisfies
    {m : Type -> Type v}
    (model : ExecutionModel m)
    (program : Program m)
    (spec : ProgramSpec model program.Request program.Response)
    : Prop :=
  forall request before response after events,
    spec.pre request before ->
    model.runs (program.run request) before response after events ->
    spec.post request before response after events

def stateMExecutionModel (state : Type) : ExecutionModel (StateM state) where
  State := state
  Trace := List PUnit
  runs := fun program before response after events =>
    And (program before = (response, after)) (events = [])

end PddCore
