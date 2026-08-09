import Std.Sync.Mutex
import PddClock.Failure
import PddClock.Service

namespace PddClock.Runtime

structure Interpreter where
  private mk ::
  private lastObservation : Std.Mutex (Option Nat)
  profile : PddClock.RuntimeProfile

def Interpreter.open
    (config : PddClock.RuntimeConfig := {}) : IO Interpreter := do
  let profile := config.profile
  unless decide profile.Valid do
    throw <| IO.userError "clock runtime profile is invalid"
  pure ⟨← Std.Mutex.new none, profile⟩

def Interpreter.openResult
    (config : PddClock.RuntimeConfig := {}) :
    IO (Except PddClock.Failure Interpreter) := do
  try
    pure (.ok (← Interpreter.open config))
  catch error =>
    pure (.error (.unavailable error.toString))

/-- An interpreter whose executable profile is tied to one reviewed config. -/
structure ConfiguredInterpreter (config : PddClock.RuntimeConfig) where
  interpreter : Interpreter
  profile_eq : interpreter.profile = config.profile

def ConfiguredInterpreter.openResult
    (config : PddClock.RuntimeConfig) :
    IO (Except PddClock.Failure (ConfiguredInterpreter config)) := do
  try
    let profile := config.profile
    unless decide profile.Valid do
      throw <| IO.userError "clock runtime profile is invalid"
    let interpreter : Interpreter := ⟨← Std.Mutex.new none, profile⟩
    pure (.ok { interpreter, profile_eq := rfl })
  catch error =>
    pure (.error (.unavailable error.toString))

private def rawUnixSeconds : IO Nat := do
  let timestamp ← Std.Time.Timestamp.now
  pure timestamp.toSecondsSinceUnixEpoch.val.toNat

private def Interpreter.readUnixSeconds
    (interpreter : Interpreter) : IO Nat := do
  let raw ← rawUnixSeconds
  interpreter.lastObservation.atomically fun state => do
    let previous ← state.get
    let observed := PddClock.Service.normalizeReading previous raw
    state.set (some observed)
    pure observed

private def Interpreter.run
    (interpreter : Interpreter)
    (operation : PddClock.Service.Effect result) : IO result :=
  match operation with
  | .unixSeconds => interpreter.readUnixSeconds

def Interpreter.handler
    (interpreter : Interpreter) :
    PddCore.EffectHandler PddClock.Service.Effect where
  run := interpreter.run

def Interpreter.fallibleHandler
    (interpreter : Interpreter) :
    PddCore.FallibleEffectHandler PddClock.Service.Effect PddClock.Failure where
  run operation := do
    try
      pure (.ok (← interpreter.run operation))
    catch error =>
      pure (.error (.unavailable error.toString))

def ConfiguredInterpreter.handler
    (configured : ConfiguredInterpreter config) :
    PddCore.EffectHandler PddClock.Service.Effect :=
  configured.interpreter.handler

def ConfiguredInterpreter.fallibleHandler
    (configured : ConfiguredInterpreter config) :
    PddCore.FallibleEffectHandler PddClock.Service.Effect PddClock.Failure :=
  configured.interpreter.fallibleHandler

end PddClock.Runtime
