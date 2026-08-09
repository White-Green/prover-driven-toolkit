import PddClock

private def expectEqual (label : String) (actual expected : Nat) : IO Unit :=
  unless actual == expected do
    throw <| IO.userError s!"{label}: expected {expected}, got {actual}"

def main : IO Unit := do
  expectEqual "first reading" (PddClock.Service.normalizeReading none 10) 10
  expectEqual "forward reading"
    (PddClock.Service.normalizeReading (some 10) 12) 12
  expectEqual "rollback clamp"
    (PddClock.Service.normalizeReading (some 10) 7) 10
  let interpreter ← PddClock.Runtime.Interpreter.open
  let first ← interpreter.handler.run .unixSeconds
  let second ← interpreter.handler.run .unixSeconds
  unless first <= second do
    throw <| IO.userError "clock interpreter observations moved backwards"
  let config : PddClock.RuntimeConfig :=
    { assumedMaximumAbsoluteErrorSeconds := some 60 }
  let configured ←
    match ← PddClock.Runtime.ConfiguredInterpreter.openResult config with
    | .ok configured => pure configured
    | .error failure =>
        throw <| IO.userError s!"configured clock failed to open: {repr failure}"
  unless decide (configured.interpreter.profile = config.profile) do
    throw <| IO.userError "configured clock lost its reviewed profile"
  let requirements : PddClock.RuntimeRequirements :=
    { acceptedSources := [.systemUtc]
      maximumResolutionSeconds := 1
      maximumAbsoluteErrorSeconds := some 60 }
  unless config.profile.meetsBool requirements do
    throw <| IO.userError "configured clock does not meet its requirements"
  let configuredFirst ← configured.handler.run .unixSeconds
  let configuredSecond ← configured.handler.run .unixSeconds
  unless configuredFirst <= configuredSecond do
    throw <| IO.userError
      "configured clock interpreter observations moved backwards"
