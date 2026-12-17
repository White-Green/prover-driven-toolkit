import PddCore.StateHistory
import PddCore.ReleasePreparation

def main : List String → IO UInt32
  | "spec" :: args => PddCore.StateHistory.run args
  | "release" :: args => PddCore.ReleasePreparation.run args
  | _ => throw <| IO.userError "expected spec or release"
