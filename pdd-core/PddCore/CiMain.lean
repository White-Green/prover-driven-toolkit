import PddCore.Ci

def main (args : List String) : IO UInt32 := do
  try
    PddCore.Ci.run args
    return 0
  catch e =>
    IO.eprintln s!"pdd.ci: {e}"
    return 1
