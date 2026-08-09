import Std

namespace PddCliProfile

structure OneShotOutput (Result Failure : Type) where
  renderSuccess : Result -> String
  renderFailure : Failure -> String
  usage : String
  successCode : UInt32 := 0
  failureCode : UInt32 := 1
  usageCode : UInt32 := 64

/--
Run one closed application program only when no command-line arguments were
supplied. Argument validation happens before `execute` is evaluated, so an
invalid invocation cannot open an application dependency.
-/
def runNoArgs
    (output : OneShotOutput Result Failure)
    (args : List String)
    (execute : IO (Except Failure Result))
    : IO UInt32 := do
  if args.isEmpty then
    match ← execute with
    | .ok result =>
        IO.println (output.renderSuccess result)
        pure output.successCode
    | .error failure =>
        IO.eprintln (output.renderFailure failure)
        pure output.failureCode
  else
    IO.eprintln output.usage
    pure output.usageCode

end PddCliProfile
