import PddCore.Archive.Args
import PddCore.Archive.Update

open System PddCore.Archive

def main (args : List String) : IO UInt32 := do
  match args with
  | "freeze" :: rest =>
    let a ← Args.parse [("--parent", 1), ("--companion", 1), ("--lake", 1), ("--core-dir", 1)] rest
    let #[plan, source, pin, out] := a.positional | throw (IO.userError "freeze PLAN SOURCE SOURCE_SHA OUTPUT")
    IO.println (← Update.freeze plan source pin out ((a.many "--parent").map FilePath.mk)
      ((a.many "--companion").map FilePath.mk) (← a.required "--lake") (← a.required "--core-dir"))
    return 0
  | command :: rest =>
    ensure (command == "check" || command == "apply") "expected freeze, check, or apply"
    let apply := command == "apply"
    let opts := [("--target", 1), ("--expect-runner-sha256", 1), ("--expect-target-sha256", 1)]
    let a ← Args.parse (if apply then ("--receipt", 1) :: opts else opts) rest
    let #[path, pin] := a.positional | throw (IO.userError s!"{command} UPDATE SHA256 --target CONFIG")
    Update.operate path pin (← a.required "--target") apply (← a.optional "--expect-runner-sha256")
      (← a.optional "--expect-target-sha256") ((← a.optional "--receipt").map FilePath.mk)
  | _ => throw (IO.userError "expected freeze, check, or apply")
