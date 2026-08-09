import PddCore.Project

namespace PddCore.Command

def boolExitCode (ok : Bool) : UInt32 :=
  if ok then 0 else 1

def printTargets (project : Project) : IO UInt32 := do
  for target in project.runtimeTargets do
    if target.description.isEmpty then
      IO.println target.id
    else
      IO.println s!"{target.id}: {target.description}"
  pure 0

def dispatch (project : Project) : List String -> IO UInt32
  | "init" :: _ =>
      boolExitCode <$> project.init
  | "generate" :: args => do
      if args.contains "--check" then
        boolExitCode <$> project.checkGenerated
      else
        boolExitCode <$> project.writeGenerated
  | "policy" :: _ =>
      boolExitCode <$> project.checkPolicy
  | "check" :: args =>
      boolExitCode <$> project.check (!args.contains "--no-llm")
  | "run" :: target :: args =>
      project.runTarget target args
  | "targets" :: _ =>
      printTargets project
  | "run" :: [] => do
      IO.eprintln "missing runtime target"
      pure 1
  | command :: _ => do
      IO.eprintln s!"unknown pdd command `{command}`"
      pure 1
  | [] => do
      IO.eprintln "missing pdd command"
      pure 1

end PddCore.Command
