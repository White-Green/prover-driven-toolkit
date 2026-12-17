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

private def historyCommand (family : String) (args : List String) : IO UInt32 := do
  let child ← IO.Process.spawn {
    cmd := ← lakeExecutable
    args := #["exe", "pdd_core/PddHistoryTool", family] ++ args.toArray
    env := lakeChildEnv }
  child.wait

def dispatch (project : Project) : List String -> IO UInt32
  | "spec" :: args => historyCommand "spec" args
  | "release" :: args => historyCommand "release" args
  | "freeze" :: args => runReleaseArchive ("freeze" :: args)
  | ["generated-inputs", output] => do
    let files ← project.collectGeneratedFiles
    IO.FS.writeFile output (Lean.toJson (files.map fun f => normalizePath f.1)).compress
    return 0
  | ["spec-inputs", output] => do
    -- Re-render the reviewed inputs in memory. Build only the public contract
    -- roots, so an implementation that has not caught up cannot block a spec PR.
    unless ← project.validateVerificationScope false do return 1
    unless ← project.checkGenerated do return 1
    let roots := (project.verificationTargets.filter (·.scope == .nonLlm)).map (·.artifact.rootModule)
    IO.FS.writeFile output (Lean.toJson roots).compress
    return 0
  | ["edition-grants", output] => do
    let mut grants := #[]
    for target in project.verificationTargets do
      if target.scope != .full then continue
      let some check := target.assumptionCheck? | continue
      let rules := (project.materializeAssumptionCheck check).rules.map fun rule => Lean.Json.mkObj [
        ("declarations", Lean.toJson (rule.declarations.map (·.toString))),
        ("allowedAxioms", Lean.toJson (rule.allowedAxioms.map (·.name.toString)))]
      grants := grants.push (Lean.Json.mkObj [("module", Lean.toJson target.artifact.rootModule),
        ("rules", Lean.toJson rules)])
    IO.FS.writeFile output (Lean.Json.mkObj [("grants", .arr grants),
      ("runtimeTargets", Lean.toJson (project.runtimeTargets.map (·.buildTarget)))]).compress
    return 0
  | ["edition-policy", request] => do
    let input : EditionSourceRequest ← IO.ofExcept <| (Lean.Json.parse (← IO.FS.readFile request)).bind Lean.fromJson?
    let some policy := project.sourcePolicy? | throw <| IO.userError "Missing edition source policy"
    boolExitCode <$> policy.checkEditionSources input
  | "init" :: _ =>
      boolExitCode <$> project.init
  | "generate" :: args => do
      if args.contains "--check" then
        boolExitCode <$> project.checkGenerated
      else
        boolExitCode <$> project.writeGenerated
  | "policy" :: _ =>
      boolExitCode <$> project.checkPolicy
  | ["check", "--restored-source", manifest, pin] =>
      boolExitCode <$> project.check true (some (manifest, pin))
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
