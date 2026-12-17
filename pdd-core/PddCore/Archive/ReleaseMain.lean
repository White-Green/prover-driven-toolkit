import PddCore.Archive.Args
import PddCore.Archive.History

open System Lean PddCore.Archive

def main (args : List String) : IO UInt32 := do
  match args with
  | "freeze" :: rest =>
    let a ← Args.parse [("--policy", 1), ("--parent", 1)] rest
    let #[root] := a.positional | throw (IO.userError "freeze ARCHIVE_ROOT --policy POLICY [--parent DIR]")
    let (revision, pin) ← History.freeze root (← a.required "--policy")
      ((a.many "--parent").map FilePath.mk).toArray
    IO.println s!"{revision} {pin}"
  | "verify" :: rest =>
    let a ← Args.parse [("--linked", 0), ("--parent", 1)] rest
    let #[revision, dir, pin] := a.positional | throw (IO.userError "verify RELEASE DIR SHA256 [--linked] [--parent DIR]")
    let metadata ← Release.verify dir pin (some revision)
    let linked := a.options.any (·.1 == "--linked")
    let parents := ((a.many "--parent").map FilePath.mk).toArray
    if Release.isHistory metadata then
      History.check dir metadata parents linked
      IO.println s!"Verified proof history {revision} ({(← fields (← field metadata "files")).length} source files)"
    else ensure (!linked && parents.isEmpty) "a full build source cannot be used as a linked proof history"
  | "build-source" :: rest =>
    let a ← Args.parse [("--entry", 1), ("--binary", 2), ("--workspace", 1), ("--toolchain", 1)] rest
    let #[revision, out] := a.positional | throw (IO.userError "build-source RELEASE OUTPUT --entry MODULE:DECLARATION")
    let bins := a.options.filterMap fun (k, vs) => match k, vs with
      | "--binary", [name, path] => some (name, FilePath.mk path)
      | _, _ => none
    IO.println (← Release.buildSource (← readJson (← a.required "--workspace").toUTF8)
      out revision (a.many "--entry") bins (← a.required "--toolchain"))
  | _ => throw (IO.userError "expected freeze, build-source, or verify")
  return 0
