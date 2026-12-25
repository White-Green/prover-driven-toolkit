import Lean.Parser.Module
import PddCore.StateHistory.Manifest

namespace PddCore.StateHistory.Editable
open Lean System PddCore.Archive

/- The files under State/ are the user's ordinary Lean sources. Each seal
   materializes them under a permanent module name in State/archive/. Even
   the current node has an immutable copy, so rolling to a new revision
   cannot change the meaning of an import by a previous release. -/

private def sourceText (dir name : String) : IO String := do
  let path ← checkedPath "." (dir ++ "/" ++ name)
  let some source := String.fromUTF8? (← IO.FS.readBinFile path)
    | throw <| IO.userError s!"expected UTF-8 text in {path}"
  return source.replace "\r\n" "\n"

/-- Insert the version namespace after Lean's header. Only the import of the
    current editable type in FromParent is redirected. Keep comments and
    string literals intact, and never rewrite a declaration name by regex. -/
private def versioned (dir id file : String) : IO String := do
  let ns := declPrefix id
  let input := Parser.mkInputContext (← sourceText dir file) file
  let (header, _, messages) ← Parser.parseHeader input
  ensure (!messages.hasErrors) s!"invalid import header in {dir}/{file}"
  let `(Parser.Module.header| $[module]? $[prelude]? $imports*) := header
    | throw <| IO.userError s!"unsupported module header in {dir}/{file}"
  let bytes := input.inputString.toUTF8
  let stop := (header.raw.getTailPos?.getD 0).byteIdx
  let mut pre := String.fromUTF8! (bytes.extract 0 stop)
  if file == "FromParent.lean" then
    let mut found := false
    for imp in imports do
      let `(Parser.Module.import| $[public]? $[meta]? import $[all]? $mod) := imp
        | throw <| IO.userError s!"unsupported import in {dir}/{file}"
      if mod.getId == (dir ++ ".State").toName then
        ensure (!found) s!"duplicate {dir}.State import"
        pre := String.fromUTF8! (bytes.extract 0 mod.raw.getPos?.get!.byteIdx) ++
          ns ++ ".State" ++ String.fromUTF8! (bytes.extract mod.raw.getTailPos?.get!.byteIdx stop)
        found := true
    ensure found s!"{dir}/{file} must import {dir}.State"
  let body := String.fromUTF8! (bytes.extract stop bytes.size)
  return pre ++ s!"\n\nnamespace {ns}\n" ++ body ++ s!"\nend {ns}\n"

private def render (dir id : String) (hasParent : Bool) : IO (List GeneratedFile) := do
  checkId dir id
  let migration ← checkedPath "." (dir ++ "/FromParent.lean")
  ensure ((← migration.pathExists) == hasParent)
    s!"{dir}/FromParent.lean is required exactly when a parent exists"
  let names := ["State.lean"] ++ (if hasParent then ["FromParent.lean"] else [])
  names.mapM fun name => do
    return (← checkedPath "." (nodeDir id ++ "/" ++ name), ← versioned dir id name)

def checkCurrent (dir : String) (current : Node) : IO Unit := do
  -- A historical commit may predate fixed editing paths altogether. Once
  -- present, the two inputs must reconstruct the exact sealed legacy bytes.
  if !isArchivedId current.node && !(← (← checkedPath "." (dir ++ "/State.lean")).pathExists) &&
      !(← (← checkedPath "." (dir ++ "/FromParent.lean")).pathExists) then return
  for (path, expected) in ← render dir current.node current.parent.isSome do
    ensure ((← IO.FS.readBinFile path) == expected.toUTF8)
      s!"{dir}/ differs from {current.node}. Run pdd.spec next before editing a sealed state."

private def start (dir : String) (cfg : Config) (parent : Option Node) : IO Unit := do
  let file ← checkedPath "." (dir ++ "/State.lean")
  if !(← file.pathExists) then
    let source ← match parent with
      | none => pure "structure SurfaceState where\n  deriving DecidableEq\n\nabbrev DurableSurfaceState := SurfaceState\ndef durableSurfaceState (s : SurfaceState) := s\n"
      | some old => do
        -- The first draft after an older commit without an editable copy.
        ensure (!isArchivedId old.node) s!"missing {dir}/State.lean"
        let ns := declPrefix old.node
        let names := cfg.aliases ++ ["SurfaceState", "DurableSurfaceState", "durableSurfaceState"]
        pure <| s!"import {ns}.State\n\n" ++ String.join (names.map fun n => s!"abbrev {n} := @{ns}.{n}\n")
    writeGeneratedFiles [(dir ++ "/State.lean", source)]
  if let some old := parent then
    let path ← checkedPath "." (dir ++ "/FromParent.lean")
    -- On retry replace the last migration only while it is still byte-for-byte
    -- the sealed one. Never discard work on the new draft.
    if ← path.pathExists then
      if old.parent.isNone then return
      let saved ← checkedPath "." (nodeDir old.node ++ "/FromParent.lean")
      if (← versioned dir old.node "FromParent.lean").toUTF8 != (← IO.FS.readBinFile saved) then return
    writeGeneratedFiles [(dir ++ "/FromParent.lean",
      s!"import {dir}.State\nimport {declPrefix old.node}.State\n\ndef migrate (before : {old.surface}) (after : SurfaceState) : Prop := by\n  exact ?_\n")]

def next (cfg : Config) (parent : Option Node) (chosen : Option String) : IO Unit := do
  let dir ← stateRoot "."
  let draft ← checkedPath "." (dir ++ "/draft.json")
  let prior := parent.map Node.head
  let id ← if ← draft.pathExists then do
    let r ← loadJson draft
    ensure ((← field r "parent") == toJson prior) "open draft belongs to another parent"
    asString (← field r "node")
  else do
    if let some node := parent then checkCurrent dir node
    let short ← match chosen with
      | some name => pure name
      | none => do
        let nonce ← IO.getRandomBytes 16
        pure ("S_" ++ ((digest nonce).take 16).toString)
    identifier short
    let id := nodeId dir short
    ensure (!(← (← checkedPath "." (nodeDir id)).pathExists)) s!"state node already exists: {id}"
    let record := Json.mkObj [("node", toJson id), ("parent", toJson prior), ("aliases", toJson cfg.aliases)]
    writeGeneratedFiles [(dir ++ "/draft.json", String.fromUTF8! (jsonBytes record))]
    pure id
  checkId dir id
  ensure (isArchivedId id) s!"legacy draft {id} cannot be resumed as an archive"
  ensure (chosen.all (fun short => nodeId dir short == id)) s!"resume existing draft {id} first"
  start dir cfg parent
  IO.println s!"editing {id} in {dir}/State.lean"

def prepare (dir id : String) (parent : Option Head) : IO Unit := do
  ensure (isArchivedId id) "new state nodes must be sealed under archive/"
  let files ← render dir id parent.isSome
  let sealedPath ← checkedPath "." (manifestPath id)
  if ← sealedPath.pathExists then
    for (path, expected) in files do
      ensure ((← IO.FS.readBinFile path) == expected.toUTF8) s!"cannot overwrite {id}"
  else
    writeGeneratedFiles (files.map fun (path, text) => (nodeDir id ++ "/" ++ path.fileName.get!, text))

def checkLayout (dir : String) (cfg : Config) (chain : List Node) : IO Unit := do
  let ids := chain.map Node.node
  let archive ← checkedPath "." (dir ++ "/archive")
  if ← archive.pathExists then
    for item in ← readEntries archive do
      ensure ((← item.path.symlinkMetadata).type == .dir && ids.contains (nodeId dir item.fileName))
        s!"orphan state archive entry {item.fileName}"
  for item in ← readEntries dir do
    if (← item.path.symlinkMetadata).type == .dir then
      ensure (item.fileName == "archive" ||
        (dir == "state" && !isArchivedId item.fileName && ids.contains item.fileName))
        s!"unexpected directory in {dir}/: {item.fileName}"
    else if item.fileName.endsWith ".lean" then
      ensure (["State.lean", "FromParent.lean"].contains item.fileName ||
        (cfg.currentModule == dir ++ ".Current" && item.fileName == "Current.lean"))
        s!"unmanaged state source: {item.fileName}"
  checkCurrent dir chain.getLast!

end PddCore.StateHistory.Editable
