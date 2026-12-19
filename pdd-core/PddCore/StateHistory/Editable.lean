import Lean.Parser.Module
import PddCore.StateHistory.Manifest

namespace PddCore.StateHistory.Editable
open Lean System PddCore.Archive

/- The files under State/ are the user's ordinary Lean sources. Each seal
   materializes them under a permanent module name in State/archive/. Even
   the current node has an immutable copy, so rolling to a new revision
   cannot change the meaning of an import by a previous release. -/

private def sourceText (name : String) : IO String := do
  let path ← checkedPath "." ("State/" ++ name)
  let some source := String.fromUTF8? (← IO.FS.readBinFile path)
    | throw <| IO.userError s!"expected UTF-8 text in {path}"
  return source.replace "\r\n" "\n"

/-- Insert the version namespace after Lean's header. Only the import of the
    current editable type in FromParent is redirected. Keep comments and
    string literals intact, and never rewrite a declaration name by regex. -/
private def versioned (id file : String) : IO String := do
  let input := Parser.mkInputContext (← sourceText file) file
  let (header, _, messages) ← Parser.parseHeader input
  ensure (!messages.hasErrors) s!"invalid import header in State/{file}"
  let `(Parser.Module.header| $[module]? $[prelude]? $imports*) := header
    | throw <| IO.userError s!"unsupported module header in State/{file}"
  let bytes := input.inputString.toUTF8
  let stop := (header.raw.getTailPos?.getD 0).byteIdx
  let mut pre := String.fromUTF8! (bytes.extract 0 stop)
  if file == "FromParent.lean" then
    let mut found := false
    for imp in imports do
      let `(Parser.Module.import| $[public]? $[meta]? import $[all]? $mod) := imp
        | throw <| IO.userError "unsupported import in State/FromParent.lean"
      if mod.getId == `State.State then
        ensure (!found) "duplicate State.State import"
        pre := String.fromUTF8! (bytes.extract 0 mod.raw.getPos?.get!.byteIdx) ++
          id ++ ".State" ++ String.fromUTF8! (bytes.extract mod.raw.getTailPos?.get!.byteIdx stop)
        found := true
    ensure found "State/FromParent.lean must import State.State"
  let body := String.fromUTF8! (bytes.extract stop bytes.size)
  return pre ++ s!"\n\nnamespace {id}\n" ++ body ++ s!"\nend {id}\n"

private def render (id : String) (hasParent : Bool) : IO (List GeneratedFile) := do
  checkId "State" id
  let migration ← checkedPath "." "State/FromParent.lean"
  ensure ((← migration.pathExists) == hasParent)
    "State/FromParent.lean is required exactly when a parent exists"
  let names := ["State.lean"] ++ (if hasParent then ["FromParent.lean"] else [])
  names.mapM fun name => do
    return (← checkedPath "." (nodeDir id ++ "/" ++ name), ← versioned id name)

def checkCurrent (current : Node) : IO Unit := do
  for (path, expected) in ← render current.node current.parent.isSome do
    ensure ((← IO.FS.readBinFile path) == expected.toUTF8)
      s!"State/ differs from {current.node}. Run pdd.spec next before editing a sealed state."

private def start (parent : Option Node) : IO Unit := do
  let file ← checkedPath "." "State/State.lean"
  if !(← file.pathExists) then
    ensure parent.isNone "missing State/State.lean"
    writeGeneratedFiles [("State/State.lean",
      "structure SurfaceState where\n  deriving DecidableEq\n\nabbrev DurableSurfaceState := SurfaceState\ndef durableSurfaceState (s : SurfaceState) := s\n")]
  if let some old := parent then
    let path ← checkedPath "." "State/FromParent.lean"
    -- On retry replace the last migration only while it is still byte-for-byte
    -- the sealed one. Never discard work on the new draft.
    if ← path.pathExists then
      if old.parent.isNone then return
      let saved ← checkedPath "." (nodeDir old.node ++ "/FromParent.lean")
      if (← versioned old.node "FromParent.lean").toUTF8 != (← IO.FS.readBinFile saved) then return
    writeGeneratedFiles [("State/FromParent.lean",
      s!"import State.State\nimport {old.node}.State\n\ndef migrate (before : {old.surface}) (after : SurfaceState) : Prop := by\n  exact ?_\n")]

def next (cfg : Config) (parent : Option Node) (chosen : Option String) : IO Unit := do
  let draft ← checkedPath "." "State/draft.json"
  let prior := parent.map Node.head
  let id ← if ← draft.pathExists then do
    let r ← loadJson draft
    ensure ((← field r "parent") == toJson prior) "open draft belongs to another parent"
    asString (← field r "node")
  else do
    if let some node := parent then checkCurrent node
    let short ← match chosen with
      | some name => pure name
      | none => do
        let nonce ← IO.getRandomBytes 16
        pure ("S_" ++ ((digest nonce).take 16).toString)
    identifier short
    let id := nodeId "State" short
    ensure (!(← (← checkedPath "." (nodeDir id)).pathExists)) s!"state node already exists: {id}"
    let record := Json.mkObj [("node", toJson id), ("parent", toJson prior), ("aliases", toJson cfg.aliases)]
    writeGeneratedFiles [("State/draft.json", String.fromUTF8! (jsonBytes record))]
    pure id
  checkId "State" id
  ensure (chosen.all (fun short => nodeId "State" short == id)) s!"resume existing draft {id} first"
  start parent
  IO.println s!"editing {id} in State/State.lean"

def prepare (id : String) (parent : Option Head) : IO Unit := do
  let files ← render id parent.isSome
  let sealedPath ← checkedPath "." (manifestPath id)
  if ← sealedPath.pathExists then
    for (path, expected) in files do
      ensure ((← IO.FS.readBinFile path) == expected.toUTF8) s!"cannot overwrite {id}"
  else
    writeGeneratedFiles (files.map fun (path, text) => (nodeDir id ++ "/" ++ path.fileName.get!, text))

def checkLayout (chain : List Node) : IO Unit := do
  let ids := chain.map Node.node
  for item in ← readEntries (← checkedPath "." "State/archive") do
    ensure ((← item.path.symlinkMetadata).type == .dir && ids.contains (nodeId "State" item.fileName))
      s!"orphan state archive entry {item.fileName}"
  for item in ← readEntries "State" do
    if (← item.path.symlinkMetadata).type == .dir then
      ensure (item.fileName == "archive") s!"unexpected directory in State/: {item.fileName}"
    else if item.fileName.endsWith ".lean" then
      ensure (["Current.lean", "State.lean", "FromParent.lean"].contains item.fileName)
        s!"unmanaged state source: {item.fileName}"
  checkCurrent chain.getLast!

end PddCore.StateHistory.Editable
