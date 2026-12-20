import PddCore.Archive.Common

namespace PddCore.StateHistory

open Lean System PddCore.Archive

structure Head where
  node : String
  sha256 : String
deriving ToJson, FromJson, BEq, Repr, Inhabited

structure Input where
  path : String
  sha256 : String
deriving ToJson, FromJson, BEq, Inhabited

structure Node where
  node : String
  parent : Option Head
  files : List Input
  toolchain : String
  surface : String
  durable : String
  projection : String
  migrate : Option String
  /-- Lean omits optional JSON fields ending in ? when absent. Pre-invariant
      nodes therefore retain their exact canonical bytes and parent pins. -/
  invariant? : Option String := none
deriving ToJson, FromJson, BEq, Inhabited

structure Origin where
  release : String
  sha256 : String
  modules : List String
deriving ToJson, FromJson

inductive BindingSite where
  | argument (index : Nat) (parameters : List Nat) (target : String)
  | projection (field : String)
  | invariant (field : String)
deriving BEq

structure Binding where
  module : String
  name : String
  site : BindingSite
deriving BEq

instance : ToJson Binding where
  toJson b := Json.mkObj <| [("module", toJson b.module), ("name", toJson b.name)] ++
    match b.site with
    | .argument index parameters target =>
      [("argument", toJson index), ("parameters", toJson parameters), ("target", toJson target)]
    | .projection field => [("projection", toJson field)]
    | .invariant field => [("invariant", toJson field)]

private def defaultField [FromJson α] (j : Json) (key : String) (value : α) : Except String α := do
  match (← j.getObj?).get? key with
  | none => return value
  | some found => fromJson? found

instance : FromJson Binding where
  fromJson? j := do
    let obj ← j.getObj?
    let site ← if obj.contains "projection" || obj.contains "invariant" then do
        if obj.contains "projection" && obj.contains "invariant" then
          throw "A binding cannot specify both projection and invariant"
        if ["argument", "parameters", "target"].any obj.contains then
          throw "A state projection cannot specify argument, parameters or target"
        if obj.contains "invariant" then
          pure (BindingSite.invariant (← j.getObjValAs? String "invariant"))
        else
          pure (BindingSite.projection (← j.getObjValAs? String "projection"))
      else do
        pure (BindingSite.argument (← j.getObjValAs? Nat "argument")
          (← defaultField j "parameters" []) (← defaultField j "target" "surface"))
    return { module := ← j.getObjValAs? String "module", name := ← j.getObjValAs? String "name", site }

structure Config where
  currentModule : String
  currentNamespace : String
  bindings : List Binding
  aliases : List String := []
deriving ToJson

def Config.bindsInvariant (cfg : Config) : Bool :=
  cfg.bindings.any (fun b => b.site matches .invariant _)

def Config.extendsBindings (current previous : Config) : Bool :=
  previous.bindings.all current.bindings.contains && current.currentModule == previous.currentModule &&
    current.currentNamespace == previous.currentNamespace

instance : FromJson Config where
  fromJson? j := return {
    currentModule := ← j.getObjValAs? String "currentModule"
    currentNamespace := ← j.getObjValAs? String "currentNamespace"
    bindings := ← j.getObjValAs? (List Binding) "bindings"
    aliases := ← defaultField j "aliases" [] }

def identifier (s : String) : IO Unit := do
  discard <| leanName s
  ensure (!s.contains '.' && s != "_") s!"expected a single module identifier: {s}"

/-- New projects use a stable editable State/ directory. Inspect actual
    directory entries: on a case-insensitive volume pathExists cannot
    distinguish this from the existing state/<node>/ layout. -/
def stateRoot (root : FilePath) : IO String := do
  let names := (← readEntries root).map (·.fileName)
  ensure (!(names.contains "State" && names.contains "state"))
    "ambiguous state history: use either State/ or state/"
  return if names.contains "State" then "State" else "state"

/-- Qualified ids distinguish the two layouts without changing any
    previously sealed node's identity or compiled namespace. -/
def archivePrefix := "State.archive."

def nodeId (dir id : String) :=
  if dir == "State" then archivePrefix ++ id else id

def checkId (dir id : String) : IO Unit := do
  let short := (id.dropPrefix archivePrefix).toString
  identifier short
  ensure (nodeId dir short == id) s!"state node {id} does not belong to {dir}/"

def nodeDir (id : String) :=
  if id.startsWith archivePrefix then id.replace "." "/" else "state/" ++ id
def declPrefix (id : String) :=
  if id.startsWith archivePrefix then id else "state." ++ id
def leanPath (mod : String) := mod.replace "." "/" ++ ".lean"
def leanModule (path : String) := (path.dropEnd 5).toString.replace "/" "."
def manifestPath (id : String) := nodeDir id ++ "/node.json"

def checkedPath (root : FilePath) (rel : String) : IO FilePath := do
  discard <| portablePath rel
  let mut expected ← archiveRealPath root
  for part in rel.splitOn "/" do
    expected := expected / part
    if ← expected.pathExists then
      ensure ((← archiveRealPath expected).normalize == expected.normalize &&
        (← expected.symlinkMetadata).type != .symlink) s!"redirected state history input: {rel}"
  return expected

def readConfig (root : FilePath) : IO Config := do
  let dir ← stateRoot root
  let cfg : Config ← IO.ofExcept <| fromJson? (← loadJson (← checkedPath root (dir ++ "/config.json")))
  for n in [cfg.currentModule, cfg.currentNamespace] do discard <| leanName n
  ensure (!cfg.currentModule.startsWith "state." && !cfg.bindings.isEmpty)
    "state config requires a generated module outside state/ and a public specification binding"
  if dir == "State" then
    ensure (!cfg.currentModule.toLower.startsWith "state." || cfg.currentModule == "State.Current")
      "use State.Current or a generated module outside State/ for state aliases"
  let all := ["SurfaceState", "DurableSurfaceState", "durableSurfaceState"] ++ cfg.aliases
  for n in all do discard <| leanName n
  ensure (all.eraseDups == all) "duplicate current state alias"
  if cfg.bindsInvariant then
    ensure (cfg.aliases.contains "invariant") "include invariant in the current state aliases"
  for b in cfg.bindings do
    for n in [b.module, b.name] do discard <| leanName n
    match b.site with
    | .argument _ _ target =>
      ensure (["surface", "durable"].contains target) s!"unknown binding target {target}"
    | .projection field | .invariant field => discard <| leanName field
  return cfg

private partial def inputs (root : FilePath) (rel : String) (top : Bool) : IO (List Input) := do
  let mut files := []
  for entry in ← readEntries (← checkedPath root rel) do
    if top && entry.fileName == "node.json" then continue
    let name := rel ++ "/" ++ entry.fileName
    let path ← checkedPath root name
    match (← path.symlinkMetadata).type with
    | .dir =>
      identifier entry.fileName
      files := (← inputs root name false) ++ files
    | .file =>
      ensure (name.endsWith ".lean" || (top && entry.fileName == "origin.json"))
        s!"unexpected state node input {name}"
      if name.endsWith ".lean" then identifier (entry.fileName.dropEnd 5).toString
      files := ⟨name, ← fileDigest path⟩ :: files
    | _ => throw <| IO.userError s!"unsupported node input {path}"
  return files.mergeSort (fun a b => a.path <= b.path)

def capture (root : FilePath) (id : String) (parent : Option Head)
    (bindInvariant := false) : IO Node := do
  checkId (← stateRoot root) id
  let files ← inputs root (nodeDir id) true
  let has := fun (s : String) => files.any (fun f => f.path == nodeDir id ++ "/" ++ s)
  ensure (has "State.lean" && has "FromParent.lean" == parent.isSome)
    s!"{id} needs State.lean and exactly one FromParent.lean for a non-initial node"
  ensure (parent.isNone || !has "origin.json") "an archived state origin is only valid on the initial node"
  let ns := declPrefix id
  let toolchain := (← IO.FS.readFile (← checkedPath root "lean-toolchain")).trimAscii.toString
  return {
    node := id, parent, files, toolchain
    surface := ns ++ ".SurfaceState"
    durable := ns ++ ".DurableSurfaceState"
    projection := ns ++ ".durableSurfaceState"
    migrate := parent.map fun _ => ns ++ ".migrate"
    invariant? := if bindInvariant then some (ns ++ ".invariant") else none }

/-- Seal the same UTF-8 text bytes that Git stores under state/** eol=lf,
    including drafts edited with a Windows editor. Never rewrite a sealed node. -/
def normalizeDraft (root : FilePath) (id : String) : IO Unit := do
  checkId (← stateRoot root) id
  if ← (← checkedPath root (manifestPath id)).pathExists then return
  for input in ← inputs root (nodeDir id) true do
    let file ← checkedPath root input.path
    let original ← IO.FS.readBinFile file
    let some text := String.fromUTF8? original | throw <| IO.userError s!"Expected UTF-8 text in {input.path}"
    if text.contains "\r\n" then IO.FS.writeBinFile file (text.replace "\r\n" "\n").toUTF8

def Node.head (node : Node) : Head :=
  ⟨node.node, digest (jsonBytes (toJson node))⟩

def readHead (root : FilePath) : IO Head := do
  let dir ← stateRoot root
  let bytes ← IO.FS.readBinFile (← checkedPath root (dir ++ "/head.json"))
  let head : Head ← IO.ofExcept <| fromJson? (← readJson bytes)
  ensure (bytes == jsonBytes (toJson head)) "state head is not its generated canonical form"
  checkId dir head.node
  checkSha head.sha256
  return head

/-- Validate every node and its input bytes before returning oldest first. -/
def readChain (root : FilePath) : IO (List Node) := do
  let dir ← stateRoot root
  let mut current := some (← readHead root)
  let mut chain : List Node := []
  while let some head := current do
    checkId dir head.node
    ensure (!chain.any (fun n => n.node == head.node)) s!"state history cycle at {head.node}"
    let data ← IO.FS.readBinFile (← checkedPath root (manifestPath head.node))
    let node : Node ← IO.ofExcept <| fromJson? (← readJson data)
    ensure (node.head == head && data == jsonBytes (toJson node)) s!"invalid node manifest or pin for {head.node}"
    -- The historical compiler is provenance, covered by the immutable head.
    -- The audit compiles the very same source again with the selected compiler.
    let observed ← capture root head.node node.parent node.invariant?.isSome
    ensure ({ observed with toolchain := node.toolchain } == node)
      s!"state inputs differ from sealed node {head.node}"
    chain := node :: chain
    current := node.parent
  return chain

def aliasSource (cfg : Config) (node : Node) : String := Id.run do
  let ns := declPrefix node.node
  let names := ["SurfaceState", "DurableSurfaceState", "durableSurfaceState"]
  let aliases := names.map fun n => s!"abbrev {n} := {ns}.{n}"
  let extra := if cfg.aliases.isEmpty then "" else
    "\n\nexport " ++ ns ++ " (" ++ String.intercalate " " cfg.aliases ++ ")"
  return s!"import {ns}.State\n\nnamespace {cfg.currentNamespace}\n\n" ++
    String.intercalate "\n" aliases ++ extra ++ s!"\n\nend {cfg.currentNamespace}\n"

end PddCore.StateHistory
