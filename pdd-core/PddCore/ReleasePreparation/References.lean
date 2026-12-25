import PddCore.ReleasePreparation.HistoryPins
import PddCore.ReleasePreparation.Plan

namespace PddCore.ReleasePreparation
open Lean System Archive StateHistory

/-- The generated namespace is specific to the manifest pin, including
    releases which share a timestamp or a surface state. -/
structure ArchiveRef where
  release : String
  sha256 : String
  «module» : String
  namespaceName : String
  parameters : Nat
  hasService : Bool
deriving BEq, Inhabited

/-- The current driver and observations are imported by the application
    after its predecessor facade, so they cannot be aliases in the facade. -/
structure CurrentRef where
  driver : Entry
  observe : Entry
  service : Option Entry := none
deriving BEq, FromJson, ToJson

def Config.currentRefs? (cfg : Config) : Option CurrentRef := do
  let r ← cfg.rollover
  guard (r.continuity.isSome && r.storage.isSome)
  return { driver := r.outgoing, observe := cfg.binding.target, service := r.service }

def Config.archiveRefs? (cfg : Config) : Option String := do
  guard cfg.currentRefs?.isSome
  return (← cfg.rollover).module ++ ".Archives"

private def editionOf (name : String) : IO String := do
  discard <| leanName name
  let "ReleaseHistory" :: edition :: _ :: _ := name.splitOn "."
    | throw <| IO.userError s!"Expected an edition-owned declaration or module: {name}"
  ensure (edition.startsWith "E_" || edition.startsWith "Origin_") s!"Invalid edition name: {edition}"
  return "ReleaseHistory." ++ edition

private def checkEntry (edition : String) (entry : Entry) : IO Unit := do
  ensure ((← editionOf entry.module) == edition && (← editionOf entry.name) == edition)
    s!"Declaration {entry.name} in {entry.module} does not belong to {edition}"

def verifiedCurrentRefs (root : FilePath) : IO CurrentRef := do
  let lock ← loadJson (root / "release.lock")
  let edition ← IO.ofExcept <| lock.getObjValAs? String "edition"
  let refs ← IO.ofExcept <| lock.getObjValAs? CurrentRef "currentRefs"
  for entry in [refs.driver, refs.observe] ++ refs.service.toList do checkEntry edition entry
  return refs

/-- A facade imports the archived edition's original modules. Recheck the
    actual bytes at those import paths, including transitive local modules
    which may belong to a release older than the immediate predecessor. -/
private def checkSources (checkoutPath : String → IO FilePath) (dir : FilePath)
    (manifest : Json) (entries : List Entry) : IO Unit := do
  let policy ← field manifest "policy"
  let modules ← IO.ofExcept <| policy.getObjValAs? (List String) "modules"
  let roots ← IO.ofExcept <| policy.getObjValAs? (List Entry) "roots"
  for entry in entries do
    ensure (roots.contains entry && modules.contains entry.module)
      s!"Archived declaration is not a root of the pinned application: {entry.name}"
  let files ← field manifest "files"
  for name in modules do
    let path := leanPath (← leanName name)
    let bytes ← Release.readSource dir path files
    ensure ((← IO.FS.readBinFile (← ioPath (← checkoutPath path))) == bytes)
      s!"Shipping source {name} differs from its archived release in {dir}"

private def renderReferences (root : FilePath) (moduleName : String) (nodes : List Node)
    (pins : Json) (checkoutPath : String → IO FilePath) : IO (List ArchiveRef × String) := do
  let currentEdition ← editionOf moduleName
  let history ← IO.ofExcept <| pins.getObjValAs? (List Update.Revision) "history"
  let mut refs : List ArchiveRef := []
  let mut imports := []
  let mut sections := []
  for rev in history do
    let dir := root / "releases" / rev.release
    let bytes ← IO.FS.readBinFile (← ioPath (dir / "release.json"))
    ensure (digest bytes == rev.sha256) s!"Invalid release manifest pin: {rev.release}"
    let manifest ← readJson bytes
    -- Adopted or legacy releases do not attest all the required names.
    -- They remain in historyPins, but can never provide a selected witness.
    let .ok info := manifest.getObjVal? "provenance" | continue
    let .ok arity := info.getObjVal? "shippedEpochParameters" | continue
    let parameters : Nat ← IO.ofExcept <| fromJson? arity
    let driver ← IO.ofExcept <| info.getObjValAs? Entry "shippedDriver"
    let epoch ← IO.ofExcept <| info.getObjValAs? Entry "shippedEpoch"
    let storage ← IO.ofExcept <| info.getObjValAs? Entry "shippedStorage"
    let observe ← IO.ofExcept <| (← field info "binding").getObjValAs? Entry "target"
    let service ← match info.getObjVal? "shippedService" with
      | .ok value => some <$> IO.ofExcept (fromJson? (α := Entry) value)
      | .error _ => pure none
    let aliases := [("release", driver), ("epoch", epoch), ("storage", storage), ("observe", observe)] ++
      service.toList.map (fun e => ("service", e))
    let entries := aliases.map Prod.snd
    let edition ← editionOf driver.module
    ensure (edition != currentEdition) "Historical facade cannot refer to the candidate edition"
    for entry in entries do checkEntry edition entry
    checkSources checkoutPath dir manifest entries
    let state ← IO.ofExcept <| info.getObjValAs? Head "state"
    let source :: edges ← migrationPath nodes state | throw <| IO.userError "Missing archived surface state"
    let ns := moduleName ++ ".A_" ++ rev.sha256
    let definitions := String.join <| aliases.map fun (name, e) =>
      s!"abbrev {name} := _root_.{e.name}\n"
    sections := s!"namespace {ns}\n\n{definitions}abbrev surface := _root_.{source.surface}\n\n{relationDefinition source edges "_root_."}\n\nend {ns}\n" :: sections
    imports := entries.map (·.module) ++ relationImports source edges ++ imports
    refs := {
      release := rev.release, sha256 := rev.sha256, module := moduleName, namespaceName := ns
      parameters, hasService := service.isSome } :: refs
  let header := String.join <| imports.eraseDups.mergeSort.map fun name => "import " ++ name ++ "\n"
  return (refs.reverse, header ++ "\n" ++ String.intercalate "\n" sections.reverse)

def archiveReferences (root : FilePath) (moduleName : String) (nodes : List Node)
    (latest : Update.Revision) : IO (List ArchiveRef × String) := do
  renderReferences root moduleName nodes (← historyPins root latest) (checkedPath root)

/-- The elaborator can read pinned files, but cannot invoke the native
    Windows directory traversal used by the CLI. Follow only canonical
    manifests and their digest-pinned inputs. The CLI separately re-captures
    every node, including directory membership and redirection checks. -/
private def pinnedChain (root : FilePath) (head : Head) : IO (List Node) := do
  let dir := if head.node.startsWith archivePrefix then "State" else "state"
  let read := fun path => do IO.FS.readBinFile (← ioPath (root / (← portablePath path)))
  ensure ((← read (dir ++ "/head.json")) == jsonBytes (toJson head))
    "Archive facade has a different state head"
  let mut cursor := some head
  let mut nodes : List Node := []
  while let some pin := cursor do
    checkId dir pin.node
    ensure (!nodes.any (·.node == pin.node)) "Cyclic pinned state history"
    let bytes ← read (manifestPath pin.node)
    let node : Node ← IO.ofExcept <| fromJson? (← readJson bytes)
    let ns := declPrefix pin.node
    -- Plain IDs are a sealed prefix of an adopted lowercase history.
    ensure (isArchivedId pin.node || !node.parent.any (fun p => isArchivedId p.node))
      s!"A legacy state node cannot follow an archived state node: {pin.node}"
    ensure (node.head == pin && bytes == jsonBytes (toJson node) &&
        node.surface == ns ++ ".SurfaceState" && node.migrate == node.parent.map (fun _ => ns ++ ".migrate") &&
        node.invariant?.all (· == ns ++ ".invariant"))
      s!"Invalid sealed state node {pin.node}"
    for file in node.files do
      ensure (file.path.startsWith (nodeDir pin.node ++ "/") && digest (← read file.path) == file.sha256)
        s!"Invalid sealed state input {file.path}"
    nodes := node :: nodes
    cursor := node.parent
  return nodes

/-- Reconstruct the checked facade from the same complete pin set used by
    compatibility selection. No editable application-supplied list of names. -/
def verifiedArchiveRefs (root : FilePath) : IO (List ArchiveRef) := do
  let lock ← loadJson (root / "release.lock")
  let edition ← IO.ofExcept <| lock.getObjValAs? String "edition"
  let mod ← IO.ofExcept <| lock.getObjValAs? String "archiveRefs"
  ensure ((← editionOf mod) == edition) "Archive facade module is outside the candidate edition"
  let nodes ← pinnedChain root (← IO.ofExcept <| lock.getObjValAs? Head "state")
  let (refs, source) ← renderReferences root mod nodes (← verifiedHistory root) (fun path => pure (root / path))
  ensure ((← IO.FS.readBinFile (← ioPath (root / leanPath mod))) == source.toUTF8)
    "Generated archive facade does not match pinned releases and approved states"
  return refs

end PddCore.ReleasePreparation
