import Lean.Elab.ParseImportsFast
import PddCore.Archive.Args
import PddCore.Archive.Commit
import PddCore.Archive.Cleanup
import PddCore.StateHistory.Manifest
import PddCore.StateHistory.Editable

namespace PddCore.StateHistory

open Lean System PddCore.Archive

private def jsonString (j : Json) : String := String.fromUTF8! (jsonBytes j)

private def lake (args : Array String) : IO String := do
  Archive.run ((← IO.getEnv "LAKE").getD "lake") (#["--offline"] ++ args)

private def standard (mod : String) : Bool :=
  ["Init", "Std", "Lean"].contains ((mod.splitOn ".").head!)

/-- Bind a historical type to the Lean sources covered by a particular release pin. -/
private def originFiles (root : FilePath) (first : Node) : IO (List (String × FilePath)) := do
  let rel := nodeDir first.node ++ "/origin.json"
  unless first.files.any (fun f => f.path == rel) do return []
  let origin : Origin ← IO.ofExcept <| fromJson? (← loadJson (← checkedPath root rel))
  let manifest ← checkedPath root (origin.release ++ "/release.json")
  ensure ((← fileDigest manifest) == origin.sha256) "initial state release pin does not match"
  let metadata ← loadJson manifest
  ensure ((← asString (← field metadata "kind")) == "lean-history") "expected a proof history for state origin"
  let saved ← field metadata "files"
  origin.modules.mapM fun m => do
    discard <| leanName m
    ensure (!(standard m || m.startsWith "state.")) s!"invalid origin module {m}"
    let path := leanPath m
    let full ← checkedPath root (origin.release ++ "/" ++ path)
    ensure ((← fileDigest full) == (← asString (← field saved path))) s!"changed archived state source: {path}"
    return (m, full)

private def audit (root : FilePath) (chain : List Node) (checkingBindings : Bool)
    (contractRoots : List String := []) : IO Unit := do
  let cfg ← readConfig root
  let some first := chain.head? | throw <| IO.userError "missing initial state node"
  ensure (chain.getLast!.invariant?.isSome == cfg.bindsInvariant)
    "register an invariant binding exactly when the sealed state has an invariant"
  let historical ← originFiles root first
  let mut sources := historical
  for n in chain do
    for input in n.files do
      if input.path.endsWith ".lean" then
        sources := sources ++ [(leanModule input.path, ← checkedPath root input.path)]
  let all := sources.map Prod.fst
  let targets := all ++ (if checkingBindings then cfg.currentModule :: cfg.bindings.map (·.module) else [])
  withArchiveTempDir fun stage => do
    let request := stage / "request.json"
    let result := stage / "context.json"
    IO.FS.writeBinFile request (jsonBytes (toJson (targets.eraseDups, none (α := String))))
    discard <| lake #["run", "pdd_core/historyContext", request.toString, result.toString]
    let ctx ← loadJson result
    for row in ← asArray (← field ctx "modules") do
      let [name, _, source, _, _, _] := (← asArray row).toList | throw <| IO.userError "invalid Lake context"
      let name ← asString name
      let expected ← if checkingBindings && name == cfg.currentModule then
        some <$> checkedPath root (leanPath name) else pure (sources.lookup name)
      if let some path := expected then
        let actual ← asString source
        ensure ((← archiveRealPath actual).normalize == (← archiveRealPath path).normalize)
          s!"Lake resolved {name} to {actual}, expected {path}"
    let builds := (targets ++ contractRoots).eraseDups
    discard <| lake (#["build", "pdd_core/PddSemanticHistory"] ++ builds.toArray.map ("+" ++ ·))
    unless checkingBindings do
      -- Compile exactly what seal will publish, without replacing the current
      -- alias or asking the user to finish the rest of the application first.
      let preview := stage / leanPath cfg.currentModule
      IO.FS.createDirAll preview.parent.get!
      IO.FS.writeBinFile preview (aliasSource cfg chain.getLast!).toUTF8
      discard <| lake #["env", "lean", "--trust=0", "-R", stage.toString, preview.toString]
    let mut allowed := historical.map Prod.fst
    for n in chain do
      let own := (n.files.filter (·.path.endsWith ".lean")).map (leanModule ·.path)
      allowed := allowed ++ own
      let current := chain.getLast?.any (·.node == n.node)
      let check := Json.mkObj [("node", toJson n), ("modules", toJson allowed),
        ("bindings", toJson (if current && checkingBindings then cfg.bindings else [])),
        ("aliases", toJson (if current then cfg.aliases else []))]
      IO.FS.writeBinFile request (jsonBytes check)
      let exe ← asString (← field ctx "auditor")
      let search ← asString (← field ctx "search")
      let out ← IO.Process.output {
        cmd := exe, args := #["state", request.toString]
        env := #[("LEAN_PATH", some search)] }
      ensure (out.exitCode == 0) (out.stdout ++ out.stderr)
      for m in (if n.node == first.node then historical.map Prod.fst ++ own else own) do
        let path := (sources.lookup m).get!
        let header ← Lean.parseImports' (← IO.FS.readFile path) path.toString
        for dep in header.imports do
          ensure (standard dep.module.toString || allowed.contains dep.module.toString)
            s!"state module {m} imports unmanaged or future module {dep.module}"

private def previous : IO (List Node) := do
  if ← (← checkedPath "." ((← stateRoot ".") ++ "/head.json")).pathExists then readChain "." else return []

private def reportAliases (previous current : List String) : IO Unit := do
  let added := current.filter (!previous.contains ·)
  let removed := previous.filter (!current.contains ·)
  if !added.isEmpty || !removed.isEmpty then
    IO.println s!"public state aliases: added {added}, removed {removed}"

private def next (chosen : Option String) : IO Unit := do
  Editable.next (← readConfig ".") (← previous).getLast? chosen

private def sealNode (chosen : Option String) : IO Unit := do
  let cfg ← readConfig "."
  let chain ← previous
  let parent := chain.getLast?.map Node.head
  let dir ← stateRoot "."
  let draftPath ← checkedPath "." (dir ++ "/draft.json")
  let draft ← if ← draftPath.pathExists then some <$> loadJson draftPath else pure none
  let id ← match chosen, draft with
    | some id, _ => pure (nodeId dir id)
    | none, some d => asString (← field d "node")
    | none, none => match parent with
      | some p => pure p.node
      | none => throw <| IO.userError "use spec next or seal --node NAME"
  checkId dir id
  let headMatches := parent.any (·.node == id)
  if let some d := draft then
    ensure ((← asString (← field d "node")) == id &&
      (← field d "parent") == toJson (if headMatches then chain.getLast!.parent else parent))
      "draft belongs to another parent or node; reconcile the parent migration first"
    if let .ok aliases := d.getObjValAs? (List String) "aliases" then
      reportAliases aliases cfg.aliases
  if headMatches then
    Editable.checkCurrent dir chain.getLast!
  else
    ensure (parent.isNone || draft.isSome) "run pdd.spec next before changing a sealed state"
    Editable.prepare dir id parent
  let node ← if headMatches then pure chain.getLast! else capture "." id parent cfg.bindsInvariant
  let path := manifestPath id
  if ← (FilePath.mk path).pathExists then
    ensure ((← IO.FS.readBinFile path) == jsonBytes (toJson node)) "cannot overwrite a sealed state node"
  audit "." (if headMatches then chain else chain ++ [node]) false
  writeGeneratedFiles [(path, jsonString (toJson node)),
    (leanPath cfg.currentModule, aliasSource cfg node), (dir ++ "/head.json", jsonString (toJson node.head))]
  if draft.isSome then IO.FS.removeFile draftPath

private def projectTool (registration : Json) : IO (Option String) := do
  let obj ← IO.ofExcept registration.getObj?
  let some value := obj.get? "projectTool" | return none
  let some name ← IO.ofExcept (fromJson? (α := Option String) value) | return none
  discard <| leanName name
  return some name

private def compareBase (chain : List Node) (base : String) (tool : Option String) : IO Unit := do
  let root ← IO.FS.realPath "."
  let sha ← Commit.resolve root base
  let oldRegistration ← Commit.git root #["ls-tree", "--name-only", sha, "--", "release.config.json"]
  unless oldRegistration.trimAscii.isEmpty do
    let previous ← projectTool (← readJson (← Commit.blob root (sha ++ ":release.config.json")))
    ensure (previous.isNone || previous == tool)
      "cannot detach the registered specification generator on a specification PR"
  let dir ← stateRoot "."
  let paths := ((← Commit.git root #["ls-tree", "-r", "--name-only", "-z", sha, "--", "state", "State"]).splitOn "\x00").filter (!·.isEmpty)
  if paths.isEmpty then
    ensure (chain.all (fun n => isArchivedId n.node)) "new state histories must use archive/"
    return
  ensure (paths.contains (dir ++ "/head.json")) "base contains an incomplete or different state history"
  let data ← Commit.git root #["show", sha ++ ":" ++ dir ++ "/head.json"]
  let baseHead : Head ← IO.ofExcept <| (Json.parse data).bind fromJson?
  let _ :: added := chain.dropWhile (·.head != baseHead)
    | throw <| IO.userError "sealed history does not descend from the base state head"
  ensure (added.all (fun n => isArchivedId n.node)) "new state nodes must be sealed under archive/"
  let editable := dir ++ "/State.lean"
  if paths.contains editable then
    ensure (← (← checkedPath "." editable).pathExists) s!"cannot remove {editable} from the specification"
  let baseCfg : Config ← IO.ofExcept <| (Json.parse (← Commit.git root #["show", sha ++ ":" ++ dir ++ "/config.json"])).bind fromJson?
  let cfg ← readConfig "."
  reportAliases baseCfg.aliases cfg.aliases
  ensure (cfg.extendsBindings baseCfg) "cannot detach previously registered specification bindings"

/-- Invoke the same generator used for release preparation without writing
    sources. The returned module names cover the generated contracts, including
    statements beyond the bindings used for state ownership. -/
private def specificationRoots (tool : String) : IO (List String) := do
  withArchiveTempDir fun stage => do
    let output := stage / "specification-roots.json"
    discard <| lake #["exe", tool, "spec-inputs", output.toString]
    let roots : List String ← IO.ofExcept <| fromJson? (← loadJson output)
    ensure (!roots.isEmpty) "the project must register at least one specification verification target"
    for name in roots do discard <| leanName name
    return roots

private def check (base : Option String) : IO Unit := do
  let chain ← readChain "."
  let cfg ← readConfig "."
  let current := chain.getLast!
  let dir ← stateRoot "."
  ensure (!(← (← checkedPath "." (dir ++ "/draft.json")).pathExists)) "unsealed state draft"
  Editable.checkLayout dir cfg chain
  ensure ((← IO.FS.readBinFile (← checkedPath "." (leanPath cfg.currentModule))) ==
    (aliasSource cfg current).toUTF8) "generated state alias does not agree with the head"
  let registration ← checkedPath "." "release.config.json"
  let tool ← if ← registration.pathExists then projectTool (← loadJson registration) else pure none
  if let some ref := base then compareBase chain ref tool
  let roots ← match tool with
    | some name => specificationRoots name
    | none => pure []
  audit "." chain true roots
  IO.println s!"verified {chain.length} state nodes at {current.node} ({current.head.sha256})"

def run (args : List String) : IO UInt32 := do
  let some cmd := args.head? | throw <| IO.userError "expected spec next, seal, or check"
  let opts := if cmd == "check" then [("--base", 1)] else [("--node", 1)]
  let a ← Args.parse opts args.tail!
  ensure a.positional.isEmpty "unexpected arguments for state history command"
  IO.FS.createDirAll ".lake"
  let lock ← IO.FS.Handle.mk ".lake/pdd-state-history.lock" .append
  lock.lock
  try
    match cmd with
    | "next" => next (← a.optional "--node")
    | "seal" => sealNode (← a.optional "--node")
    | "check" => check (← a.optional "--base")
    | _ => throw <| IO.userError s!"unknown state history command: {cmd}"
  finally lock.unlock
  return 0

end PddCore.StateHistory
