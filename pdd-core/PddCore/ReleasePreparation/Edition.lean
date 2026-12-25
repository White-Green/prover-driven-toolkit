import Lean.Parser.Module
import PddCore.ReleasePreparation.Workspace
import PddCore.ReleasePreparation.Expansion
import PddCore.ProjectSourcePolicy

namespace PddCore.ReleasePreparation.Edition
open Lean System Archive StateHistory

def id (base spec : String) : String :=
  "ReleaseHistory.E_" ++ ((digest (jsonBytes (toJson [base, spec]))).take 24).toString

/-- The first release predates edition namespaces. Give it an identity derived
    only from its own commit, independent of the next approved specification. -/
def originId (base : String) : String :=
  "ReleaseHistory.Origin_" ++ base

private def within (roots : List String) (name : String) :=
  roots.any fun r => name == r || name.startsWith (r ++ ".")

private def validate (ec : EditionConfig) : IO Unit := do
  ensure (!ec.localRoots.isEmpty && !ec.executables.isEmpty) "register edition module roots and shipped executables"
  for n in ec.localRoots ++ ec.generatedRoots do
    discard <| leanName n
    ensure (n != "State" && !(within ["Init", "Std", "Lean", "Lake", "ReleaseHistory", "state",
      "State.archive", "State.State", "State.FromParent"] n))
      s!"reserved edition module: {n}"
  for e in ec.executables do
    identifier e.target
    discard <| leanName e.module
    ensure (within ec.localRoots e.module) s!"executable {e.module} outside edition"
  ensure ((ec.executables.map (·.target)).eraseDups.length == ec.executables.length)
    "duplicate executable target in edition"
  ensure (!ec.verificationModules.isEmpty) "register the full application verification module"
  for m in ec.verificationModules do
    discard <| leanName m
    ensure (within ec.localRoots m) s!"verification module {m} outside edition"
  let tests := ec.testModules.getD []
  ensure (tests.eraseDups.length == tests.length) "duplicate edition test module"
  for m in tests do
    discard <| leanName m
    ensure (!(within ("ReleaseHistory" :: ec.localRoots) m) && !ec.executables.any (·.target == m))
      s!"edition test {m} collides with application or generated modules"

private def versioned (edition name : String) := edition ++ "." ++ name

def resolve (cfg : Config) (edition : Option String) : IO Config := do
  let some editionName := edition | return cfg
  let some ec := cfg.edition | return cfg
  validate ec
  discard <| leanName editionName
  let entry := fun (e : Entry) => if within ec.localRoots e.module then
    { module := versioned editionName e.module, name := versioned editionName e.name : Entry } else e
  let b := cfg.binding
  let qualify := fun (n : String) => if within ec.localRoots n then versioned editionName n else n
  let binding : Binding := {
    world := entry b.world, source := entry b.source, target := entry b.target
    semantics := entry b.semantics, program := entry b.program, proof := entry b.proof
    drivers := b.drivers.map entry
    route := b.route.map fun r => {
      argument := qualify r.argument, input := r.input.map qualify, submit := r.submit.map qualify } }
  let mut history := cfg.history
  for k in ["roots", "statements"] do
    if let .ok val := history.getObjVal? k then
      let entries : List Entry ← IO.ofExcept (fromJson? val)
      history := history.setObjVal! k (toJson (entries.map entry))
  if let .ok val := history.getObjVal? "statementSources" then
    let sources : List SemanticHistory.ClaimSource ← IO.ofExcept (fromJson? val)
    history := history.setObjVal! "statementSources" (toJson (sources.map fun s =>
      { s with toEntry := entry s.toEntry }))
  let rollover := cfg.rollover.map fun r => { r with
    module := versioned editionName r.module
    driver := entry r.driver
    storage := r.storage.map entry
    service := r.service.map entry
    continuity := r.continuity.map fun h => { h with
      epoch := entry h.epoch, handoff := entry h.handoff, admission := entry h.admission, coverage := entry h.coverage }
    incomingKey := qualify r.incomingKey
    outgoingKey := qualify r.outgoingKey
    incoming := entry r.incoming
    outgoing := entry r.outgoing }
  return { cfg with binding, history, rollover, relationModule := versioned editionName cfg.relationModule }

private def runtimeModule (e : EditionExecutable) := "ReleaseHistory.Current." ++ e.target

private def testModule (name : String) := "ReleaseHistory.Current." ++ name

private def planFor (root : FilePath) (planPath edition : String) (archive : Option Update.Revision) : IO Json := do
  let raw ← loadJson (← checkedPath root planPath)
  let some archive := archive | return raw
  return (raw.setObjVal! "before" (toJson archive)).setObjVal! "after" (toJson edition)

private def runtimeFiles (root : FilePath) (ec : EditionConfig) (edition : String)
    (e : EditionExecutable) (archive : Option Update.Revision) : IO (List (String × String)) := do
  let mainPath := leanPath (runtimeModule e)
  if let some planPath := e.updatePlan then
    let raw ← planFor root planPath edition archive
    let plan ← Update.readPlan raw
    let b := plan.binding
    ensure (b.target == e.target && b.mainModule == runtimeModule e && within ec.localRoots b.module)
      s!"update plan {planPath} does not bind {e.target}"
    let mut binding ← field raw "binding"
    for key in ["module", "interface", "program", "proof", "checked"] do
      let n ← asString (← field binding key)
      if within ec.localRoots n then binding := binding.setObjVal! key (toJson (versioned edition n))
    let published := raw.setObjVal! "binding" binding
    let exactPlan ← Update.readPlan published
    return [(mainPath, Update.mainSource exactPlan.binding),
      ("ReleaseHistory/Current/" ++ e.target ++ ".plan.json", String.fromUTF8! (jsonBytes published))]
  let mod := versioned edition e.module
  return [(mainPath, s!"import {mod}\n\ndef main := {mod}.main\n")]

private structure Source where
  imports : List String
  header : String
  body : String

private def slice (source : ByteArray) (start stop : String.Pos.Raw) :=
  String.fromUTF8! (source.extract start.byteIdx stop.byteIdx)

/-- Only identifiers identified by Lean's import grammar are rewritten. The
    candidate body is placed in its edition's namespace; saved inputs are never edited. -/
private def parseSource (text path : String) (rename : String → String)
    (root : FilePath) : IO Source := do
  let input := Parser.mkInputContext text path
  let (stx, _, messages) ← Parser.parseHeader input
  ensure (!messages.hasErrors) s!"invalid Lean import header in {path}"
  let `(Parser.Module.header| $[module]? $[prelude]? $imports*) := stx
    | throw <| IO.userError s!"unsupported module header in {path}"
  -- Positions refer to Lean's input buffer, with CRLF normalized by the frontend.
  let bytes := input.inputString.toUTF8
  let mut declarations := #[]
  for imp in imports do
    let `(Parser.Module.import| $[public]? $[meta]? import $[all]? $mod) := imp
      | throw <| IO.userError s!"unsupported import in {path}"
    declarations := declarations.push ((imp : Syntax), mod)
  let names := declarations.toList.map (fun item => item.2.getId.toString)
  let stop := stx.raw.getTailPos?.getD 0
  let (body, generatorImports) ← if names.contains Expansion.generator then
      Expansion.capture root path bytes stop.byteIdx
    else pure (String.fromUTF8! (bytes.extract stop.byteIdx bytes.size), [])
  for name in generatorImports do
    ensure (names.contains name) s!"missing direct OpenAPI generator import {name} in {path}"
  let omitImports := if generatorImports.isEmpty then [] else Expansion.generator :: generatorImports
  let mut header := ""
  let mut pos := 0
  for (imp, mod) in declarations do
    let name := mod.getId.toString
    if omitImports.contains name then
      -- Remove the whole import, including modifiers, and exclude it from
      -- the edition traversal. Preserve adjacent comments and whitespace.
      header := header ++ slice bytes pos imp.getPos?.get!
      pos := imp.getTailPos?.get!
      continue
    let start := mod.raw.getPos?.get!
    let tail := mod.raw.getTailPos?.get!
    let replacement := if name == Expansion.generator then Expansion.runtime else rename name
    header := header ++ slice bytes pos start ++
      (if replacement == name then slice bytes start tail else replacement)
    pos := tail
  return ⟨names.filter (!omitImports.contains ·), header ++ slice bytes pos stop, body⟩

private def editionNamespace (ec : EditionConfig) (edition moduleName : String) :=
  if ec.executables.any (·.module == moduleName) then versioned edition moduleName else edition

private def unwrap (ns body : String) : IO String := do
  let body := body.trimAscii.toString
  let start := "namespace " ++ ns
  let first := if body.startsWith (start ++ "\r\n") then start ++ "\r\n" else start ++ "\n"
  let last := "\nend " ++ ns
  ensure (body.startsWith first && body.endsWith last) s!"changed edition namespace boundary for {ns}"
  return (body.drop first.length |>.dropEnd last.length).toString

private def writeEdition (root : FilePath) (path content : String) (replace := false) : IO Unit := do
  let dest ← checkedPath root path
  if ← dest.pathExists then
    let same := (← IO.FS.readBinFile dest) == content.toUTF8
    if same then return
    ensure replace s!"would overwrite existing implementation edition: {path}"
  Commit.put root path content.toUTF8

/-- Stage the candidate's editable sources and the real native executable
    roots. On subsequent releases carry forward the last edition's edited
    implementation; refresh reviewed and generated inputs from the approved tree. -/
def materialize (root : FilePath) (cfg : Config) (edition : String) (head : StateHistory.Node)
    (previous : Option String := none) (archive : Option Update.Revision := none)
    (shipped : Option Entry := none) (origin := false) (shippedEpoch : Option Entry := none)
    (shippedStorage : Option Entry := none) (archiveSource : Option String := none) : IO (List String) := do
  let some ec := cfg.edition | return []
  validate ec
  discard <| leanName edition
  let directory ← checkedPath root (edition.replace "." "/")
  ensure (!(← directory.pathExists)) s!"release base already contains edition module directory {edition}"
  let registration ← historyRegistration cfg
  let roots ← IO.ofExcept <| registration.getObjValAs? (List Entry) "roots"
  let statements := (registration.getObjValAs? (List Entry) "statements").toOption.getD []
  let stateCfg ← StateHistory.readConfig root
  if let some r := cfg.rollover then
    ensure (within ec.generatedRoots r.module && within ec.localRoots r.module)
      s!"Rolling predecessor facade must be a generated application module: {r.module}"
  let mut identities := []
  for e in ec.executables do
    if origin then continue
    if let some path := e.updatePlan then
      let mod := e.module ++ "Identity"
      let plan ← Update.readPlan (← planFor root path edition archive)
      identities := (mod, Update.identitySource mod plan) :: identities
  let facade := cfg.rollover.toList.filterMap fun r => r.storage.map fun _ => r.module
  let extras := if origin then [] else ec.executables.map (·.module) ++ ec.verificationModules ++ facade
  let mut todo := ((roots ++ statements).map (·.module) ++ extras).filter (within ec.localRoots)
  let mut seen := []
  let mut outputs := []
  let mut archiveImports := []
  if let some source := archiveSource then
    let some r := cfg.rollover | throw <| IO.userError "Archive references require a rolling predecessor"
    let mod := r.module ++ ".Archives"
    let name := versioned edition mod
    let path := leanPath name
    writeEdition root path source
    seen := [mod]
    outputs := [path]
    archiveImports := [name]
  if !origin then
    -- Keep test programs outside the shipped module graph. Their imports can
    -- bring in additional edition-local modules such as migration fixtures.
    for name in ec.testModules.getD [] do
      let file := leanPath name
      let rename := fun (n : String) =>
        if within ec.localRoots n || n == cfg.relationModule then versioned edition n else n
      let test ← parseSource (← IO.FS.readFile (← checkedPath root file)) file rename root
      let localImports := test.imports.filter fun n => within ec.localRoots n && n != cfg.relationModule
      todo := localImports ++ todo
      let scope := if test.imports.any (fun n => rename n != n) then s!"\n\nopen {edition}\n" else ""
      let path := leanPath (testModule name)
      writeEdition root path (test.header ++ scope ++ test.body) true
      outputs := path :: outputs
  while let mod :: tail := todo do
    todo := tail
    if seen.contains mod then continue
    seen := mod :: seen
    if let some r := cfg.rollover then
      if !origin && r.module == mod then
        let old := shipped.getD r.bootstrap
        let ns := versioned edition mod
        let path := leanPath ns
        let prior := shippedEpoch <|> r.continuity.map (·.bootstrap)
        let storage ← if r.storage.isSome then do
            let some contract := shippedStorage
              | throw <| IO.userError "Missing storage contract of the previous release edition"
            pure (some contract)
          else pure none
        let relation := versioned edition cfg.relationModule
        let imports := (old.module :: prior.toList.map (·.module) ++
          storage.toList.flatMap (fun c => [c.module, relation]) ++ archiveImports).eraseDups
        let header := String.join (imports.map fun m => "import " ++ m ++ "\n")
        let epoch := prior.elim "" fun e => s!"abbrev epoch := _root_.{e.name}\n"
        let aliases := storage.elim "" fun c =>
          s!"abbrev storage := _root_.{c.name}\nabbrev migrate := _root_.{relation}.migrate\n"
        writeEdition root path s!"{header}\nnamespace {ns}\n\nabbrev release := _root_.{old.name}\n{epoch}{aliases}\nend {ns}\n"
        outputs := path :: outputs
        continue
    let rel := leanPath mod
    let oldInput := previous.filter fun _ =>
      !selected cfg rel && !within ec.generatedRoots mod && mod != stateCfg.currentModule
    let oldInput ← match oldInput with
      | some old => pure <| if ← (root / leanPath (versioned old mod)).pathExists then some old else none
      | none => pure none
    let file := leanPath (oldInput.map (versioned · mod) |>.getD mod)
    let content ← if let some identity := identities.lookup mod then pure identity
      else if !origin && mod == stateCfg.currentModule then pure (aliasSource stateCfg head)
      else IO.FS.readFile (← checkedPath root file)
    let original := fun (name : String) => match oldInput with
      | some old => if name.startsWith (old ++ ".") then (name.drop (old.length + 1)).toString else name
      | none => name
    let rename := fun (n : String) =>
      let m := original n
      if within ec.localRoots m || m == cfg.relationModule then versioned edition m else n
    let source ← parseSource content file rename root
    for dep in source.imports do
      let name := original dep
      if (within ec.localRoots name && name != cfg.relationModule) ||
          (origin && name == cfg.relationModule) then todo := name :: todo
    let body ← match oldInput with
      | some old => unwrap (editionNamespace ec old mod) source.body
      | none => pure source.body
    let ns := editionNamespace ec edition mod
    let path := leanPath (versioned edition mod)
    writeEdition root path (source.header ++ s!"\n\nnamespace {ns}\n" ++ body ++ s!"\nend {ns}\n")
    outputs := path :: outputs
  if origin then return outputs.mergeSort
  let active := "ReleaseHistory/Current.lean"
  let drivers := cfg.binding.drivers.map fun d => if within ec.localRoots d.module then
    versioned edition d.module else d.module
  let gates := ec.verificationModules.map (versioned edition ·)
  writeEdition root active (String.join ((gates ++ drivers).eraseDups.map fun m => "import " ++ m ++ "\n")) true
  outputs := active :: outputs
  for e in ec.executables do
    for (path, text) in ← runtimeFiles root ec edition e archive do
      writeEdition root path text true
      outputs := path :: outputs
  return outputs.mergeSort

private def projectGrants (root output : FilePath) (ec : EditionConfig) (tool lake : String) : IO Json := do
  discard <| Archive.run lake #["--offline", "exe", tool, "edition-grants", output.toString] root
  let declared ← loadJson output
  let targets : List String ← IO.ofExcept <| declared.getObjValAs? (List String) "runtimeTargets"
  let missing := targets.filter (fun name => !ec.executables.any (·.target == name))
  ensure missing.isEmpty s!"Release registration omits project runtime targets: {missing}"
  return ← field declared "grants"

private def auditProofs (root : FilePath) (cfg : Config) (ec : EditionConfig) (edition lake : String)
    (modules : List String) : IO Unit := withArchiveTempDir fun tmp => do
  let mut rules := #[]
  if let some tool := cfg.projectTool then
    let grants ← asArray (← projectGrants root (tmp / "project-grants.json") ec tool lake)
    ensure (!grants.isEmpty) "the project must register a full-scope theorem audit"
    for check in grants do
      let gate ← asString (← field check "module")
      ensure (ec.verificationModules.contains gate) s!"edition omits full project verification root {gate}"
      let rs ← asArray (← field check "rules")
      ensure (!rs.isEmpty) s!"no theorem grants for {gate}"
      for rule in rs do
        let decls ← IO.ofExcept (rule.getObjValAs? (List String) "declarations")
        let mapped := decls.map fun n => if within ec.localRoots n then versioned edition n else n
        rules := rules.push (rule.setObjVal! "declarations" (toJson mapped))
  let input := tmp / "edition-audit.json"
  IO.FS.writeBinFile input (jsonBytes (Json.mkObj [ ("edition", toJson edition),
    ("modules", toJson modules), ("rules", .arr rules) ]))
  discard <| Archive.run lake #["--offline", "exe", "pdd_core/PddSemanticHistory", "edition", input.toString] root

private def auditSources (root : FilePath) (cfg : Config) (edition lake : String)
    (historical : List String) : IO Unit := do
  if let some tool := cfg.projectTool then
    withArchiveTempDir fun tmp => do
      let input := tmp / "edition-sources.json"
      let request : EditionSourceRequest := ⟨edition, cfg.relationModule, cfg.editableModules, historical⟩
      IO.FS.writeBinFile input (jsonBytes (toJson request))
      discard <| Archive.run lake #["--offline", "exe", tool, "edition-policy", input.toString] root
  else
    -- A standalone project has no registered parser extensions or role map.
    -- Check the common safeguards for both implementation and proof sources.
    let implementation := forbiddenSyntaxForRole .llmImplementation
    let forbidden := (forbiddenSyntaxForRole .llmProof).filter implementation.contains
    for path in ← collectLeanFiles (root / (edition.replace "." "/")) do
      let full := normalizePath root ++ "/" ++ edition.replace "." "/" ++ "/"
      ensure (path.startsWith full) s!"unexpected edition file outside {full}: {path}"
      if within cfg.editableModules (leanModuleNameForPath (path.drop full.length).toString) then
        ensure (← checkForbiddenSyntax forbidden path) s!"unsafe editable release source: {path}"

private def checkRuntimeTarget (root tmp : FilePath) (lake : String) (exe : EditionExecutable)
    (plan : Option Update.Plan) : IO Unit := do
  let mod := runtimeModule exe
  if let some plan := plan then
    let check := tmp / "CheckedRunner.lean"
    IO.FS.writeFile check (Update.bindingSource plan)
    discard <| Archive.run lake #["--offline", "env", "lean", "--trust=0", check.toString] root
  let info := tmp / "target.json"
  discard <| Archive.run lake #["--offline", "run", "pdd_core/updateTargetInfo", exe.target, mod, info.toString] root
  let #[path, _, _] ← asArray (← loadJson info) | throw <| IO.userError "invalid executable target metadata"
  let actual ← archiveRealPath (root / (← asString path))
  ensure (actual.normalize == (← archiveRealPath (← checkedPath root (leanPath mod))).normalize)
    s!"Lake resolved {mod} outside its registered shipped source"

/-- During adoption, the existing modules still define their main at the root namespace. -/
def checkAdoptedExecutables (root : FilePath) (cfg : Config) (archive : Update.Revision) : IO Unit := do
  let some ec := cfg.edition | return
  validate ec
  let lake := (← IO.getEnv "LAKE").getD "lake"
  withArchiveTempDir fun tmp => do
    if let some tool := cfg.projectTool then
      discard <| projectGrants root (tmp / "project-grants.json") ec tool lake
    for exe in ec.executables do
      let mod := runtimeModule exe
      let plan ← exe.updatePlan.mapM fun path => do
        let plan ← Update.readPlan (← loadJson (← checkedPath root path))
        ensure (plan.binding.target == exe.target && plan.binding.mainModule == mod &&
          within ec.localRoots plan.binding.module && plan.before == archive)
          s!"Adopted update {exe.target} does not bind the selected archive and executable"
        return plan
      let expected := plan.elim (s!"import {exe.module}\n") (Update.mainSource ·.binding)
      ensure ((← IO.FS.readBinFile (← checkedPath root (leanPath mod))) == expected.toUTF8)
        s!"Adopted executable {exe.target} must dispatch to its registered implementation"
      discard <| Archive.run lake #["--offline", "build", "+" ++ mod] root
      checkRuntimeTarget root tmp lake exe plan

def checkExecutables (root : FilePath) (cfg : Config) (edition : String)
    (historical : List String := []) : IO Unit := do
  let some ec := cfg.edition | return
  validate ec
  let lake := (← IO.getEnv "LAKE").getD "lake"
  auditSources root cfg edition lake historical
  let gates := ec.verificationModules.map (versioned edition ·)
  let checked := gates ++ ec.executables.map (versioned edition ·.module)
  let targets := ["ReleaseHistory.Current"] ++ ec.executables.map runtimeModule ++
    (ec.testModules.getD []).map testModule ++ checked
  discard <| Archive.run lake (#["--offline", "build"] ++ targets.toArray.map ("+" ++ ·)) root
  for gate in gates do
    let file ← checkedPath root (leanPath gate)
    discard <| Archive.run lake #["--offline", "run", "pdd_core/checkSource", file.toString] root
  auditProofs root cfg ec edition lake checked
  for exe in ec.executables do
    let lock := root / "release.lock"
    let archive ← if ← lock.pathExists then do
        let releaseLock ← loadJson lock
        if (releaseLock.getObjVal? "edition").toOption == some (.str edition) then
          some <$> IO.ofExcept (releaseLock.getObjValAs? Update.Revision "archive") else pure none
      else pure none
    for (path, text) in ← runtimeFiles root ec edition exe archive do
      ensure ((← IO.FS.readBinFile (← checkedPath root path)) == text.toUTF8)
        s!"{exe.target} must dispatch to the verified implementation in {edition}"
    withArchiveTempDir fun tmp => do
      let plan ← exe.updatePlan.mapM fun _ => do
        Update.readPlan (← loadJson (root / "ReleaseHistory" / "Current" / (exe.target ++ ".plan.json")))
      checkRuntimeTarget root tmp lake exe plan

end PddCore.ReleasePreparation.Edition
