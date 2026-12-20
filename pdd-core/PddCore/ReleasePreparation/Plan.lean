import PddCore.Archive.Commit
import PddCore.Archive.Args
import PddCore.HistoryPolicy
import PddCore.StateHistory.Manifest

namespace PddCore.ReleasePreparation
open Lean System Archive StateHistory

abbrev Entry := SemanticHistory.Entry

/-- For a direct driver the result is the checked program itself. A
    dispatcher can select the relevant revision and submit a concrete input.
    The expected invocation is constructed by the protected adapter. -/
structure DriverRoute where
  argument : String
  input : Option String := none
  submit : Option String := none
deriving FromJson, ToJson

structure Binding where
  world : Entry
  source : Entry
  target : Entry
  semantics : Entry
  program : Entry
  proof : Entry
  drivers : List Entry
  route : Option DriverRoute := none
deriving FromJson, ToJson

structure Dependency where
  path : String
  commit : Option String := none
  sha256 : Option String := none
deriving FromJson, ToJson

structure EditionExecutable where
  target : String
  module : String
  updatePlan : Option String := none
deriving FromJson, ToJson

structure EditionConfig where
  localRoots : List String
  generatedRoots : List String
  executables : List EditionExecutable
  verificationModules : List String
  /-- Test programs compiled against the selected edition by the normal Lake test driver. -/
  testModules : Option (List String) := none
deriving FromJson, ToJson

/-- The provider arguments are shared across the retained execution and
    the next one. The old model's own cut defines the hand-off domain. -/
structure Continuity where
  epoch : Entry
  handoff : Entry
  admission : Entry
  coverage : Entry
  bootstrap : Entry
  parameters : Nat
deriving FromJson, ToJson

/-- A rolling model exposes the programs admitted on either side of the cut.
    `module.release` supplies the immutable predecessor to its implementation. -/
structure Rollover where
  «module» : String
  driver : Entry
  incoming : Entry
  outgoing : Entry
  incomingKey : String
  outgoingKey : String
  continuity : Option Continuity := none
  bootstrap : Entry
  /-- Public storage contract implemented by this edition. Its successor
      imports this declaration through the generated predecessor facade. -/
  storage : Option Entry := none
  /-- Protected HTTP service binding (generated contract and actual handler).
      Omit for releases without HTTP endpoints. -/
  service : Option Entry := none
deriving FromJson, ToJson

structure Config where
  specInputs : List String
  relationModule : String
  projectTool : Option String
  dependencies : List Dependency
  parents : List Archive.Update.Revision
  history : Json
  binding : Binding
  edition : Option EditionConfig := none
  editableModules : List String := []
  rollover : Option Rollover := none
deriving FromJson

def configPath := "release.config.json"

def readConfig (root : FilePath) : IO Config := do
  let mut raw ← loadJson (root / configPath)
  if let .ok registration := raw.getObjValAs? String "historyRegistration" then
    ensure (!(raw.getObjVal? "history").isOk) "Supply exactly one history registration"
    raw := raw.setObjVal! "history" (← loadJson (← StateHistory.checkedPath root registration))
  let cfg : Config ← IO.ofExcept <| fromJson? raw
  if let some r := cfg.rollover then
    discard <| leanName r.module
    discard <| leanName r.incomingKey
    discard <| leanName r.outgoingKey
    ensure (r.incomingKey != r.outgoingKey) "The two rolling admission keys must be distinct"
    ensure (cfg.edition.isSome && cfg.binding.drivers.contains r.driver)
      "A rolling predecessor must bind a registered deployment driver in the release edition"
    ensure (!cfg.editableModules.any (fun m =>
        [r.module, r.module ++ ".Archives"].any (fun name => name == m || name.startsWith (m ++ "."))))
      "The generated predecessor facade and archive references must be protected"
    if r.service.isSome then
      ensure (r.storage.isSome && r.continuity.isSome)
        "A registered rolling HTTP service requires a storage contract and execution model"
    for published in r.storage.toList ++ r.service.toList do
      discard <| leanName published.module
      discard <| leanName published.name
      let owns := fun (m : String) => published.module == m || published.module.startsWith (m ++ ".")
      ensure (cfg.edition.any (fun ec => ec.localRoots.any owns) && published.module != r.module &&
        !cfg.editableModules.any owns)
        "The published storage contract or service must belong to a protected module in this edition"
    if cfg.binding.route.any (·.input.isSome) then
      ensure r.continuity.isSome "A persistent deployment must register its execution history and hand-off proof"
    if let some h := r.continuity then
      for e in [h.epoch, h.handoff, h.admission, h.coverage, h.bootstrap] do
        discard <| leanName e.module
        discard <| leanName e.name
      for e in [h.epoch, h.handoff, h.admission] do
        ensure (!(cfg.editableModules.any fun m => e.module == m || e.module.startsWith (m ++ ".")))
          "A release's execution model and the hand-off binding must be protected"
    for e in [r.driver, r.incoming, r.outgoing, r.bootstrap] do
      discard <| leanName e.module
      discard <| leanName e.name
  if let some route := cfg.binding.route then
    for name in [route.argument] ++ route.input.toList ++ route.submit.toList do
      discard <| leanName name
    ensure (route.input.isSome == route.submit.isSome)
      "A submitted input and its expected effect constructor must be registered together"
    if route.input.isSome then
      for driver in cfg.binding.drivers do
        ensure (!(cfg.editableModules.any fun m => driver.module == m || driver.module.startsWith (m ++ ".")))
          "The dispatcher selecting an effectful invocation must be protected"
  for name in cfg.editableModules do discard <| leanName name
  ensure (cfg.editableModules.isEmpty || cfg.edition.isSome)
    "Editable implementation modules must belong to a separately named release edition"
  ensure (!(cfg.editableModules.any fun m => cfg.binding.target.module == m ||
      cfg.binding.target.module.startsWith (m ++ ".")))
    "The target surface observation must be registered in a protected specification or composition module"
  let stateDir ← StateHistory.stateRoot root
  ensure (cfg.specInputs.contains stateDir && !cfg.binding.drivers.isEmpty)
    s!"Release inputs must include {stateDir}/ and register the shipped drivers"
  discard <| leanName cfg.relationModule
  for name in cfg.specInputs do
    discard <| Update.checkedPath name
    ensure (![".git", ".lake", "releases", "release.lock", configPath].contains (name.splitOn "/").head!)
      s!"Reserved release input: {name}"
  for decl in [cfg.binding.world, cfg.binding.source, cfg.binding.target, cfg.binding.semantics, cfg.binding.program,
      cfg.binding.proof] ++ cfg.binding.drivers do
    discard <| leanName decl.module
    discard <| leanName decl.name
  return cfg

def selected (cfg : Config) (path : String) : Bool :=
  cfg.specInputs.any fun p => path == p || path.startsWith (p ++ "/")

def migrationPath (nodes : List Node) (source : Head) : IO (List Node) := do
  let path := nodes.dropWhile (fun n => n.head != source)
  ensure (!path.isEmpty) s!"Approved state is not descended from {source.node} ({source.sha256})"
  return path

def relationImports (source : Node) (edges : List Node) : List String :=
  (declPrefix source.node ++ ".State") :: edges.map (fun n => declPrefix n.node ++ ".FromParent")

/-- Each witness must satisfy its own version's invariant, even when that
    version never ran. Do not assume anything about the incoming old value.
    No intermediate binary or database is required. An unchanged head gets equality. -/
def relationDefinition (source : Node) (edges : List Node) (qualifier := "") : String := Id.run do
  let mut defs := []
  let mut previous := ""
  for (edge, i) in edges.zipIdx do
    let name := "through" ++ toString (i + 1)
    let next := qualifier ++ edge.migrate.getD ""
    let valid := edge.invariant?.elim "" fun name => s!" ∧ {qualifier}{name} new"
    let expr := if i == 0 then
        if edge.invariant?.isNone then next else s!"fun old new => {next} old new{valid}"
      else s!"fun old new => ∃ mid, {previous} old mid ∧ {next} mid new{valid}"
    defs := defs ++ [s!"private def {name} : {qualifier}{source.surface} → {qualifier}{edge.surface} → Prop :=\n  {expr}"]
    previous := name
  let target := edges.getLast?.getD source
  let final := if edges.isEmpty then "Eq" else previous
  return String.intercalate "\n\n" (defs ++ [s!"def migrate : {qualifier}{source.surface} → {qualifier}{target.surface} → Prop :=\n  {final}"])

def relationText (mod : String) (source : Node) (edges : List Node) : String :=
  String.intercalate "\n" ((relationImports source edges).map ("import " ++ ·)) ++
    s!"\n\nnamespace {mod}\n\n" ++ relationDefinition source edges ++ s!"\n\nend {mod}\n"

def continuityRoots (cfg : Config) : List Entry :=
  cfg.rollover.toList.flatMap fun r =>
    r.storage.toList ++ r.service.toList ++
      r.continuity.toList.flatMap fun c => [c.epoch, c.handoff, c.admission, c.coverage]

private def continuityChecks (c : Continuity) (previous : Entry) : String := Id.run do
  let args := (List.range c.parameters).map (fun i => "x" ++ toString i)
  let all := if args.isEmpty then "" else "∀ " ++ String.intercalate " " args ++ ", "
  let proof := if args.isEmpty then "rfl" else "fun " ++ String.intercalate " " (args.map fun _ => "_") ++ " => rfl"
  let call := fun (e : Entry) => "(" ++ String.intercalate " " (e.name :: args) ++ ")"
  let transfer := call c.handoff
  let epoch := call c.epoch
  return s!"example : {all}{transfer}.predecessor = {call previous} := {proof}\n" ++
    s!"example : {all}{epoch}.observe = {transfer}.observe := {proof}\n" ++
    s!"example : {all}{epoch}.model.initial = {transfer}.starts := {proof}\n" ++
    s!"example : {all}{transfer}.Certified {call c.admission} := {c.coverage.name}\n" ++
    s!"#pdd_check_trust {c.coverage.name} allowing [propext, Classical.choice, Quot.sound]\n"

def bindingSource (cfg : Config) (old : Entry) (previous : Option Entry := none)
    (savedEpoch : Option Entry := none) (savedStorage : Option Entry := none) : String := Id.run do
  let b := cfg.binding
  let history := cfg.rollover.bind (·.continuity)
  let checks := history.elim "" fun c => continuityChecks c (savedEpoch.getD c.bootstrap)
  let priorMods := ((continuityRoots cfg ++ savedEpoch.toList ++ savedStorage.toList ++
    history.toList.map (·.bootstrap)).map (·.module)) ++
    (if savedStorage.isSome then cfg.rollover.toList.map (·.module) else []) ++
    (cfg.rollover.toList.flatMap fun r => [r.incoming.module, r.outgoing.module]) ++ previous.toList.map (·.module)
  let storage := match cfg.rollover, savedStorage with
    | some r, some contract =>
      s!"example : {r.module}.storage = {contract.name} := rfl\n" ++
      s!"example : {r.module}.migrate = {cfg.relationModule}.migrate := rfl\n"
    | _, _ => ""
  let rolling := match cfg.rollover, previous with
    | some r, some shipped => s!"example : {r.incoming.name} = {shipped.name} := rfl\n" ++
      s!"example : {r.incoming.name} = {r.driver.name} {r.incomingKey} := rfl\n" ++
      s!"example : {r.outgoing.name} = {r.driver.name} {r.outgoingKey} := rfl\n"
    | _, _ => ""
  let invocation := fun (driver : Entry) => match b.route with
    | none => s!"example : {driver.name} = {b.program.name} := rfl\n"
    | some route =>
      let selected := s!"({driver.name} {route.argument})"
      match route.input, route.submit with
      | some input, some submit => s!"example : {selected}.run {input} = {submit} {b.program.name} := rfl\n"
      | _, _ => s!"example : {selected} = {b.program.name} := rfl\n"
  let mods := (["PddCore.Trust", old.module, b.world.module, b.target.module, b.semantics.module, b.program.module, b.proof.module,
    cfg.relationModule] ++ b.drivers.map (·.module) ++ priorMods).eraseDups
  return String.intercalate "\n" (mods.map ("import " ++ ·)) ++
    s!"\n\nexample : ∀ before old (after : {b.world.name}), {old.name} old before → " ++
    s!"{b.semantics.name} {b.program.name} before after → ∃ new, {b.target.name} new after ∧ " ++
    s!"{cfg.relationModule}.migrate old new := {b.proof.name}\n\n" ++
    s!"#pdd_check_trust {b.proof.name} allowing [propext, Classical.choice, Quot.sound]\n" ++
    String.join (b.drivers.map invocation) ++ rolling ++ checks ++ storage

def historyRegistration (cfg : Config) : IO Json := do
  let b := cfg.binding
  let roots : List Entry ← IO.ofExcept <| cfg.history.getObjValAs? (List Entry) "roots"
  let rolling := cfg.rollover.toList.flatMap fun r => [r.incoming, r.outgoing]
  return cfg.history.setObjVal! "roots"
    (toJson ((roots ++ [b.world, b.target, b.semantics, b.program, b.proof] ++ b.drivers ++ rolling ++ continuityRoots cfg).eraseDups))

end PddCore.ReleasePreparation
