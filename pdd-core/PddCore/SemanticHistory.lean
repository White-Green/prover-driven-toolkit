import Lean
import Lean.Util.ForEachExpr
import Lean.Util.FoldConsts
import PddCore.Trust
import PddCore.HistoryPolicy
import PddCore.HistoryVocabulary
import PddCore.StateHistory.Manifest

namespace PddCore.SemanticHistory

open Lean

/-- These are PDD's shared modeling vocabularies. A policy chooses specific
    modules, and every declaration actually used in one is still traversed.
    In particular a facade cannot expose an unlisted native implementation. -/
def foundationVocabulary : List String := [
  "PddCore.Basic", "PddCore.Effect", "PddCore.Program", "PddCore.ProgramProtocol", "PddCore.Protocol",
  "PddCore.Application", "PddCore.Runtime", "PddCore.Transition",
  "PddPersist", "PddPersist.Failure", "PddPersist.Program", "PddPersist.History", "PddPersist.ObservedCommit",
  "PddPersist.Runtime", "PddPersist.Refinement", "PddPersist.Backend", "PddPersist.Total",
  "PddPersist.Projection", "PddPersist.Durability", "PddPersist.Upgrade", "PddPersist.Deployment",
  "PddPersistSQLite.Configuration", "PddPersistSQLite.AST", "PddPersistSQLite.Service",
  "PddPersistSQLite.Driver", "PddPersistSQLite.Driver.Protocol",
  "PddPersistSQLite.Transaction", "PddPersistSQLite.ServiceSemantics", "PddPersistSQLite.Contracts",
  "PddPersist.Evolution", "PddPersist.DeploymentProtocol", "PddPersist.Maintenance",
  "PddEvolution.Controller", "PddEvolution.Contract", "PddEvolution.History",
  "PddEvolution.System", "PddEvolution.Atomic", "PddEvolution.OneShot", "PddEvolution.Release",
  "PddPersistSQLite.Format", "PddPersistSQLite.Upgrade", "PddPersistSQLite.Progress",
  "PddPersistSQLite.ReleaseV1",
  "PddClock.Model", "PddClock.Failure", "PddClock.Service",
  "PddClock.Trusted", "PddCrypto.Trusted", "PddCrypto.ServiceSemantics",
  "PddCrypto.Reference", "PddCrypto.Encoding", "PddCrypto.Runtime", "LeanSha256.Core", "Base64.Encode",
  "PddCrypto.Model", "PddCrypto.Failure", "PddCrypto.RuntimeSecurity", "PddCrypto.Service",
  "SQLiteFormal.AST", "SQLiteFormal.Semantics", "SQLiteFormal.ReleaseV1", "SQLiteFormal.Transaction",
  "SQLiteFormal.Progress", "SQLiteFormal.RowFrame"]

private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def unique (label : String) (values : List String) : IO Unit := do
  ensure (values.eraseDups.length == values.length) s!"duplicate {label} in history policy"
  for value in values do
    ensure (!value.isEmpty && value.toName.toString == value &&
      (value.splitOn ".").all (!·.isEmpty)) s!"invalid history name '{value}'"

private def ownerOf (env : Environment) (n : Name) : IO Name := do
  let some i := env.getModuleIdxFor? n | throw (IO.userError s!"unattributed declaration '{n}'")
  return env.header.moduleNames[i]!

private def constant (env : Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.find? n | throw (IO.userError s!"missing declaration '{n}'")
  return ci

/-- FoldConsts omits the structure name embedded in kernel projection nodes.
    Include those names as well as explicit constants, including in proof terms. -/
private def exprRefs (expr : Expr) (seen : IO.Ref NameSet) : IO Unit := do
  expr.forEach fun e => do
    match e with
    | .const n _ | .proj n .. => seen.modify (·.insert n)
    | _ => pure ()

private def dependencies (ci : ConstantInfo) (withValue := true) : IO NameSet := do
  let refs ← IO.mkRef ({} : NameSet)
  exprRefs ci.type refs
  if withValue then
    if let some value := ci.value? (allowOpaque := true) then exprRefs value refs
  match ci with
  | .inductInfo i => refs.modify (· ++ .ofList (i.all ++ i.ctors))
  | .ctorInfo i => refs.modify (·.insert i.induct)
  | .recInfo i =>
    refs.modify (· ++ .ofList i.all)
    for rule in i.rules do
      refs.modify (·.insert rule.ctor)
      exprRefs rule.rhs refs
  | _ => pure ()
  return ← refs.get

private def isDistributionModule (lib : System.FilePath)
    (cache : IO.Ref (NameMap Bool)) (mod : Name) : IO Bool := do
  if let some yes := (← cache.get).find? mod then return yes
  let root := mod.getRoot
  let mut result := false
  if [`Init, `Std, `Lean].contains root then
    let path ← realPathNormalized (← findOLean mod)
    result := lib.components.isPrefixOf path.components
  cache.modify (·.insert mod result)
  return result

private def unsafeIO (n : Name) : Bool :=
  [`IO, `BaseIO, `EIO].any (·.isPrefixOf n)

private def expose (c : Contract) : NameSet :=
  .ofList ((c.operations ++ c.laws ++ c.symbols).map String.toName)

private def structuralExport (ci : ConstantInfo) (publicNames : NameSet) : Bool :=
  match ci with
  | .ctorInfo i => publicNames.contains i.induct
  | .recInfo i => !i.all.isEmpty && i.all.all publicNames.contains
  | _ => false

/-- Lean emits native-code companions for ordinary, kernel-checked recursion.
    These internal names are not separate source declarations. The safe original
    is independently audited and a kernel term referring to unsafe code fails. -/
private def compilerCompanion (env : Environment) (ci : ConstantInfo) : Bool :=
  ci.isPartial && go ci.name
where
  generated (name : Name) : Bool := Id.run do
    let some original := Compiler.isUnsafeRecName? name | return false
    let some safe := env.find? original | return false
    return (safe matches .defnInfo _) && !safe.isUnsafe && !safe.isPartial &&
      env.getModuleIdxFor? ci.name == env.getModuleIdxFor? original
  go : Name → Bool
    | .anonymous => false
    | name@(.str parent _) | name@(.num parent _) => generated name || go parent

-- Fields of a Prop-valued record are theorem declarations in Lean. Projecting
-- a field still requires the caller to supply that record as evidence.
private def proofProjection (publicNames : NameSet) : Expr → Bool
  | .lam _ _ body _ | .mdata _ body => proofProjection publicNames body
  | .proj structureName _ (.bvar _) => publicNames.contains structureName
  | _ => false

/-- Only transparent public constants may transmit a version anchor. A law
    about an arbitrary provider cannot be admitted as a law of this release. -/
private partial def hasAnchor (env : Environment) (contract : Contract) (todo : List Name)
    (seen : NameSet := {}) : IO Bool := do
  let opNames := contract.operations.map String.toName
  let symbols := contract.symbols.map String.toName
  let mut seen := seen
  let mut next := []
  for n in todo do
    if seen.contains n then continue
    if opNames.contains n then return true
    seen := seen.insert n
    if symbols.contains n then
      if let .defnInfo d ← constant env n then
        let refs ← IO.mkRef ({} : NameSet)
        exprRefs d.value refs
        next := (← refs.get).toList ++ next
  if next.isEmpty then return false
  hasAnchor env contract next seen

private def verifyContract (env : Environment) (c : Contract) : IO Unit := do
  unique "contract export" (c.operations ++ c.laws ++ c.symbols)
  ensure (!c.operations.isEmpty && !c.laws.isEmpty) s!"'{c.module}' requires opaque operations and proved laws"
  let publicNames := expose c
  for n in publicNames do
    ensure ((← ownerOf env n) == c.module.toName && !isPrivateName n)
      s!"contract export '{n}' is not public in '{c.module}'"
    let ci ← constant env n
    let isOperation := c.operations.contains n.toString
    let isLaw := c.laws.contains n.toString
    if isOperation then
      ensure (ci matches .opaqueInfo _) s!"contract operation '{n}' must be opaque"
    else if isLaw then
      ensure (ci matches .thmInfo _) s!"contract law '{n}' must be a proved theorem"
      ensure (← hasAnchor env c (← dependencies ci false).toList)
        s!"contract law '{n}' is not about a declared opaque operation of '{c.module}'"
    else
      let proofField := match ci with
        | .thmInfo thm => proofProjection publicNames thm.value
        | _ => false
      ensure (proofField || !(ci matches .opaqueInfo _ | .thmInfo _ | .axiomInfo _))
        s!"opaque values and theorem exports require an explicit operation or law: '{n}'"
    for dep in ← dependencies ci (!isOperation && !isLaw) do
      if (← ownerOf env dep) == c.module.toName then
        ensure (publicNames.contains dep || structuralExport (← constant env dep) publicNames)
          s!"public contract '{n}' exposes undeclared contract member '{dep}'"

private def isPredicateType : Expr → Bool
  | .forallE _ _ body _ => isPredicateType body
  | .sort .zero => true
  | _ => false

private def checkEntry (env : Environment) (modules : NameSet) (entry : Entry) : IO ConstantInfo := do
  let n := entry.name.toName
  ensure (modules.contains entry.module.toName && (← ownerOf env n) == entry.module.toName &&
          !n.isInternalDetail) s!"'{entry.name}' is not a public entry of local module '{entry.module}'"
  constant env n

/-- Unfolding a public archived decoder can put its generated matcher directly
    in a new proof term. Allow the helper reached by that public definition's
    kernel body; an unrelated or private declaration is not part of its API. -/
private def publicHistoricalDependency (env : Environment) (name : Name) : Bool := Id.run do
  if isPrivateName name then return false
  unless name.isInternalDetail do return true
  let parent := name.getPrefix
  if parent.isInternalDetail then return false
  let some (.defnInfo defn) := env.find? parent | return false
  return env.getModuleIdxFor? name == env.getModuleIdxFor? parent &&
    defn.value.getUsedConstantsAsSet.contains name

/-- Ask the kernel whether the archived statement has precisely the external
    proposition's meaning. A theorem contributes its type, never evidence. -/
def verifyClaimSources (cfg : Policy) : IO Unit := do
  if cfg.statementSources.isEmpty then return
  unique "claim source for statement" (cfg.statementSources.map (·.name))
  let sourceModules := (cfg.statementSources.map (·.sourceModule)).eraseDups
  unique "statement source module" sourceModules
  let mods := (cfg.statementSources.map (·.module) ++ sourceModules).eraseDups
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => {module := m.toName : Import}) {}
    (trustLevel := 0) (loadExts := false)
  let locals := NameSet.ofList (cfg.modules.map String.toName)
  let sources := NameSet.ofList (sourceModules.map String.toName)
  for mapping in cfg.statementSources do
    ensure (cfg.statements.contains mapping.toEntry)
      s!"claim '{mapping.name}' must be listed in statements"
    let claim ← checkEntry env locals mapping.toEntry
    ensure ((claim matches .defnInfo _) && isPredicateType claim.type)
      s!"claim '{mapping.name}' must define a proposition or predicate"
    let original ← checkEntry env sources ⟨mapping.sourceModule, mapping.source⟩
    ensure (claim.levelParams.length == original.levelParams.length)
      s!"universe parameters differ for claim '{mapping.name}'"
    let levels := claim.levelParams.map Level.param
    let eq := fun (a b : Expr) => Kernel.isDefEq env {} a b matches .ok true
    let same := match original with
      | .thmInfo _ => eq claim.type (.sort .zero) &&
          eq (claim.instantiateValueLevelParams! levels) (original.instantiateTypeLevelParams levels)
      | .defnInfo _ => eq claim.type (original.instantiateTypeLevelParams levels) &&
          eq (claim.instantiateValueLevelParams! levels) (original.instantiateValueLevelParams! levels)
      | _ => false
    ensure same s!"expanded claim '{mapping.name}' differs from source claim '{mapping.source}'"

-- Serialize checked terms without pretty printing or environment-dependent
-- name shortening. Distinguish numeric name components from string components.
private def nameData (n : Name) : Json := .arr (go n)
where
  go : Name → Array Json
    | .anonymous => #[]
    | .str p s => (go p).push (.str s)
    | .num p i => (go p).push (toJson i)

private def levelData : Level → Json
  | .zero => .arr #["zero"]
  | .succ x => .arr #["succ", levelData x]
  | .max x y => .arr #["max", levelData x, levelData y]
  | .imax x y => .arr #["imax", levelData x, levelData y]
  | .param n => .arr #["param", nameData n]
  | .mvar v => .arr #["mvar", nameData v.name]

private def binderData : BinderInfo → Json
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

private structure TermTable where
  cache : ExprStructMap Nat := {}
  ids : Std.HashMap Json Nat := {}
  nodes : Array Json := #[]
deriving Inhabited

/-- De Bruijn indices retain binding without tactic-generated local names.
    Intern canonical nodes in first-occurrence order, independently of sharing
    decisions in the imported olean. Metadata does not participate in reduction. -/
private partial def termId (expr : Expr) : StateM TermTable Nat := do
  if let some i := (← get).cache.get? expr then return i
  if let .mdata _ e := expr then return ← termId e
  let node : Json ← match expr with
    | .bvar i => pure <| .arr #["bvar", toJson i]
    | .fvar v => pure <| .arr #["fvar", nameData v.name]
    | .mvar v => pure <| .arr #["mvar", nameData v.name]
    | .sort u => pure <| .arr #["sort", levelData u]
    | .const n us => pure <| .arr #["const", nameData n, toJson (us.map levelData)]
    | .app f x => pure <| .arr #["app", toJson (← termId f), toJson (← termId x)]
    | .lam _ t b i => pure <| .arr #["lam", binderData i, toJson (← termId t), toJson (← termId b)]
    | .forallE _ t b i => pure <| .arr #["forall", binderData i, toJson (← termId t), toJson (← termId b)]
    | .letE _ t v b nondep => pure <| .arr #["let", toJson nondep, toJson (← termId t),
        toJson (← termId v), toJson (← termId b)]
    | .lit (.natVal i) => pure <| .arr #["nat", toJson i]
    | .lit (.strVal s) => pure <| .arr #["str", toJson s]
    | .proj s i x => pure <| .arr #["proj", nameData s, toJson i, toJson (← termId x)]
    | .mdata .. => unreachable!
  modifyGet fun s =>
    if let some i := s.ids.get? node then
      (i, { s with cache := s.cache.insert expr i })
    else
      let i := s.nodes.size
      (i, ⟨s.cache.insert expr i, s.ids.insert node i, s.nodes.push node⟩)

private def hintsData : ReducibilityHints → Json
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular h => .arr #["regular", toJson h.toNat]

/-- The caller hashes the JSON of each actually used shared declaration. Its
    module can change independently of the declaration's kernel semantics. -/
private def foundationTerm (ci : ConstantInfo) (interfaceOnly := false) : Json := Id.run do
  let ((type, fields), table) := (do
    let type ← termId ci.type
    let fields : Json ← match ci with
      | .defnInfo v =>
        let hint := if interfaceOnly && (v.hints matches .regular _) then .str "regular" else hintsData v.hints
        pure <| .arr #["def", toJson (← termId v.value), hint]
      | .opaqueInfo v => if interfaceOnly then pure (Json.str "opaque") else pure <| .arr #["opaque", toJson (← termId v.value)]
      | .thmInfo v => if interfaceOnly then pure (Json.str "theorem") else pure <| .arr #["theorem", toJson (← termId v.value)]
      | .inductInfo v => pure <| .arr #["induct", toJson v.numParams, toJson v.numIndices,
          toJson (v.all.map nameData), toJson (v.ctors.map nameData), toJson v.numNested,
          toJson v.isRec, toJson v.isReflexive]
      | .ctorInfo v => pure <| .arr #["ctor", nameData v.induct, toJson v.cidx,
          toJson v.numParams, toJson v.numFields]
      | .recInfo v =>
        let rules ← v.rules.mapM fun r => do
          return Json.arr #[nameData r.ctor, toJson r.nfields, toJson (← termId r.rhs)]
        pure <| .arr #["rec", toJson (v.all.map nameData), toJson v.numParams, toJson v.numIndices,
          toJson v.numMotives, toJson v.numMinors, toJson rules, toJson v.k]
      | .axiomInfo _ | .quotInfo _ => unreachable!
    return (type, fields) : StateM TermTable (Nat × Json)).run {}
  return .arr #[nameData ci.name, toJson (ci.levelParams.map nameData), toJson type,
    fields, .arr table.nodes]

/-- Audit all definitions in each copied module (including generated helpers),
    and only the used terms from shared PDD vocabulary. Checking only the
    named root would let unused definitions in an archived file escape audit. -/
def audit (cfg : Policy) (interfaces : List (String × String) := [])
    (inherited : List String := []) : IO Json := do
  ensure (!cfg.modules.isEmpty && !cfg.roots.isEmpty) "history requires application modules and public entries"
  let contractModules := cfg.contracts.map (·.module)
  unique "module" (cfg.modules ++ contractModules ++ cfg.foundationModules ++ cfg.historicalModules)
  unique "root" (cfg.roots.map (·.name))
  unique "statement" (cfg.statements.map (·.name))
  let reserved := [`Init, `Std, `Lean, `Lake, `PddCore, `PddPersist, `PddPersistSQLite,
    `PddCrypto, `PddClock, `PddEvolution, `SQLiteFormal]
  for mod in cfg.modules ++ cfg.historicalModules do
    ensure (!(reserved.contains mod.toName.getRoot)) s!"toolkit module '{mod}' cannot be declared application-owned"
  for mod in cfg.foundationModules do
    ensure (foundationVocabulary.contains mod) s!"unapproved PDD foundation module '{mod}'"
  let sysroot ← findSysroot
  initSearchPath sysroot
  let lib ← realPathNormalized (← getLibDir sysroot)
  let builtinCache ← IO.mkRef {}
  let builtin := isDistributionModule lib builtinCache
  let modules : NameSet := .ofList (cfg.modules.map String.toName)
  let foundations : NameSet := .ofList (cfg.foundationModules.map String.toName)
  let historical : NameSet := .ofList (cfg.historicalModules.map String.toName)
  let mut contracts : NameMap Contract := {}
  for c in cfg.contracts do contracts := contracts.insert c.module.toName c
  -- A parent can still depend on a registered module that the current
  -- application no longer imports. Its declaration ranges are required when
  -- capturing the union of both vocabularies.
  let inheritedModules := if inherited.isEmpty then [] else interfaces.map Prod.fst
  let imports := (cfg.modules ++ contractModules ++ inheritedModules).toArray.map fun m =>
    {module := m.toName : Import}
  let env ← importModules imports {} (trustLevel := 0) (loadExts := false)
  for entry in cfg.roots do discard <| checkEntry env modules entry
  for s in cfg.statements do
    let decl ← checkEntry env modules s
    ensure ((decl matches .defnInfo _) && isPredicateType decl.type)
      s!"statement '{s.name}' must define a proposition or predicate; it cannot assert a proof"
  for c in cfg.contracts do verifyContract env c
  let mut queue : List Name := []
  let mut count := 0
  for h : i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    if !modules.contains mod && !contracts.contains mod then continue
    let data := env.header.moduleData[i]!
    for imp in data.imports do
      ensure (modules.contains imp.module || contracts.contains imp.module || historical.contains imp.module ||
        foundations.contains imp.module || (← builtin imp.module))
        s!"history module '{mod}' imports unsupported module '{imp.module}'"
      ensure (!(contracts.contains mod && (modules.contains imp.module || historical.contains imp.module)))
        s!"contract '{mod}' depends on application module '{imp.module}'"
    for ci in data.constants do
      if compilerCompanion env ci then continue
      queue := ci.name :: queue
      count := count + 1
  let mut visited : NameSet := {}
  let mut foundationUsed : NameSet := {}
  let mut foundationDecls : NameSet := {}
  let mut unsupported : Std.HashSet String := {}
  let mut stdQueue := []
  let allowedAxioms := leanFoundationalAxioms.map (·.name)
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if visited.contains n then continue
    visited := visited.insert n
    let ci ← constant env n
    let owner ← ownerOf env n
    -- Lean generates equation theorems on demand, so an old function's
    -- internal equation can be owned by the first *consumer* to request it.
    if n.isInternalDetail && modules.contains owner then
      if let some parent := env.getModuleIdxFor? n.getPrefix then
        ensure (!historical.contains env.header.moduleNames[parent]!)
          s!"'{n}' is an internal historical declaration generated in '{owner}'"
    -- A recursive partial def has an opaque kernel placeholder and a separate
    -- partial implementation. A client can refer only to the placeholder,
    -- so checking the safety flag of that name alone would miss the override.
    let partialBody := (ci matches .opaqueInfo _) && env.contains (Compiler.mkUnsafeRecName n)
    ensure (!ci.isUnsafe && !ci.isPartial && !partialBody && !(ci matches .axiomInfo _))
      s!"unsupported unsafe, partial or axiom declaration '{n}' in '{owner}'"
    ensure ((Compiler.getImplementedBy? env n).isNone && (getExternAttrData? env n).isNone)
      s!"'{n}' has a native implementation override outside the checked kernel term"
    if foundations.contains owner then
      if owner == `PddCore.Basic then
        ensure ((`PddCore.ActionSpec).isPrefixOf n)
          s!"unsupported shared declaration '{n}' in '{owner}'"
      if owner == `PddCrypto.Runtime then
        ensure ([`PddCrypto.Runtime.PasswordHash, `PddCrypto.Runtime.passwordIterations].contains n)
          s!"unsupported shared declaration '{n}' in '{owner}'"
      foundationUsed := foundationUsed.insert owner
      foundationDecls := foundationDecls.insert n
    for dep in ← dependencies ci do
      let target ← ownerOf env dep
      if (← builtin target) || historical.contains target then
        ensure (!unsafeIO dep) s!"'{n}' uses native IO '{dep}' in proof history"
        ensure (!historical.contains target || publicHistoricalDependency env dep)
          s!"'{n}' references internal historical declaration '{dep}'"
        stdQueue := dep :: stdQueue
      else
        if target != owner then
          if let some c := contracts.find? target then
            ensure ((expose c).contains dep || structuralExport (← constant env dep) (expose c))
              s!"'{n}' references unexported contract declaration '{dep}'"
        if modules.contains target || contracts.contains target || foundations.contains target then
          queue := dep :: queue
        else
          unsupported := unsupported.insert s!"unsupported declaration '{dep}' from '{target}' (used by '{n}')"
  unless unsupported.isEmpty do
    throw <| IO.userError (String.intercalate "\n" (unsupported.toArray.qsort (· < ·) |>.toList.take 30))
  -- The pinned Lean distribution supplies ordinary definitions as well as
  -- bootstrap axioms. Traverse shared proof terms once across all roots.
  while !stdQueue.isEmpty do
    let n := stdQueue.head!
    stdQueue := stdQueue.tail!
    if visited.contains n then continue
    visited := visited.insert n
    let ci ← constant env n
    if ci matches .axiomInfo _ then
      ensure (allowedAxioms.contains n) s!"history proof uses unapproved axiom '{n}'"
    stdQueue := ci.getUsedConstantsAsSet.toList ++ stdQueue
  -- Hash interfaces only after the kernel and dependency checks above.
  -- An opaque provider and a theorem are pinned by their types. Their bodies
  -- must still be well-typed and use only the authorised axioms on every replay.
  let mut surface := []
  let mut required := (cfg.roots ++ cfg.statements).map (·.name.toName) ++
    cfg.contracts.flatMap (fun c => (c.operations ++ c.laws ++ c.symbols).map String.toName)
  let mut inspected : NameSet := {}
  while let n :: todo := required do
    required := todo
    if inspected.contains n then continue
    inspected := inspected.insert n
    let owner ← ownerOf env n
    if (← builtin owner) || historical.contains owner then continue
    let ci ← constant env n
    surface := (n.toString, foundationTerm ci true) :: surface
    let transparent := !(ci matches .thmInfo _ | .opaqueInfo _)
    for dep in ← dependencies ci transparent do required := dep :: required
  let sources ← if interfaces.isEmpty then pure [] else
    vocabularySources env interfaces contractModules
      (.ofList (inherited ++ foundationDecls.toList.map Name.toString))
  let mut terms := []
  for n in foundationDecls do
    terms := (n.toString, foundationTerm (← constant env n)) :: terms
  return Json.mkObj [
    ("modules", toJson cfg.modules), ("roots", toJson cfg.roots),
    ("statements", toJson cfg.statements), ("contracts", toJson cfg.contracts),
    ("historicalModules", toJson cfg.historicalModules),
    ("foundationModules", toJson (foundationUsed.toArray.qsort Name.lt |>.map (·.toString))),
    ("foundationDeclarations", toJson (foundationDecls.toArray.qsort Name.lt |>.map (·.toString))),
    ("interfaces", Json.mkObj (sources.map fun (m, s) => (m, toJson s))),
    ("publicTerms", Json.mkObj surface), ("foundationTerms", Json.mkObj terms),
    ("declarations", toJson count)]

private def binderDomain (type : Expr) (index : Nat) : Option Expr := do
  let .forallE _ domain body _ := type | none
  match index with
  | 0 => return domain
  | n+1 => binderDomain body n

private def fieldName (ctor : Expr) (index : Nat) : Option Name := do
  let .forallE name _ body _ := ctor | none
  match index with
  | 0 => return name
  | n+1 => fieldName body n

/-- Extensions stay disabled during the audit. Check the kernel projection
    and the matching constructor field directly. A function returning the
    expected type regardless of the receiver cannot stand in for a field. -/
private def verifyProjection (env : Environment) (config : ConstantInfo) (field : Name)
    (expectedType expected : Expr) (kind target : String) : IO Unit := do
  let invalid := s!"{field} must be a direct {kind} field of a non-parameterized structure"
  let projection ← constant env field
  let some (.lam _ (.const receiver []) (.proj structureName index (.bvar 0)) _) := projection.value?
    | throw (IO.userError invalid)
  let .inductInfo info ← constant env structureName | throw (IO.userError invalid)
  let [ctor] := info.ctors | throw (IO.userError invalid)
  let some name := fieldName (← constant env ctor).type index | throw (IO.userError invalid)
  ensure (receiver == structureName && info.numParams == 0 && info.numIndices == 0 &&
    structureName ++ name == field && (← ownerOf env field) == (← ownerOf env structureName) &&
    projection.levelParams.isEmpty && config.levelParams.isEmpty) invalid
  let actual := mkApp (mkConst field) (mkConst config.name)
  let .ok type := Kernel.check env {} actual
    | throw <| IO.userError s!"{field} cannot be applied to {config.name}"
  ensure (Kernel.isDefEq env {} type expectedType matches .ok true) invalid
  ensure (Kernel.isDefEq env {} actual expected matches .ok true)
    s!"{field} applied to {config.name} must select the current {target}"

/-- Audit elaborated state declarations and registered positions in public contracts. -/
private def verifyState (request : Json) : IO Unit := do
  let modules ← IO.ofExcept <| request.getObjValAs? (List String) "modules"
  let node ← IO.ofExcept <| request.getObjValAs? StateHistory.Node "node"
  let bindings ← IO.ofExcept <| request.getObjValAs? (List StateHistory.Binding) "bindings"
  let aliases ← IO.ofExcept <| request.getObjValAs? (List String) "aliases"
  let ns := StateHistory.declPrefix node.node
  let sysroot ← findSysroot
  initSearchPath sysroot
  let lib ← realPathNormalized (← getLibDir sysroot)
  let cache ← IO.mkRef {}
  let builtin := isDistributionModule lib cache
  let allowed := NameSet.ofList (modules.map String.toName)
  let imports := (modules ++ bindings.map (·.module)).eraseDups.toArray
  let env ← importModules (imports.map fun m => {module := m.toName : Import}) {}
    (trustLevel := 0) (loadExts := false)
  let stateMod := (ns ++ ".State").toName
  let surface := mkConst node.surface.toName
  let durable := mkConst node.durable.toName
  let equal := fun a b => Kernel.isDefEq env {} a b matches .ok true
  let arrow := fun dom body => Expr.forallE .anonymous dom body .default
  let mut roots := []
  for (n, type) in [(node.surface, mkSort 1), (node.durable, mkSort 1),
      (node.projection, arrow surface durable)] do
    let ci ← constant env n.toName
    ensure ((← ownerOf env ci.name) == stateMod && ci.levelParams.isEmpty && equal ci.type type)
      s!"unexpected owner or type for {n}"
    roots := n.toName :: roots
  -- Older nodes have no invariant. Once declared, every successor owns its
  -- predicate and the dependency walk covers it even after it ceases to be head.
  let invariantName := (ns ++ ".invariant").toName
  let predicate := arrow surface (mkSort 0)
  let hasInvariant := env.contains invariantName
  if hasInvariant then
    let ci ← constant env invariantName
    ensure ((ci matches .defnInfo _) && (← ownerOf env invariantName) == stateMod &&
      ci.levelParams.isEmpty && equal ci.type predicate)
      s!"{invariantName} must be a definition of type SurfaceState → Prop in {stateMod}"
    roots := invariantName :: roots
  if StateHistory.isArchivedId node.node || node.invariant?.isSome then
    ensure (node.invariant? == (if hasInvariant then some invariantName.toString else none))
      s!"seal {invariantName} with a matching invariant binding"
  if let some parent := node.parent then
    let migrate := node.migrate.get!.toName
    let ci ← constant env migrate
    let parentNs := StateHistory.declPrefix parent.node
    if StateHistory.isArchivedId node.node then
      ensure (hasInvariant || !env.contains (parentNs ++ ".invariant").toName)
        s!"cannot drop the parent state invariant in {node.node}"
    let old := mkConst (parentNs ++ ".SurfaceState").toName
    ensure ((ci matches .defnInfo _) && (← ownerOf env migrate) == (ns ++ ".FromParent").toName &&
      ci.levelParams.isEmpty && equal ci.type (arrow old (arrow surface (mkSort 0))))
      s!"{migrate} must define the migration relation between its registered parent and child"
    roots := migrate :: roots
  for alias in aliases do
    let n := (ns ++ "." ++ alias).toName
    ensure ((← ownerOf env n) == stateMod) s!"unmanaged state alias {n}"
    roots := n :: roots
  for b in bindings do
    let ci ← constant env b.name.toName
    ensure ((← ownerOf env ci.name) == b.module.toName) s!"unexpected owner for {ci.name}"
    match b.site with
    | .projection field =>
      verifyProjection env ci field.toName (mkSort 1) surface "Type-valued" "surface state"
    | .invariant field =>
      verifyProjection env ci field.toName predicate (mkConst invariantName) "predicate" "state invariant"
    | .argument index parameters target =>
      let some dom := binderDomain ci.type index
        | throw <| IO.userError s!"missing argument {index} of {b.name}"
      let mut actual := dom
      for i in parameters do
        let some arg := actual.getAppArgs[i]? | throw <| IO.userError s!"bad type path in {b.name}"
        actual := arg
      ensure (equal actual (if target == "surface" then surface else durable))
        s!"{b.name}, argument {index} at {parameters}, must use {node.node}'s {target} state"
  let mut visited : NameSet := {}
  let mut queue := roots.map fun n => (n, [n])
  let authorized := leanFoundationalAxioms.map (·.name)
  while let (n, path) :: rest := queue do
    queue := rest
    if visited.contains n then continue
    visited := visited.insert n
    let ci ← constant env n
    let owner ← ownerOf env n
    if ← builtin owner then
      ensure (!unsafeIO n && (!(ci matches .axiomInfo _) || authorized.contains n))
        s!"unsupported foundation {n} via {path.reverse}"
      continue
    ensure (allowed.contains owner) s!"unmanaged state dependency {owner}: {path.reverse}"
    ensure (!ci.isUnsafe && !ci.isPartial && !(ci matches .axiomInfo _) &&
      (Compiler.getImplementedBy? env n).isNone && (getExternAttrData? env n).isNone)
      s!"unsupported state declaration {n} via {path.reverse}"
    for dep in ← dependencies ci do queue := (dep, dep :: path) :: queue

structure EditionRule where
  declarations : List String
  allowedAxioms : List String
deriving FromJson, ToJson

/-- The fixed checker imports the shipped edition with extension loading disabled. The project
    rules apply to the same qualified declarations as the build; extra local theorems also
    receive the default foundational allowlist. Share the dependency walk across those theorems. -/
private def verifyEdition (request : Json) : IO Unit := do
  let edition := (← IO.ofExcept (request.getObjValAs? String "edition")).toName
  let gates ← IO.ofExcept (request.getObjValAs? (List String) "modules")
  let rules ← IO.ofExcept (request.getObjValAs? (List EditionRule) "rules")
  ensure (!gates.isEmpty) "missing edition verification modules"
  let sysroot ← findSysroot
  initSearchPath sysroot
  let env ← importModules (gates.toArray.map fun m => { module := m.toName : Import }) {}
    (trustLevel := 0) (loadExts := false)
  TrustAudit.checkImportedAxioms env sysroot
  if !rules.isEmpty then
    let grants := rules.map fun r => {
      declarations := r.declarations.map String.toName
      allowedAxioms := r.allowedAxioms.map fun a => ⟨a.toName, "project grant"⟩ : AssumptionRule }
    IO.ofExcept (TrustAudit.checkRules env grants)
  let allowed := leanFoundationalAxioms.map (·.name)
  let mut pending : List (Name × Name) := []
  for (name, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if edition.isPrefixOf env.header.moduleNames[idx.toNat]! then
        ensure (!(ci.type.hasSorry || (ci.value? true).any Expr.hasSorry))
          s!"edition declaration {name} uses an admitted term"
        if ci matches .thmInfo _ then pending := (name, name) :: pending
  let mut seen : NameSet := {}
  while let (n, root) :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let ci ← constant env n
    ensure (!(ci matches .axiomInfo _) || allowed.contains n)
      s!"edition theorem {root} depends on unapproved axiom {n}"
    for dep in ← dependencies ci do pending := (dep, root) :: pending

def run (args : List String) : IO UInt32 := do
  if let ["capture", policy, input, output] := args then
    let cfg : Policy ← IO.ofExcept <| fromJson? (← PddCore.Archive.loadJson policy)
    let request ← PddCore.Archive.loadJson input
    let paths ← IO.ofExcept <| request.getObjValAs? (List (String × String)) "paths"
    let inherited ← IO.ofExcept <| request.getObjValAs? (List String) "inherited"
    ensure ((paths.map Prod.fst).mergeSort == cfg.foundationModules.mergeSort)
      "expected exactly the registered foundation sources"
    IO.FS.writeFile output ((← audit cfg paths inherited).compress ++ "\n")
    return 0
  if let ["edition", request] := args then
    verifyEdition (← PddCore.Archive.loadJson request)
    return 0
  if let ["state", request] := args then
    verifyState (← PddCore.Archive.loadJson request)
    return 0
  if let "entries" :: owner :: names := args then
    ensure (!names.isEmpty) "entries requires at least one declaration"
    unique "entry" names
    unique "module" [owner]
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := owner.toName}] {} (trustLevel := 0) (loadExts := false)
    for name in names do discard <| checkEntry env {owner.toName} ⟨owner, name⟩
    IO.println s!"verified {names.length} entries in {owner}"
    return 0
  let [first, second] := args
    | throw <| IO.userError "usage: PddSemanticHistory POLICY.json OUTPUT.json | PddSemanticHistory claims POLICY.json"
  let checkingClaims := first == "claims"
  let input := if checkingClaims then second else first
  let cfg : Policy ← IO.ofExcept <| (Json.parse (← IO.FS.readFile input)).bind fromJson?
  if checkingClaims then
    verifyClaimSources cfg
    return 0
  IO.FS.writeFile second ((← audit cfg).compress ++ "\n")
  return 0

end PddCore.SemanticHistory

def main (args : List String) : IO UInt32 := PddCore.SemanticHistory.run args
