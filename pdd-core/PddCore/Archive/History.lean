import PddCore.Archive.Release
import PddCore.HistoryPolicy

namespace PddCore.Archive.History

open Lean System

private abbrev Dict (α : Type) := Std.TreeMap String α
private abbrev Policy := PddCore.SemanticHistory.Policy

private def object := Json.mkObj []

private def getOr (j : Json) (key : String) (fallback : Json) : Json :=
  (j.getObjVal? key).toOption.getD fallback

private def modulePath (name : String) : FilePath :=
  (System.mkFilePath (name.splitOn ".")).addExtension "lean"

private def topName (name : String) : String := (name.splitOn ".").head!

private def distributionName (name : String) : Bool :=
  ["Init", "Std", "Lean", "Lake"].contains (topName name)

private def localModules (p : Policy) : List String := p.modules ++ p.contracts.map (·.module)

private def readPolicy (j : Json) : IO Policy := do
  for (key, value) in ← fields j do
    ensure (["modules", "roots", "contracts", "foundationModules", "historicalModules",
      "statements", "statementSources"].contains key) s!"Unexpected field in history policy: {key}"
    discard <| asArray value
  let p : Policy ← IO.ofExcept <| fromJson? j
  let names := localModules p ++ p.foundationModules ++ p.historicalModules
  for name in names do
    discard <| leanName name
    ensure (!distributionName name) s!"A history cannot replace Lean's distribution module {name}"
  ensure (!p.modules.isEmpty && !p.roots.isEmpty && names.eraseDups.length == names.length)
    "A history requires distinct application, contract, foundation and predecessor modules"
  return p

private structure ModuleInfo where
  owner : Option String
  source : Option String
  imports : List String
  obj : Option String
  setup : Option String

private structure Context where
  root : String
  modules : Dict ModuleInfo
  compiler : Json
  lean : FilePath
  auditor : FilePath
  search : String
  toolchain : String

private def child (cmd : String) (args : Array String) (env : Array (String × Option String)) : IO Unit := do
  let result ← IO.Process.output { cmd, args, env }
  if result.exitCode != 0 then
    throw <| IO.userError s!"{cmd} {args} exited with {result.exitCode}\n{result.stdout}{result.stderr}"

private def lake (args : Array String) : IO Unit := do
  discard <| run ((← IO.getEnv "LAKE").getD "lake") (#["--offline"] ++ args)

private def context (names : List String) (src : Option FilePath := none)
    (boundaries : Option (List String) := none) : IO Context :=
  withArchiveTempDir fun tmp => do
    let input := tmp / "modules.json"
    let output := tmp / "result.json"
    let roots := toJson names.eraseDups.mergeSort
    let request := match boundaries with
      | some stops => Json.mkObj [("roots", roots), ("boundaries", toJson stops)]
      | none => .arr #[roots, toJson (src.map toString)]
    IO.FS.writeBinFile input (jsonBytes request)
    lake #["run", "pdd_core/historyContext", input.toString, output.toString]
    let j ← loadJson output
    let mut modules : Dict ModuleInfo := {}
    for row in ← asArray (← field j "modules") do
      let [name, owner, source, imports, obj, setup] := (← asArray row).toList
        | throw <| IO.userError "Invalid module identity from Lake"
      modules := modules.insert (← asString name) {
        owner := ← IO.ofExcept (fromJson? owner), source := ← IO.ofExcept (fromJson? source),
        imports := ← IO.ofExcept (fromJson? imports), obj := ← IO.ofExcept (fromJson? obj),
        setup := ← IO.ofExcept (fromJson? setup) }
    return {
      modules
      root := ← asString (← field j "root")
      compiler := ← field j "compiler"
      lean := ← asString (← field j "lean")
      auditor := ← asString (← field j "auditor")
      search := ← asString (← field j "search")
      toolchain := ← asString (← field j "toolchain") }

private def lookup (ctx : Context) (name : String) : IO ModuleInfo :=
  IO.ofExcept <| ctx.modules.get? name |>.elim (.error s!"Unknown module {name}") .ok

private def liveBytes (ctx : Context) (name : String) : IO ByteArray := do
  let some path := (← lookup ctx name).source
    | throw <| IO.userError s!"Lake cannot resolve history input {name}"
  IO.FS.readBinFile (← ioPath path)

private inductive OptionKind where | flag | count

private def optionKind (moduleName key : String) : IO OptionKind := do
  if ["autoImplicit", "relaxedAutoImplicit", "warningAsError", "debugAssertions"].contains key then
    return .flag
  if ["maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize"].contains key then
    return .count
  throw <| IO.userError s!"Unsupported Lean option for {moduleName}: {key}"

private def checkedOptions (name : String) (options : Json) : IO Json := do
  for (key, value) in ← fields options do
    let kind ← optionKind name key
    let ok := match kind with
      | .flag => value.getBool?.isOk
      | .count => value.getNat?.isOk
    ensure ok s!"Invalid Lean option for {name}: {key}={value}"
  return options

private def liveOptions (ctx : Context) (name : String) : IO Json := do
  let cfg ← field ctx.compiler name
  ensure (!(← IO.ofExcept (cfg.getObjValAs? Bool "native")))
    s!"Explicit native plugins or dynamic libraries are unsupported for {name}"
  let mut options := object
  for arg in (← IO.ofExcept (cfg.getObjValAs? (List String) "args")) do
    let invalid := s!"Unsupported Lean compiler argument for {name}: {arg}"
    ensure (arg.startsWith "-D") invalid
    let [key, raw] := (arg.drop 2).toString.splitOn "=" | throw <| IO.userError invalid
    let msg := s!"Invalid Lean option for {name}: {arg}"
    let value ← match ← optionKind name key with
      | .flag => match raw with
        | "true" => pure (toJson true)
        | "false" => pure (toJson false)
        | _ => throw (IO.userError msg)
      | .count => match raw.toNat? with
        | some n => pure (toJson n)
        | none => throw (IO.userError msg)
    options := options.setObjVal! key value
  -- Typed module setup options take precedence over command-line defaults.
  for (k, v) in ← fields (← field cfg "options") do options := options.setObjVal! k v
  checkedOptions name options

private structure Member where
  dir : FilePath
  manifest : Json
  policy : Policy
  /-- An old manifest keeps its original digest. The extra sources are
      checked against its original per-declaration commitments. -/
  interfaces : Option FilePath := none
  legacyIndex : Option Json := none

private def interfacePath (name : String) := "interfaces/" ++ name.replace "." "/" ++ ".lean"

private def readMember (dir : FilePath) (j : Json) : IO Member := do
  ensure (Release.isHistory j)
    "A proof-history predecessor must itself be a checked Lean history"
  let policy ← readPolicy (← field j "policy")
  let names := localModules policy
  let frozen := (j.getObjVal? "publicTerms").isOk
  let paths := (names.map fun n => n.replace "." "/" ++ ".lean") ++
    if frozen then policy.foundationModules.map interfacePath else []
  let files ← fields (← field j "files")
  ensure (paths.mergeSort == (files.map Prod.fst).mergeSort) "History source inventory does not match its policy"
  discard <| fields (← field j "foundations")
  for (name, settings) in ← fields (getOr j "leanOptions" object) do
    ensure (names.contains name) s!"Unexpected module in archived Lean options: {name}"
    discard <| checkedOptions name settings
  let interfaces ← if frozen then pure (some dir) else if policy.foundationModules.isEmpty ||
      !(← (dir / "release.json").pathExists) then pure none else do
    let saved := dir.parent.getD "." / "interfaces" / (← Release.releaseDigest dir)
    ensure (← saved.isDir) s!"Missing saved vocabulary for {dir}: {saved}"
    pure (some saved)
  -- Before compiling any supplemental source, authenticate the migration
  -- index against the approved project inputs. Its public hashes come from
  -- a one-time replay checked against the original declaration hashes.
  let legacyIndex ← match interfaces with
    | some base => do
      if frozen then pure none else do
        let pin ← Release.releaseDigest dir
        let cfg ← loadJson "release.config.json"
        let expected ← asString (← field (← field cfg "legacyInterfaces") pin)
        let bytes ← IO.FS.readBinFile (← ioPath (base / "index.json"))
        ensure (digest bytes == expected) s!"Invalid saved interface index for {pin}"
        let index ← readJson bytes
        ensure ((← field index "release") == toJson pin) s!"Mismatched saved interface owner for {pin}"
        let registered := (← fields (← field index "files")).map Prod.fst
        ensure (registered.mergeSort == (policy.foundationModules.map (fun n => n.replace "." "/" ++ ".lean")).mergeSort)
          s!"Mismatched saved interface inventory for {pin}"
        discard <| fields (← field index "publicTerms")
        pure (some index)
    | none => pure none
  return { dir, manifest := j, policy, interfaces, legacyIndex }

private partial def collectFamily (member : Member) (locations : Dict FilePath) (active : List String)
    (seen : Dict Member) (ordered : Array Member) : IO (Dict Member × Array Member) := do
  let mut known := seen
  let mut family := ordered
  let mut available := []
  for (rel, value) in ← fields (← field member.manifest "parents") do
    discard <| portablePath rel
    let pin ← asString value
    ensure (!active.contains pin) "Cyclic proof history"
    let parent ← match known.get? pin with
      | some p => pure p
      | none => do
        let dir := (locations.get? pin).getD (FilePath.mk rel)
        let p ← readMember dir (← Release.verify dir pin)
        let (next, members) ← collectFamily p locations (pin :: active) known family
        known := next.insert pin p
        family := members
        pure p
    available := parent.policy.modules ++ parent.policy.historicalModules ++ available
  let missing := member.policy.historicalModules.filter (!available.contains ·)
  ensure missing.isEmpty s!"Unpinned historical modules: {missing}"
  return (known, family.push member)

private structure SavedInput where
  content : ByteArray
  options : Json

private def stageInputs (src : FilePath) (family : Array Member) : IO (Dict SavedInput) := do
  let mut result : Dict SavedInput := {}
  for member in family do
    let settings := getOr member.manifest "leanOptions" object
    let checksums ← field member.manifest "files"
    for name in localModules member.policy do
      let content ← Release.readSource member.dir (name.replace "." "/" ++ ".lean") checksums
      let options := getOr settings name object
      if let some previous := result.get? name then
        ensure (previous.options == options) s!"Conflicting historical Lean options for {name}"
        ensure (previous.content == content) s!"Conflicting historical versions of {name}"
      else
        result := result.insert name { content, options }
        let dest := src / modulePath name
        IO.FS.createDirAll (← ioPath dest.parent.get!)
        IO.FS.writeBinFile (← ioPath dest) content
  return result

/-- Use a shared name only when every generation still passes its own
    semantic audit. Newer exports contain the union of inherited vocabulary.
    A breaking change therefore needs a fresh module and provider name. -/
private def stageInterfaces (src : FilePath) (family : Array Member) (inputs : Dict SavedInput)
    (external : List String) : IO (Dict SavedInput) := do
  let mut result := inputs
  for m in family do
    let some base := m.interfaces | continue
    for name in m.policy.foundationModules do
      if external.contains name then continue
      ensure (!inputs.contains name) s!"A library cannot shadow historical application module {name}"
      let content ← if base == m.dir then
          Release.readSource base (interfacePath name) (← field m.manifest "files")
        else Release.readSource base (name.replace "." "/" ++ ".lean") (← field m.legacyIndex.get! "files")
      let options := getOr (getOr m.manifest "interfaceOptions" object) name object
      discard <| checkedOptions name options
      let dest := src / modulePath name
      IO.FS.createDirAll (← ioPath dest.parent.get!)
      IO.FS.writeBinFile (← ioPath dest) content
      result := result.insert name { content, options }
  return result

private def checkLive (ctx : Context) (saved : Dict SavedInput) : IO Unit := do
  for (name, input) in saved do
    ensure ((← liveBytes ctx name) == input.content) s!"Current import differs from saved history: {name}"
    ensure ((← liveOptions ctx name) == input.options) s!"Current Lean options differ from saved history: {name}"

private def bundled (standard : FilePath) (name : String) : IO Bool := do
  unless ["Init", "Std", "Lean"].contains (topName name) do return false
  return ← (standard / (modulePath name).withExtension "olean").pathExists

private def checkImports (ctx : Context) (standard : FilePath) (family : Array Member) : IO Unit := do
  let vocabulary := family.toList.flatMap fun m => m.policy.foundationModules
  let providers := family.toList.flatMap fun m => m.policy.contracts.map (·.module)
  for member in family do
    -- Always elaborate and audit the saved sources with ctx.lean. The build
    -- which sealed the manifest can have used an older compatible compiler.
    discard <| asString (← field member.manifest "toolchain")
    let p := member.policy
    let contracts := p.contracts.map (·.module)
    for name in localModules p do
      let allowed := contracts ++ p.foundationModules ++
        (if contracts.contains name then [] else p.modules ++ p.historicalModules)
      for dep in (← lookup ctx name).imports do
        unless allowed.contains dep do
          ensure (← bundled standard dep) s!"History module {name} imports unsupported module {dep}"
    if member.interfaces.isSome then
      for name in p.foundationModules do
        for dep in (← lookup ctx name).imports do
          unless (providers ++ vocabulary).contains dep do
            ensure (← bundled standard dep) s!"Saved vocabulary {name} imports unsupported module {dep}"

/-- A staged namespace can share its first component with a live foundation.
Bring in just the Lake-resolved artifacts for these shared roots. An archived
source always receives its own freshly compiled object. -/
private def stageShared (ctx : Context) (lib : FilePath) (saved : Dict SavedInput)
    (external : List String) : IO Unit := do
  let roots := saved.keys.map topName |>.eraseDups
  for name in external do
    let info ← lookup ctx name
    let some obj := info.obj | throw <| IO.userError s!"Missing Lake artifact for {name}"
    let some setup := info.setup | throw <| IO.userError s!"Missing Lake setup for {name}"
    let artifacts ← field (← loadJson setup) "importArts"
    for (dep, files) in ← fields (artifacts.setObjVal! name (.arr #[toJson obj])) do
      if saved.contains dep || !roots.contains (topName dep) then continue
      let some first := (← asArray files)[0]? | throw <| IO.userError s!"Missing Lake artifact for {dep}"
      let file := FilePath.mk (← asString first)
      let base := lib / modulePath dep
      IO.FS.createDirAll (← ioPath base.parent.get!)
      for ext in ["olean", "olean.server", "olean.private", "ir"] do
        let fromPath ← ioPath (file.withExtension ext)
        let dest ← ioPath (base.withExtension ext)
        if (← fromPath.pathExists) && !(← dest.pathExists) then
          IO.FS.writeBinFile dest (← IO.FS.readBinFile fromPath)

private def compileInputs (ctx : Context) (src lib : FilePath) (saved : Dict SavedInput)
    (env : Array (String × Option String)) : IO Unit := do
  let jobs ← match ← IO.getEnv "PDD_HISTORY_JOBS" with
    | none => pure 3
    | some value => do
      let some n := value.toNat? | throw <| IO.userError "PDD_HISTORY_JOBS must be a positive integer"
      ensure (n > 0) "PDD_HISTORY_JOBS must be a positive integer"
      pure n
  let mut pending := saved.keys
  while !pending.isEmpty do
    let ready ← pending.filterM fun name => do
      return !(← lookup ctx name).imports.any pending.contains
    ensure (!ready.isEmpty) s!"Cyclic imports in history: {pending}"
    let batch := ready.take jobs
    let tasks ← batch.mapM fun name => do
      let input := src / modulePath name
      let obj := lib / (modulePath name).withExtension "olean"
      IO.FS.createDirAll (← ioPath obj.parent.get!)
      let some entry := saved.get? name | throw <| IO.userError s!"Missing saved input {name}"
      let flags := (← fields entry.options).map fun (key, v) => s!"-D{key}={v.compress}"
      IO.asTask (child ctx.lean.toString (#["--trust=0"] ++ flags.toArray ++
        #["-R", src.toString, "-o", obj.toString, input.toString]) env) .dedicated
    let results ← liftM (m := BaseIO) (tasks.mapM IO.wait)
    for result in results do
      match result with
      | .ok () => pure ()
      | .error err => throw err
    pending := pending.filter (!batch.contains ·)

private def termPins (report : Json) (key : String) : IO Json := do
  let terms ← fields (← field report key)
  return Json.mkObj (terms.map fun (n, t) => (n, toJson (digest (jsonBytes t))))

private def checkTerms (member : Member) (report : Json) : IO Unit := do
  let pins := member.legacyIndex.getD member.manifest
  let (key, expected) ← match pins.getObjVal? "publicTerms" with
    | .ok terms => pure ("publicTerms", terms)
    | .error _ => pure ("foundationTerms", ← field member.manifest "foundations")
  let actual ← termPins report key
  for (n, v) in ← fields expected do
    ensure ((actual.getObjVal? n).toOption == some v)
      s!"Archived declaration {n} changed or disappeared. Supply a versioned interface or correspondence proof."
  ensure (actual == expected) "Unexpected declarations in archived dependency closure"

private def captureInterfaces (ctx : Context) (member : Member) (report : Json) : IO Json := do
  let mut files ← field member.manifest "files"
  let mut options := object
  for name in member.policy.foundationModules do
    let data := (← asString (← field (← field report "interfaces") name)).toUTF8
    let path := interfacePath name
    let dest := member.dir / path
    IO.FS.createDirAll (← ioPath dest.parent.get!)
    IO.FS.writeBinFile (← ioPath dest) data
    files := files.setObjVal! path (toJson (digest data))
    let opts ← liveOptions ctx name
    unless opts == object do options := options.setObjVal! name opts
  let mut result := member.manifest.setObjVal! "files" files
  unless options == object do result := result.setObjVal! "interfaceOptions" options
  result := result.setObjVal! "foundations" (← termPins report "foundationTerms")
  return result.setObjVal! "publicTerms" (← termPins report "publicTerms")

private def replay (root : FilePath) (metadata : Json) (parents : Array FilePath)
    (linked capture : Bool) (binding : Option FilePath := none) (linkFamily := true)
    (bindingModules : List String := []) : IO Json := do
  let member ← readMember root metadata
  let mut locations : Dict FilePath := {}
  for path in parents do locations := locations.insert (← Release.releaseDigest path) path
  let (used, family) ← collectFamily member locations [] {} #[]
  for (pin, _) in locations do ensure (used.contains pin) s!"Unexpected predecessor {pin} supplied for history verification"
  withArchiveTempDir fun stage => do
    let src := stage / "src"
    let lib := stage / "lib"
    IO.FS.createDirAll src
    IO.FS.createDirAll lib
    let localInputs ← stageInputs src family
    -- Prepared releases own the live modules of this member. Parents are
    -- rebuilt from their pinned copies, even when absent from the checkout.
    let live := if linkFamily then localInputs else
      localInputs.filter fun name _ => (localModules member.policy).contains name
    let foundations := if capture then member.policy.foundationModules else []
    let saved ← stageInterfaces src family localInputs foundations
    let claims := if capture then member.policy.statementSources.map (·.sourceModule) |>.eraseDups else []
    for name in claims do discard <| leanName name
    let liveBinding := bindingModules.filter (!saved.contains ·)
    let ctx ← context (saved.keys ++ foundations ++ claims ++ liveBinding).eraseDups (some src)
    let standard := (← IO.FS.realPath ctx.lean).parent.get!.parent.get! / "lib" / "lean"
    let mut external := foundations
    for name in claims do
      if distributionName name then
        ensure (← bundled standard name) s!"Unsupported toolchain claim module {name}"
        ensure (← lookup ctx name).owner.isNone s!"Workspace shadows toolchain claim module {name}"
      else external := name :: external
    external := external.eraseDups.mergeSort
    checkImports ctx standard family
    if linked then checkLive ctx live
    lake (#["build", "pdd_core/PddSemanticHistory"] ++ external.toArray)
    -- A partial saved vocabulary must never stand in for a full dependency
    -- of an already-built live module. Keep replay and linking separate.
    let verifyShipping := binding.isSome && member.policy.modules.any (·.startsWith "ReleaseHistory.")
    let shared := if verifyShipping then external else (external ++ liveBinding).eraseDups
    stageShared ctx lib saved shared
    let search := SearchPath.separator.toString.intercalate <|
      [lib.toString, standard.toString] ++ if capture || (binding.isSome && !verifyShipping) then [ctx.search] else []
    let env := #[("LEAN_PATH", some search), ("LEAN_SRC_PATH", none)]
    compileInputs ctx src lib saved env
    let policyPath := stage / "policy.json"
    let report := stage / "audit.json"
    let mut result := metadata
    let mut inherited : List String := []
    for (m, i) in family.toList.zipIdx do
      IO.FS.writeBinFile policyPath (jsonBytes (← field m.manifest "policy"))
      let capturing := capture && i + 1 == family.size
      if capturing && !claims.isEmpty then child ctx.auditor.toString #["claims", policyPath.toString] env
      if capturing && !foundations.isEmpty then
        let paths ← foundations.mapM fun mod => do
          let some source := (← lookup ctx mod).source
            | throw <| IO.userError s!"Missing registered library source {mod}"
          pure (mod, source)
        let request := stage / "interfaces.json"
        IO.FS.writeBinFile request (jsonBytes <| Json.mkObj [("paths", toJson paths), ("inherited", toJson inherited)])
        child ctx.auditor.toString #["capture", policyPath.toString, request.toString, report.toString] env
      else child ctx.auditor.toString #[policyPath.toString, report.toString] env
      let checked ← loadJson report
      if capturing then result ← captureInterfaces ctx member checked
      else
        checkTerms m checked
        inherited := (← IO.ofExcept (checked.getObjValAs? (List String) "foundationDeclarations")) ++ inherited
      IO.FS.removeFile report
    if linked then checkLive (← context live.keys) live
    if let some input := binding then
      let mut linkEnv := env
      if verifyShipping then
        -- Check both the bytes and the kernel interpretation that the
        -- normal candidate build actually imports. Its dependency closure
        -- may contain newer unrelated declarations.
        checkLive (← context localInputs.keys) localInputs
        lake (#["build"] ++ localInputs.keys.toArray.map ("+" ++ ·))
        linkEnv := #[("LEAN_PATH", some ctx.search), ("LEAN_SRC_PATH", none)]
        for m in family do
          IO.FS.writeBinFile policyPath (jsonBytes (← field m.manifest "policy"))
          child ctx.auditor.toString #[policyPath.toString, report.toString] linkEnv
          checkTerms m (← loadJson report)
          IO.FS.removeFile report
        checkLive (← context localInputs.keys) localInputs
      child ctx.lean.toString #["--trust=0", "-DwarningAsError=true", input.toString] linkEnv
    return result

def check (root : FilePath) (metadata : Json) (parents : Array FilePath := #[])
    (linked : Bool := false) (binding : Option FilePath := none) (bindingModules : List String := []) : IO Unit := do
  discard <| replay root metadata parents linked false binding (bindingModules := bindingModules)

/-- Never repair a candidate by overwriting its imports in the verifier. -/
def checkPreviousApplication (root : FilePath) (metadata : Json) : IO Unit := do
  let member ← readMember root metadata
  let ctx ← context member.policy.modules
  let files ← field metadata "files"
  let app ← archiveRealPath "."
  for name in member.policy.modules do
    let info ← lookup ctx name
    let path ← match info.source with
      | some source => do
        let path ← archiveRealPath source
        ensure (info.owner == some ctx.root && app.components.isPrefixOf path.components)
          s!"Expected {name} inside the staged application"
        pure path
      | none => pure (app / modulePath name)
    let bytes ← Release.readSource root (name.replace "." "/" ++ ".lean") files
    ensure ((← path.pathExists) && (← IO.FS.readBinFile (← ioPath path)) == bytes)
      s!"Shipping source {name} differs from its archived predecessor"

private def freezePolicy (archiveRoot : FilePath) (policyJson : Json) (parents : Array FilePath)
    (provenance : Option Json) (stamp : String) : IO (String × String) := do
  let policy ← readPolicy policyJson
  let names := localModules policy
  let ctx ← context names
  for name in policy.modules do
    ensure ((← lookup ctx name).owner == some ctx.root) s!"History module must belong to the application: {name}"
  let mut data := []
  let mut settings := []
  for name in names do
    data := (name.replace "." "/" ++ ".lean", ← liveBytes ctx name) :: data
    let opts ← liveOptions ctx name
    unless opts == object do settings := (name, opts) :: settings
  let mut prev : List (String × Json) := []
  let cwd := (← IO.FS.realPath ".").components
  for path in parents do
    let full := (← IO.FS.realPath path).components
    ensure (cwd.isPrefixOf full) s!"Predecessor {path} must be within the project"
    let rel ← portablePath (String.intercalate "/" (full.drop cwd.length))
    ensure (!(prev.map Prod.fst).contains rel) s!"Duplicate predecessor: {rel}"
    prev := (rel, toJson (← Release.releaseDigest path)) :: prev
  let mut manifest := Json.mkObj [
    ("version", toJson 3), ("kind", toJson "lean-history"),
    ("toolchain", toJson ctx.toolchain), ("policy", policyJson), ("parents", Json.mkObj prev),
    ("foundations", object), ("files", Json.mkObj (data.map fun (k, v) => (k, toJson (digest v))))]
  unless settings.isEmpty do manifest := manifest.setObjVal! "leanOptions" (Json.mkObj settings)
  let (checked, extra) ← withArchiveTempDir fun src => do
    for (name, bytes) in data do
      let dest := src / name
      IO.FS.createDirAll (← ioPath dest.parent.get!)
      IO.FS.writeBinFile (← ioPath dest) bytes
    let checked ← replay src manifest parents true true (linkFamily := provenance.isNone)
    unless policy.foundationModules.isEmpty do
      -- Do not publish a slice that still relies on a live module or that
      -- elaborates the application to a different meaning in isolation.
      discard <| replay src checked parents false false
    let extra ← policy.foundationModules.mapM fun name => do
      let path := interfacePath name
      pure (path, ← Release.readSource src path (← field checked "files"))
    return (checked, extra)
  let checked := match provenance with
    | some inputs => checked.setObjVal! "provenance" inputs
    | none => checked
  let finalManifest := checked.setObjVal! "archivedAt" (toJson stamp)
  let bytes := jsonBytes finalManifest
  let pin := digest bytes
  let revision ← Release.manifestRevision finalManifest pin
  discard <| Release.publish (archiveRoot / revision) revision (("release.json", bytes) :: (data ++ extra))
  return (revision, pin)

def freeze (archiveRoot policyPath : FilePath) (parents : Array FilePath := #[]) : IO (String × String) := do
  let now : Std.Time.DateTime .UTC ← Std.Time.DateTime.now
  freezePolicy archiveRoot (← loadJson policyPath) parents none
    (Std.Time.Formats.leanDateTime24HourNoNanos.format now ++ "Z")

/-- Capture an isolated, fixed checkout. Resolve application imports through
    Lake and keep the ordinary checked source inventory as the archive format. -/
def capturePrepared (archiveRoot : FilePath) (registration : Json) (parents : Array FilePath)
    (provenance : Json) (stamp : String) : IO (String × String) := do
  ensure (!(registration.getObjVal? "modules").isOk) "prepared histories discover their application modules"
  let mut parentModules : List String := []
  for dir in parents do
    let member ← readMember dir (← Release.verify dir (← Release.releaseDigest dir))
    parentModules := member.policy.modules ++ member.policy.historicalModules ++ parentModules
  let policy : Policy ← IO.ofExcept <| fromJson? (registration.setObjVal! "modules" (.arr #[]))
  let fixed := policy.foundationModules ++ policy.contracts.map (·.module)
  let roots := policy.roots ++ policy.statements
  for entry in roots do
    discard <| leanName entry.module
    discard <| leanName entry.name
  let entries := roots.map (·.module)
  let ctx ← context entries none (some (fixed ++ parentModules))
  let mut locals := []
  for (name, info) in ctx.modules do
    if fixed.contains name || parentModules.contains name then continue
    ensure (info.owner == some ctx.root) s!"Unregistered external dependency in prepared history: {name}"
    locals := name :: locals
  let policyJson := (registration.setObjVal! "modules" (toJson locals.mergeSort)).setObjVal!
    "historicalModules" (toJson (parentModules ++ policy.historicalModules).eraseDups.mergeSort)
  freezePolicy archiveRoot policyJson parents (some provenance) stamp

end PddCore.Archive.History
