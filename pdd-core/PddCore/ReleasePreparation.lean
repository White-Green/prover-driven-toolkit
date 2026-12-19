import PddCore.ReleasePreparation.Edition
import PddCore.ReleasePreparation.DeploymentRecord
import PddCore.ReleasePreparation.References
import PddCore.Archive.History
import PddCore.Archive.UpdateBuild
import PddCore.StateHistory

namespace PddCore.ReleasePreparation
open System Lean Archive StateHistory

private abbrev Revision := Archive.Update.Revision

private def archivePath (r : Revision) : FilePath := FilePath.mk "releases" / r.release

private def archivedModules (manifest : Json) : IO (List String) := do
  let policy ← field manifest "policy"
  let own : List String ← IO.ofExcept <| policy.getObjValAs? (List String) "modules"
  return own ++ (policy.getObjValAs? (List String) "historicalModules").toOption.getD []

private def verified (app : FilePath) (r : Revision) : IO Json := do
  identifier (r.release.replace "-" "_")
  checkSha r.sha256
  Release.verify (app / archivePath r) r.sha256 r.release

private def lockPath := "release.lock"

/-- A missing or malformed edition in an existing release must not select
    either the original templates or the unversioned verification path.
    Local verification does not require the historical Git objects. -/
private def lockedEdition (cfg : Config) (lock : Json) : IO (Option String) := do
  let kind ← asString (← field lock "kind")
  if kind == "adoption" then
    ensure (!(lock.getObjVal? "edition").isOk) "An adoption lock cannot select a prepared edition"
    return none
  ensure (kind == "prepared") "Unknown release lock format"
  let base ← asString (← field lock "base")
  let spec ← asString (← field lock "specCommit")
  ensure ([40, 64].contains base.length && base.length == spec.length &&
    [base, spec].all (fun id => id == id.toLower && id.toList.all Char.isHexDigit))
    "Expected full base and specification commit IDs in release.lock"
  let expected := cfg.edition.map fun _ => Edition.id base spec
  ensure ((lock.getObjVal? "edition").toOption == some (toJson expected))
    "release.lock edition does not match the release configuration and pinned commits"
  return expected

private def getPrevious (app : FilePath) (cfg : Config) (head : Head) : IO (List Revision) := do
  if ← (app / lockPath).pathExists then
    let lock ← loadJson (app / lockPath)
    ensure ((← field lock "state") == toJson head) "Base release.lock refers to another surface state"
    let prev : Revision ← IO.ofExcept <| lock.getObjValAs? Revision "archive"
    return [prev]
  return cfg.parents

private def lake (app : FilePath) (args : Array String) : IO Unit := do
  discard <| Archive.run ((← IO.getEnv "LAKE").getD "lake") (#["--offline"] ++ args) app

private def generate (app : FilePath) (cfg : Config) (checkOnly := false) : IO (List String) := do
  if let some tool := cfg.projectTool then
    discard <| leanName tool
    lake app (#["exe", tool, "generate"] ++ (if checkOnly then #["--check"] else #[]))
    let inventory := app / ".lake" / "pdd-release-generated.json"
    lake app #["exe", tool, "generated-inputs", inventory.toString]
    let paths : List String ← IO.ofExcept <| fromJson? (← loadJson inventory)
    Update.checkMemberPaths paths
    return paths
  return []

private def findArchive (repo : FilePath) (head : String) (info : Json) : IO (Option (String × String)) := do
  for e in ← Commit.files repo head do
    if let ["releases", name, "release.json"] := e.path.splitOn "/" then
      if !name.startsWith "v" then continue
      let bytes ← Commit.blob repo e.oid
      let j ← readJson bytes
      if (j.getObjVal? "provenance").toOption == some info then
        return some (← asString (← field j "archivedAt"), digest bytes)
  return none

private def approvedId (entries : List Commit.Entry) : Json :=
  Json.mkObj (entries.map (fun e => (e.path, toJson e.oid)))

private def checkBinding (app temp : FilePath) (cfg : Config) (old : Entry)
    (saved : Option (Revision × Json × List Revision) := none) : IO Unit := do
  let b := cfg.binding
  let previous ← match cfg.rollover, saved with
    | none, _ => pure none
    | some r, none => pure (some r.bootstrap)
    | some _, some (_, manifest, _) => do
      let provenance ← field manifest "provenance"
      some <$> IO.ofExcept (provenance.getObjValAs? Entry "shippedDriver")
  let savedEpoch ← match cfg.rollover.bind (·.continuity), saved with
    | some c, none => pure (some c.bootstrap)
    | some _, some (_, manifest, _) => do
      let provenance ← field manifest "provenance"
      some <$> IO.ofExcept (provenance.getObjValAs? Entry "shippedEpoch")
    | none, _ => pure none
  let savedStorage ← match cfg.rollover.bind (·.storage), saved with
    | some _, some (_, manifest, _) => do
      let provenance ← field manifest "provenance"
      some <$> IO.ofExcept (provenance.getObjValAs? Entry "shippedStorage")
    | _, _ => pure none
  let rolling := (continuityRoots cfg ++ savedEpoch.toList ++ savedStorage.toList).map (·.module) ++
    (if savedStorage.isSome then cfg.rollover.toList.map (·.module) else []) ++
    cfg.rollover.toList.flatMap fun r => [r.incoming.module, r.outgoing.module]
  let mods := (["PddCore.Trust", old.module, b.target.module, b.world.module, b.proof.module, b.semantics.module, b.program.module,
    cfg.relationModule] ++ b.drivers.map (·.module) ++ rolling ++ previous.toList.map (·.module)).eraseDups
  lake app (#["build"] ++ mods.toArray)
  let file := temp / "CheckSurfaceMigration.lean"
  IO.FS.writeFile file (bindingSource cfg old previous savedEpoch savedStorage)
  match saved with
  | none => lake app #["env", "lean", "--trust=0", "-DwarningAsError=true", file.toString]
  | some (archive, manifest, parents) =>
    inDirectory app <| History.check (archivePath archive) manifest
      (parents.map archivePath).toArray (binding := some file) (bindingModules := mods)

private def readRoute (path : List Node) (cfg : Config) : IO String := do
  let src :: edges := path | throw <| IO.userError "Empty state migration path"
  return relationText cfg.relationModule src edges

/-- The first adoption refers to an existing release without changing its bytes. -/
def adopt (repo : FilePath) (write : Bool) : IO Unit := do
  let cfg ← ReleasePreparation.readConfig repo
  let nodes ← readChain repo
  let initial := nodes.head!
  let origin : StateHistory.Origin ← IO.ofExcept <| fromJson? (← loadJson (repo / nodeDir initial.node / "origin.json"))
  let archive : Revision := ⟨(FilePath.mk origin.release).fileName.getD "", origin.sha256⟩
  ensure (origin.release == "releases/" ++ archive.release) "Expected an adoption origin in releases/"
  discard <| verified repo archive
  let lock := Json.mkObj [("version", toJson 1), ("kind", "adoption"), ("archive", toJson archive),
    ("sourceState", toJson initial.head), ("state", toJson nodes.getLast!.head), ("source", toJson cfg.binding.source)]
  let sources := [(leanPath cfg.relationModule, (← readRoute nodes cfg).toUTF8), (lockPath, jsonBytes lock)]
  for (name, bytes) in sources do
    if write && !(← (repo / name).pathExists) then Commit.put repo name bytes
    ensure ((← IO.FS.readBinFile (← checkedPath repo name)) == bytes) s!"Adoption mismatch: {name}"
  Edition.checkAdoptedExecutables repo cfg archive
  withArchiveTempDir fun temp => checkBinding repo temp cfg cfg.binding.source

private def archiveMembers (app : FilePath) (archive : Revision) : IO (List String) := do
  let metadata ← verified app archive
  let paths := "release.json" :: (← fields (← field metadata "files")).map Prod.fst
  return paths.map (fun p => "releases/" ++ archive.release ++ "/" ++ p)

private def collectChanges (app : FilePath) (archive : Revision) (cfg : Config) (aliasPath : String) :
    IO (List (String × FilePath)) := do
  let archiveFiles ← archiveMembers app archive
  let generated := [lockPath, leanPath cfg.relationModule, aliasPath]
  return (archiveFiles ++ generated).map (fun p => (p, app / p))

private def facadeSource (root : FilePath) (mod : String) (nodes : List Node) (archive : Revision) :
    IO String := do
  let (refs, source) ← archiveReferences root mod nodes archive
  ensure (refs.any (·.sha256 == archive.sha256))
    "The previous release does not provide an archived execution model and storage contract"
  return source

private def checkLocal (repo tmp : FilePath) (restored : Option (FilePath × String) := none) : IO Unit := do
  if let some (manifest, pin) := restored then
    Update.verifyRestored repo manifest pin
  let lock ← loadJson (← checkedPath repo lockPath)
  if (← field lock "kind") == "adoption" then adopt repo false
  else
    let raw ← ReleasePreparation.readConfig repo
    let edition ← lockedEdition raw lock
    let cfg ← Edition.resolve raw edition
    let archive : Revision ← IO.ofExcept <| lock.getObjValAs? Revision "archive"
    let archiveManifest ← verified repo archive
    ensure ((lock.getObjVal? "archiveRefs").toOption == cfg.archiveRefs?.map toJson &&
        (lock.getObjVal? "currentRefs").toOption == cfg.currentRefs?.map toJson)
      "release.lock references do not match the protected release configuration"
    discard <| verifiedHistory repo
    let provenance ← field archiveManifest "provenance"
    ensure ((← field provenance "commit") == (← field lock "base"))
      "release.lock base does not match the archived release commit"
    let source : Entry ← IO.ofExcept <| (← field provenance "binding").getObjValAs? Entry "target"
    let fromHead : Head ← IO.ofExcept <| provenance.getObjValAs? Head "state"
    let nodes ← readChain repo
    if let some mod := cfg.archiveRefs? then
      discard <| verifiedCurrentRefs repo
      let generated ← facadeSource repo mod nodes archive
      let file ← checkedPath repo (leanPath mod)
      ensure ((← IO.FS.readBinFile (← ioPath file)) == generated.toUTF8)
        "Generated archive facade does not match pinned releases and approved states"
    let path ← migrationPath nodes fromHead
    ensure ((← field lock "source") == toJson source && (← field lock "sourceState") == toJson fromHead &&
      (← field lock "path") == toJson (path.map Node.head) && (← field lock "state") == toJson nodes.getLast!.head)
      "Release lock does not bind the archived representation and state path"
    ensure ((← IO.FS.readBinFile (← checkedPath repo (leanPath cfg.relationModule))) == (← readRoute path cfg).toUTF8)
      "Generated release relation does not match the archived and approved states"
    let parents : List Revision ← IO.ofExcept <| provenance.getObjValAs? (List Revision) "parents"
    -- A restored build already runs in an isolated Lake graph with its own
    -- pinned package overrides. Only a developer checkout needs staging.
    let app ← if restored.isSome then pure repo else do
      let app := tmp / "app"
      stageWorkingApplication repo app
      stageDependencies repo tmp raw
      pure app
    inDirectory app do
      discard <| StateHistory.run ["check"]
      if let some id := edition then
        History.checkPreviousApplication (archivePath archive) archiveManifest
        Edition.checkExecutables app raw id (← archivedModules archiveManifest)
      checkBinding app tmp cfg source (some (archive, archiveManifest, parents))

private def execute (repo stage : FilePath) (base approved : String) (existing checkProof : Bool)
    (reuse : Option String) : IO (Option String × String) := do
  let app := stage / "app"
  Commit.materialize repo app base
  let raw ← ReleasePreparation.readConfig app
  let previousEdition ← if ← (app / lockPath).pathExists then do
      lockedEdition raw (← loadJson (app / lockPath))
    else pure none
  let origin := previousEdition.isNone && raw.edition.isSome
  let cfg ← Edition.resolve raw (if origin then some (Edition.originId base) else previousEdition)
  stageDependencies repo stage cfg
  let oldHead ← readHead app
  let oldStateConfig ← StateHistory.readConfig app
  let oldNodes ← readChain app
  let parents ← getPrevious app cfg oldHead
  for p in parents do discard <| verified app p
  let previousTree ← Commit.files repo base
  let approvedTree ← Commit.files repo approved
  let buildInputs ← approvedBuildInputs repo previousTree approvedTree
  let baseFiles ← approvedEntries cfg previousTree
  let specFiles := (← approvedEntries cfg approvedTree) ++ buildInputs.filter (!selected cfg ·.path)
  let oldSpec := digest (jsonBytes (approvedId baseFiles))
  let newSpec := digest (jsonBytes (approvedId specFiles))
  let repository := ((← Commit.git repo #["rev-list", "--max-parents=0", base]).splitOn "\n").map
    (fun line => line.trimAscii.toString) |>.filter (!·.isEmpty) |>.mergeSort
  let info := Json.mkObj [("commit", toJson base), ("specInputs", toJson oldSpec),
    ("repositoryRoots", toJson repository),
    ("state", toJson oldHead), ("binding", toJson cfg.binding), ("shippedDriver", toJson (cfg.rollover.map (·.outgoing))),
    ("shippedEpoch", toJson ((cfg.rollover.bind (·.continuity)).map (·.epoch))),
    ("dependencies", toJson cfg.dependencies),
    ("configuration", toJson (← fileDigest (app / configPath))), ("parents", toJson parents)]
  let info := (cfg.rollover.bind (·.storage)).elim info fun storage =>
    info.setObjVal! "shippedStorage" (toJson storage)
  let info := (cfg.rollover.bind (·.service)).elim info fun service =>
    info.setObjVal! "shippedService" (toJson service)
  let info := (cfg.rollover.bind fun r => r.storage.bind fun _ => r.continuity).elim info fun c =>
    info.setObjVal! "shippedEpochParameters" (toJson c.parameters)
  let known ← findArchive repo (← Commit.resolve repo (reuse.getD "HEAD")) info
  let stamp ← match known with
    | some (stamp, _) => pure stamp
    | none =>
      ensure (!existing && reuse.isNone) "No matching archive from the selected base commit and dependencies"
      let now : Std.Time.DateTime .UTC ← Std.Time.DateTime.now
      pure (Std.Time.Formats.leanDateTime24HourNoNanos.format now ++ "Z")
  let oldGenerated ← generate app cfg (checkOnly := true)
  if previousEdition.isNone && (← (app / lockPath).pathExists) then
    let lock ← loadJson (app / lockPath)
    if (lock.getObjVal? "kind").toOption == some (.str "adoption") then
      let adopted ← IO.ofExcept (lock.getObjValAs? Revision "archive")
      Edition.checkAdoptedExecutables app raw adopted
  -- Freeze the original before installing the approved mutable Spec and
  -- Generated paths. The verifier and shipping checkout import the same files.
  let originFiles ← if origin then
      Edition.materialize app raw (Edition.originId base) oldNodes.getLast! (origin := true)
    else pure []
  let policy ← historyRegistration cfg
  let (name, pin) ← inDirectory app <|
    History.capturePrepared "releases" policy (parents.map archivePath).toArray info stamp
  ensure (known.all (·.2 == pin)) "Reconstructed archive differs from the previously prepared release"
  let archive : Revision := ⟨name, pin⟩
  let pins ← historyPins app archive
  -- A new dependency tree must not reuse the old checkout's Lake cache,
  -- path dependencies or native packages. Only frozen inputs cross over.
  let app ← if buildInputs.isEmpty then pure app else do
    let nextApp := stage / ".candidate" / "app"
    Commit.materialize repo nextApp base
    for p in originFiles ++ (← archiveMembers app archive) do
      Commit.put nextApp p (← IO.FS.readBinFile (← checkedPath app p))
    pure nextApp
  copyApproved repo app baseFiles specFiles
  let raw ← ReleasePreparation.readConfig app
  unless buildInputs.isEmpty do stageDependencies repo (stage / ".candidate") raw
  let stateConfig ← StateHistory.readConfig app
  ensure (stateConfig.extendsBindings oldStateConfig) "Approved state configuration detached a registered specification binding"
  let nodes ← readChain app
  let path ← migrationPath nodes oldHead
  ensure (oldNodes.map Node.head == (nodes.take oldNodes.length).map Node.head)
    "Approved specification rewrites a previously released state"
  let current := nodes.getLast!
  let aliasPath := leanPath stateConfig.currentModule
  Commit.put app aliasPath (aliasSource stateConfig current).toUTF8
  let newGenerated ← generate app raw
  let removedGenerated := oldGenerated.filter (fun p => !newGenerated.contains p && !selected raw p)
  for p in removedGenerated do
    let file ← checkedPath app p
    if ← file.pathExists then IO.FS.removeFile file
  let next := raw.edition.map fun _ => Edition.id base approved
  let candidate ← Edition.resolve raw next
  let archiveSource ← candidate.archiveRefs?.mapM fun mod => facadeSource app mod nodes archive
  let editionFiles ← match next with
    | none => pure []
    | some id =>
      Edition.materialize app raw id current previousEdition (some archive)
        (cfg.rollover.map (·.outgoing)) (shippedEpoch := (cfg.rollover.bind (·.continuity)).map (·.epoch))
        (shippedStorage := cfg.rollover.bind (·.storage)) (archiveSource := archiveSource)
  Commit.put app (leanPath candidate.relationModule) (← readRoute path candidate).toUTF8
  let lock := Json.mkObj [("version", toJson 1), ("kind", "prepared"), ("base", toJson base),
    ("repositoryRoots", toJson repository),
    ("dependencies", toJson raw.dependencies), ("buildInputs", approvedId buildInputs),
    ("specCommit", toJson approved), ("oldSpec", toJson oldSpec), ("spec", toJson newSpec),
    ("archive", toJson archive), ("historyPins", pins),
    ("sourceState", toJson oldHead), ("state", toJson current.head),
    ("path", toJson (path.map Node.head)), ("source", toJson cfg.binding.target), ("edition", toJson next)]
  let lock := candidate.archiveRefs?.elim lock fun mod => lock.setObjVal! "archiveRefs" (toJson mod)
  let lock := candidate.currentRefs?.elim lock fun refs => lock.setObjVal! "currentRefs" (toJson refs)
  Commit.put app lockPath (jsonBytes lock)
  if candidate.currentRefs?.isSome then discard <| verifiedCurrentRefs app
  let additions ← collectChanges app archive candidate aliasPath
  let regenerated := (newGenerated.filter (fun p => p != aliasPath && !selected raw p)).map
    (fun (p : String) => (p, app / p))
  let editions := (originFiles ++ editionFiles).map (fun (p : String) => (p, app / p))
  let targets := Std.HashSet.ofList (specFiles.map (·.path))
  let removes := (baseFiles.filter (fun e => !targets.contains e.path)).map (·.path) ++
    removedGenerated
  if existing then
    let candidateCommit ← Commit.resolve repo "HEAD"
    discard <| Commit.git repo #["merge-base", "--is-ancestor", base, candidateCommit]
    let expected ← prepareTree repo stage base (additions ++ regenerated ++ editions) removes specFiles
    let changed ← Commit.git repo #["diff", "--no-renames", "--name-only", "-z", expected, candidateCommit, "--"]
    let scope := next.map (fun id => id.replace "." "/" ++ "/") |>.getD ""
    let editable := raw.editableModules.map (fun m => scope ++ m.replace "." "/")
    let entries := Std.TreeMap.ofList ((← Commit.files repo candidateCommit).map (fun e => (e.path, e)))
    for p in (changed.splitOn "\x00").filter (!·.isEmpty) do
      let allowed := editable.any (fun root => p == root ++ ".lean" || p.startsWith (root ++ "/"))
      ensure (allowed && p.endsWith ".lean") s!"Candidate changed a prepared input outside its implementation and proofs: {p}"
      if let some e := entries.get? p then
        ensure (e.mode == "100644") s!"Expected a regular Lean source at {p}"
        Commit.put app p (← Commit.blob repo e.oid)
      else IO.FS.removeFile (← checkedPath app p)
    if checkProof then
      inDirectory app do
        discard <| StateHistory.run ["check"]
        let manifest ← verified app archive
        if let some id := next then
          History.checkPreviousApplication (archivePath archive) manifest
          Edition.checkExecutables app raw id (← archivedModules manifest)
        checkBinding app stage candidate cfg.binding.target (some (archive, manifest, parents))
      return (none, s!"Verified release {name}, {oldHead.node} → {current.node}")
    return (none, s!"Reused prepared release {name}, {oldHead.node} → {current.node}")
  else
    let prepared ← prepareCommit repo stage base (additions ++ regenerated ++ editions) removes specFiles
    return (some prepared, s!"Prepared {prepared}, archive {name}, {oldHead.node} → {current.node}")

def run (args : List String) : IO UInt32 := do
  let repo ← archiveRealPath (← IO.currentDir)
  match args with
  | ["pin-dependency", path] => IO.println (← contentPin (← archiveRealPath path))
  | ["adopt"] => adopt repo true
  | ["check-adoption"] => adopt repo false
  | ["check-local"] => withWorkspace repo (fun tmp => checkLocal repo tmp)
  | ["check-restored", manifest, pin] =>
    withWorkspace repo (fun tmp => checkLocal repo tmp (some (manifest, pin)))
  | cmd :: rest => do
    if ["record-build", "check-environment"].contains cmd then
      DeploymentRecord.run repo cmd rest
      return 0
    ensure (["prepare", "check"].contains cmd) "Expected release prepare, check, or adopt"
    Commit.requireCompleteHistory repo
    let opts ← Args.parse [("--base", 1), ("--spec", 1), ("--reuse", 1)] rest
    ensure opts.positional.isEmpty "Unexpected release argument"
    let base ← Commit.resolve repo (← opts.required "--base")
    let spec ← Commit.resolve repo (← opts.required "--spec")
    let checking := cmd == "check"
    if !checking && (← Commit.resolve repo "HEAD") != base then
      let previous ← readJson (← Commit.blob repo ("HEAD:" ++ lockPath))
      ensure ((previous.getObjVal? "base").toOption == some (.str base) &&
        (previous.getObjVal? "specCommit").toOption == some (.str spec)) "Prepare must start from the selected release base"
    let verifyOnly := checking || (← Commit.resolve repo "HEAD") != base
    let reuse ← opts.optional "--reuse"
    let (prepared, message) ← withWorkspace repo fun stage => execute repo stage base spec verifyOnly checking reuse
    if let some commit := prepared then
      ensure ((← Commit.resolve repo "HEAD") == base) "Working branch moved during release preparation"
      discard <| Commit.git repo #["merge", "--ff-only", "--no-edit", "--no-overwrite-ignore", commit]
    IO.println message
  | [] => throw <| IO.userError "Expected a release subcommand"
  return 0

end PddCore.ReleasePreparation
