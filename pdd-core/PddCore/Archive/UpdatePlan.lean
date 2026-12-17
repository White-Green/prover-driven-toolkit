import PddCore.Archive.Release
import PddCore.Archive.UnicodePath

open Lean System
namespace PddCore.Archive.Update

structure Revision where
  release : String
  sha256 : String
deriving FromJson, ToJson, BEq

structure Binding where
  «module» : String
  interface : String
  program : String
  proof : String
  checked : String
  mainModule : String
  target : String
deriving FromJson

structure Plan where
  before : Revision
  intermediate : List Revision
  after : String
  environment : String
  binding : Binding
  projectTool : Option String := none
  runtimeEnv : List String := []
  companions : Json := Json.mkObj []
deriving FromJson

structure Target where
  baseline : Revision
  environment : String
  args : List String
  env : Json := Json.mkObj []
deriving FromJson

def keys (j : Json) (required : List String) (optional : List String := []) : IO Unit := do
  let actual := (← fields j).map Prod.fst
  ensure (required.all actual.contains && actual.all (required ++ optional).contains)
    s!"Expected fields {required}, optional {optional}"

private def identifier (s : String) : IO Unit :=
  ensure (s.toList.head?.any Char.isAlphanum && s.toList.all (fun c => c.isAlphanum || "_.:/@+-".contains c))
    s!"Invalid release or environment identifier: {s}"

def distinct (names : List String) : Bool := names.eraseDups.length == names.length

def stringFields (j : Json) : IO (List (String × String)) := do
  (← fields j).mapM fun (key, v) => return (key, ← asString v)

def checkedPath (value : String) : IO String := do
  let _ ← portablePath value
  for part in value.splitOn "/" do
    let stem := ((part.splitOn ".").head!).trimAsciiEnd.toString.toUpper
    let devices := ["CON", "PRN", "AUX", "NUL", "CONIN$", "CONOUT$"] ++
      (["COM", "LPT"].flatMap fun p => ["1","2","3","4","5","6","7","8","9","¹","²","³"].map (p ++ ·))
    ensure (!devices.contains stem && !part.endsWith " " && !part.endsWith "." &&
      part.toList.all (fun c => c.toNat ≥ 32 && !"<>\"|?*".contains c)) s!"Nonportable archive member: {value}"
  return value

/-- Validate the entire inventory before creating any files on a host filesystem. -/
def checkMemberPaths (paths : List String) : IO Unit := do
  let mut files : Std.TreeSet.Raw String := {}
  let mut dirs : Std.TreeSet.Raw String := {}
  for path in paths do
    let key := pathFold (← checkedPath path)
    ensure (!files.contains key && !dirs.contains key) s!"Archive path collision: {path}"
    files := files.insert key
    let mut dir := ""
    for part in (key.splitOn "/").dropLast do
      dir := if dir.isEmpty then part else dir ++ "/" ++ part
      ensure (!files.contains dir) s!"Archive file used as a directory: {path}"
      dirs := dirs.insert dir

-- Derived decoders treat missing fields as JSON null. The archive format
-- gives absent optional collections a different meaning from explicit null.
private def defaultField (j : Json) (key : String) (fallback : Json) :=
  if (j.getObjVal? key).isOk then j else j.setObjVal! key fallback

def readPlan (raw : Json) : IO Plan := do
  keys raw ["before", "intermediate", "after", "environment", "binding"] ["runtimeEnv", "projectTool", "companions"]
  let plan : Plan ← IO.ofExcept <| fromJson? (defaultField (defaultField raw "runtimeEnv" (.arr #[])) "companions" (Json.mkObj []))
  let binding ← field raw "binding"
  keys binding ["module", "interface", "program", "proof", "checked", "mainModule", "target"]
  for (_, name) in ← stringFields binding do discard <| leanName name
  ensure (!plan.binding.target.contains '.') "Expected a root-package executable"
  if let .ok v := raw.getObjVal? "projectTool" then
    let name ← asString v
    discard <| leanName name
    ensure (!name.contains '.') "Expected a root-package verification tool"
  for ref in (← asArray (← field raw "intermediate")).push (← field raw "before") do
    keys ref ["release", "sha256"]
  let history := plan.before :: plan.intermediate
  for ref in history do
    identifier ref.release
    checkSha ref.sha256
  identifier plan.after
  identifier plan.environment
  ensure (distinct (plan.after :: history.map (·.release)) && distinct (history.map (·.sha256))) "Repeated release identity"
  ensure (distinct plan.runtimeEnv) "Repeated runtime environment key"
  for key in plan.runtimeEnv do
    let suffix := (key.drop 4).toString.toList
    ensure (key.startsWith "PDD_" && suffix.head?.any Char.isUpper &&
      suffix.all (fun c => c.isUpper || c.isDigit || c == '_')) "Invalid runtime environment key"
  let companions ← stringFields plan.companions
  ensure (distinct (companions.map fun (s,_) => pathFold s)) "Duplicate native companion"
  for (name, pin) in companions do
    discard <| checkedPath name
    ensure (!name.contains '/') "Native companions must use file names"
    checkSha pin
  return plan

def readTarget (raw : Json) (plan : Plan) : IO Target := do
  keys raw ["baseline", "environment", "args"] ["env"]
  keys (← field raw "baseline") ["release", "sha256"]
  let target : Target ← IO.ofExcept <| fromJson? (defaultField raw "env" (Json.mkObj []))
  ensure (target.baseline == plan.before) "Target baseline does not match certified history"
  ensure (target.environment == plan.environment) "Target environment contract mismatch"
  let env ← stringFields target.env
  ensure ((env.map Prod.fst).mergeSort == plan.runtimeEnv.mergeSort) "Target environment keys do not match plan"
  ensure ((target.args ++ env.map Prod.snd).all (fun s => !s.contains '\x00')) "Unexpected NUL in runner configuration"
  return target

def mainSource (b : Binding) : String :=
  s!"import {b.module}\n\ndef main (args : List String) : IO UInt32 :=\n  PddEvolution.CheckedUpdate.run {b.checked} args\n"

def identityTerm (p : Plan) : String :=
  let ref := fun (r : Revision) => s!"⟨\"{r.release}\", \"{r.sha256}\"⟩"
  let middle := String.intercalate ", " (p.intermediate.map ref)
  s!"⟨{ref p.before}, [{middle}], \"{p.after}\", \"{p.environment}\"⟩"

def identitySource (mod : String) (p : Plan) : String :=
  s!"import PddEvolution.Release\n\nnamespace {mod}\n\ndef identity : PddEvolution.UpdateIdentity :=\n  {identityTerm p}\n\nend {mod}\n"

def bindingSource (p : Plan) : String :=
  let b := p.binding
  let identity := identityTerm p
  s!"import {b.mainModule}\n\nnamespace PddArchiveGate\n" ++
    s!"def certified : PddEvolution.CheckedUpdate {b.interface} := ⟨{b.program}, {b.proof}⟩\n" ++
    s!"theorem identity : {b.interface}.identity = {identity} := rfl\n" ++
    s!"theorem bound : {b.checked} = certified := rfl\n" ++
    s!"theorem obligations : {b.interface}.Obligations {b.program} := certified.certificate\n" ++
    s!"theorem runner : main = {b.interface}.execute {b.program} := rfl\nend PddArchiveGate\n"

def requireBuildSource (sourceMeta : Json) : IO Unit :=
  ensure (sourceMeta.getObjValD "version" == toJson 1) "A native update needs a build-source workspace as its destination"

def getParents (sourceMeta : Json) : IO (List (String × String)) :=
  stringFields ((sourceMeta.getObjVal? "parents").toOption.getD (Json.mkObj []))

/-- Both a source tree and its sealed delivery must satisfy this same update plan. -/
def verifyProvenance (read : String → IO ByteArray) (sourceMeta : Json) (previous : List (String × Json))
    (raw : Json) (plan : Plan) (compiler : Json) : IO Unit := do
  requireBuildSource sourceMeta
  ensure ((← field sourceMeta "release") == .str plan.after) "Unexpected destination source revision"
  ensure ((← field sourceMeta "toolchain") == (← field compiler "toolchain")) "Source release toolchain mismatch"
  let entries : List String ← IO.ofExcept (fromJson? (← field sourceMeta "entries"))
  ensure (entries.contains (plan.binding.module ++ ":" ++ plan.binding.checked)) "Missing certified program in destination entries"
  let root := "packages/" ++ (← asString (← field sourceMeta "root")) ++ "/"
  let candidates := (← fields (← field sourceMeta "files")).filter (fun (n,_) => n.startsWith root && n.endsWith ".json")
  let found ← candidates.anyM fun (n,_) => do
    let data ← read n
    try return (← readJson data) == raw catch _ => return false
  ensure found "Update plan is absent from the destination source release"
  let refs := plan.before :: plan.intermediate
  let registered := (← getParents sourceMeta).map Prod.snd
  let required := (registered ++ refs.map (·.sha256)).eraseDups.mergeSort
  ensure ((previous.map Prod.fst).mergeSort == required) "Incomplete or unexpected historical source archives"
  for (pin, prior) in previous do
    if Release.isHistory prior then
      ensure (registered.contains pin) "Proof history must be registered in the destination workspace"
      -- Provenance of a replayed proof can predate this delivery's compiler.
      -- The destination source and the actual compiler are still matched above.
      discard <| asString (← field prior "toolchain")
      ensure ((← getParents prior).all (fun (_, dep) => registered.contains dep)) "Missing dependency of a historical proof"
  for ref in refs do
    let some prior := previous.lookup ref.sha256 | throw (IO.userError "Missing history")
    ensure ((← Release.manifestRevision prior ref.sha256) == ref.release) "Unexpected historical revision"

end PddCore.Archive.Update
