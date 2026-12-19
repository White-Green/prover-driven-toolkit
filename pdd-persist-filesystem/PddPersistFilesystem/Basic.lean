import PddPersist.Upgrade

namespace PddPersistFilesystem

open PddPersist

abbrev Path := String

structure FileRecord where
  format : FormatVersion
  payload : ByteArray

structure StageKey where
  target : Path
  owner : PddCore.InvocationId
deriving DecidableEq

structure FileSystemState where
  files : Path -> Option FileRecord := fun _ => none
  locks : Path -> Option PddCore.InvocationId := fun _ => none
  staged : StageKey -> Option FileRecord := fun _ => none
  stagedDurable : StageKey -> Bool := fun _ => false

def updateAt
    [DecidableEq key]
    (values : key -> value)
    (target : key)
    (replacement : value)
    : key -> value :=
  fun candidate =>
    if candidate = target then replacement else values candidate

inductive FileEffect : Type -> Type where
  | acquireExclusive (path : Path) : FileEffect Bool
  | readLocked (path : Path) : FileEffect (Option FileRecord)
  | stageReplacement (path : Path) (record : FileRecord) : FileEffect PUnit
  | flushReplacement (path : Path) : FileEffect PUnit
  | publishReplacement (path : Path) : FileEffect PUnit
  | releaseExclusive (path : Path) : FileEffect PUnit

abbrev FileM := PddCore.EffectProgram FileEffect

def acquireExclusive (path : Path) : FileM Bool :=
  PddCore.EffectProgram.perform (.acquireExclusive path)

def readLocked (path : Path) : FileM (Option FileRecord) :=
  PddCore.EffectProgram.perform (.readLocked path)

def stageReplacement (path : Path) (record : FileRecord) : FileM PUnit :=
  PddCore.EffectProgram.perform (.stageReplacement path record)

def flushReplacement (path : Path) : FileM PUnit :=
  PddCore.EffectProgram.perform (.flushReplacement path)

def publishReplacement (path : Path) : FileM PUnit :=
  PddCore.EffectProgram.perform (.publishReplacement path)

def releaseExclusive (path : Path) : FileM PUnit :=
  PddCore.EffectProgram.perform (.releaseExclusive path)

inductive FileEvent where
  | lockAcquired (path : Path)
  | lockBusy (path : Path)
  | read (path : Path) (record : Option FileRecord)
  | replacementStaged (path : Path) (format : FormatVersion)
  | replacementFlushed (path : Path)
  | replacementPublished (path : Path) (format : FormatVersion)
  | lockReleased (path : Path)

def stageKey (context : PddCore.InvocationMeta) (path : Path) : StageKey :=
  { target := path, owner := context.id }

inductive FileOperationStep :
    {result : Type} ->
    PddCore.InvocationMeta ->
    FileEffect result ->
    FileSystemState ->
    result ->
    FileSystemState ->
    List FileEvent ->
    Prop where
  | acquireFree
      (context : PddCore.InvocationMeta)
      (path : Path)
      (state : FileSystemState)
      (free : state.locks path = none) :
      FileOperationStep context (.acquireExclusive path)
        state true
        { state with
          locks := updateAt state.locks path (some context.id) }
        [.lockAcquired path]
  | acquireBusy
      (context : PddCore.InvocationMeta)
      (path : Path)
      (state : FileSystemState)
      (owner : PddCore.InvocationId)
      (busy : state.locks path = some owner) :
      FileOperationStep context (.acquireExclusive path)
        state false state [.lockBusy path]
  | read
      (context : PddCore.InvocationMeta)
      (path : Path)
      (state : FileSystemState)
      (owned : state.locks path = some context.id) :
      FileOperationStep context (.readLocked path)
        state (state.files path) state [.read path (state.files path)]
  | stage
      (context : PddCore.InvocationMeta)
      (path : Path)
      (record : FileRecord)
      (state : FileSystemState)
      (owned : state.locks path = some context.id) :
      FileOperationStep context (.stageReplacement path record)
        state PUnit.unit
        { state with
          staged :=
            updateAt state.staged (stageKey context path) (some record)
          stagedDurable :=
            updateAt state.stagedDurable (stageKey context path) false }
        [.replacementStaged path record.format]
  | flush
      (context : PddCore.InvocationMeta)
      (path : Path)
      (record : FileRecord)
      (state : FileSystemState)
      (owned : state.locks path = some context.id)
      (stagedExists : state.staged (stageKey context path) = some record) :
      FileOperationStep context (.flushReplacement path)
        state PUnit.unit
        { state with
          stagedDurable :=
            updateAt state.stagedDurable (stageKey context path) true }
        [.replacementFlushed path]
  | publish
      (context : PddCore.InvocationMeta)
      (path : Path)
      (record : FileRecord)
      (state : FileSystemState)
      (owned : state.locks path = some context.id)
      (stagedExists : state.staged (stageKey context path) = some record)
      (durable : state.stagedDurable (stageKey context path) = true) :
      FileOperationStep context (.publishReplacement path)
        state PUnit.unit
        { state with
          files := updateAt state.files path (some record)
          staged :=
            updateAt state.staged (stageKey context path) none
          stagedDurable :=
            updateAt state.stagedDurable (stageKey context path) false }
        [.replacementPublished path record.format]
  | release
      (context : PddCore.InvocationMeta)
      (path : Path)
      (state : FileSystemState)
      (owned : state.locks path = some context.id) :
      FileOperationStep context (.releaseExclusive path)
        state PUnit.unit
        { state with
          locks := updateAt state.locks path none }
        [.lockReleased path]

def fileProtocolSemantics : PddCore.ProtocolSemantics FileEffect where
  State := FileSystemState
  Event := FileEvent
  step := FileOperationStep

/--
Formal backend model for reasoning about filesystem histories. This is not an
OS interpreter: a runtime package must separately implement these effects and
declare its reviewed native refinement boundary.
-/
def filesystemModelBackend : Backend FileEffect :=
  Backend.ofProtocolSemantics fileProtocolSemantics

inductive OpenResult where
  | opened (record : FileRecord)
  | missing
  | busy
  | futureVersion (found supported : FormatVersion)

/--
Standard single-owner open protocol. The migration function is supplied by the
application implementation and is separately required to refine the logical
migration specification.
-/
def migrateOnOpen
    (path : Path)
    (currentFormat : FormatVersion)
    (migrate : FileRecord -> FileRecord)
    : FileM OpenResult := do
  let acquired ← acquireExclusive path
  if !acquired then
    pure .busy
  else
    let record ← readLocked path
    match record with
    | none =>
        let _ ← releaseExclusive path
        pure .missing
    | some current =>
        if current.format > currentFormat then
          let _ ← releaseExclusive path
          pure (.futureVersion current.format currentFormat)
        else if current.format = currentFormat then
          let _ ← releaseExclusive path
          pure (.opened current)
        else
          let replacement := migrate current
          let _ ← stageReplacement path replacement
          let _ ← flushReplacement path
          let _ ← publishReplacement path
          let _ ← releaseExclusive path
          pure (.opened replacement)

end PddPersistFilesystem
