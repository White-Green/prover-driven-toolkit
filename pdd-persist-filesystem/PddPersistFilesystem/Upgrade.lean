import PddPersistFilesystem.Basic

namespace PddPersistFilesystem

open PddPersist

structure MigrationImplementation where
  currentFormat : FormatVersion
  migrate : FileRecord -> FileRecord

def MigrationImplementation.invocation
    (implementation : MigrationImplementation)
    (context : PddCore.InvocationMeta)
    (path : Path)
    : PddCore.Invocation FileEffect :=
  { context := context
    resultType := OpenResult
    program :=
      migrateOnOpen path implementation.currentFormat implementation.migrate }

def RejectsUnknownFutureFormats
    (implementation : MigrationImplementation)
    (path : Path)
    : Prop :=
  ∀ record,
    record.format > implementation.currentFormat ->
    ∀ context history,
      history.invocations = [implementation.invocation context path] ->
      history.initial.files path = some record ->
      PddCore.ProtocolConcurrentRuns fileProtocolSemantics history ->
      history.final.files path = some record

def PublishedReplacementHasCurrentFormat
    (implementation : MigrationImplementation)
    : Prop :=
  ∀ old,
    old.format < implementation.currentFormat ->
    (implementation.migrate old).format = implementation.currentFormat

def EveryMigrationPrefixIsRecoverable
    (implementation : MigrationImplementation)
    (path : Path)
    : Prop :=
  ∀ context initial intermediate old,
    initial.files path = some old ->
    PddCore.ProtocolSchedulerSteps fileProtocolSemantics
      { state := initial
        waiting := [implementation.invocation context path]
        pending := [] }
      intermediate ->
    intermediate.state.files path = some old
    ∨ intermediate.state.files path = some (implementation.migrate old)

def ReleasesLockOnCompletion
    (implementation : MigrationImplementation)
    (path : Path)
    : Prop :=
  ∀ context history,
    history.invocations = [implementation.invocation context path] ->
    PddCore.ProtocolConcurrentRuns fileProtocolSemantics history ->
    history.final.locks path = none

structure MigrationCertificate
    (implementation : MigrationImplementation)
    (path : Path) where
  futureFormatsRemainUntouched :
    RejectsUnknownFutureFormats implementation path
  replacementUsesCurrentFormat :
    PublishedReplacementHasCurrentFormat implementation
  everyExecutionPrefixIsRecoverable :
    EveryMigrationPrefixIsRecoverable implementation path
  lockReleasedOnCompletion :
    ReleasesLockOnCompletion implementation path

end PddPersistFilesystem
