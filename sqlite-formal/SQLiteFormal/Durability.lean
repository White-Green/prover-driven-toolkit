import SQLiteFormal.Runtime

namespace SQLiteFormal

inductive StorageMedium where
  | fileBacked
  | memory
deriving DecidableEq, Repr

/--
The durable state is sampled after every acknowledged SQLite commit and before
the modeled crash. Transactions without an externally observed completion may
already be included in this state; the application lifecycle proof accounts
for that ambiguity.
-/
structure CrashRecoveryScenario where
  config : Runtime.Config
  medium : StorageMedium
  durableBeforeCrash : DatabaseState
  recovered : DatabaseState

def DurableJournalMode : Runtime.JournalMode -> Prop
  | .delete => True
  | .wal => True
  | .memory => False
  | .off => False

def DurableSynchronousMode : Runtime.SynchronousMode -> Prop
  | .full => True
  | .extra => True
  | .normal => False
  | .off => False

def SupportedCrashDurabilityConfig
    (observation : CrashRecoveryScenario)
    : Prop :=
  observation.medium = .fileBacked
  ∧ DurableJournalMode observation.config.journalMode
  ∧ DurableSynchronousMode observation.config.synchronousMode
  ∧ observation.config.readUncommitted = false

/--
This is the formal contract required from a concrete SQLite/OS/filesystem
boundary. Hardware failure outside the selected storage failure model is not
silently treated as a proved case.
-/
def CrashRecoveryRefines
    (observation : CrashRecoveryScenario)
    : Prop :=
  SupportedCrashDurabilityConfig observation ->
    observation.recovered = observation.durableBeforeCrash

end SQLiteFormal
