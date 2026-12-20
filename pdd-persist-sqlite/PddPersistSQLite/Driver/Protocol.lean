import PddPersistSQLite.Contracts

namespace PddPersistSQLite

/-- Opening a fresh file creates this image. An existing store retains its
    own image and needs a separate argument about its history. -/
def emptyDatabase : DatabaseState :=
  { schema := { tables := [] }, tables := [] }

namespace Service

/-- All servers share the same committed database. SQLite's statement trace
    remains part of the commit evidence, but publishes no application events.
    The outer failure channel can hide a commit of the submitted operation. -/
abbrev storeProtocol : PddCore.StoreProtocol Effect where
  ops := {
    State := DatabaseState
    Event := Empty
    step := fun _ op before value after events =>
      referenceModel.run op before (.ok value) after ∧ events = [] }
  failed := fun _ {_} op before after events =>
    (∃ error, referenceModel.run op before (.error error) after) ∧ events = []
  recover := fun _ => referenceModel.recover

variable {α : Type} {op : Effect α} {before after : DatabaseState}
  {ctx : PddCore.InvocationMeta} {value : α} {events : List Empty}

theorem storeProtocol_step_iff :
    storeProtocol.ops.step ctx op before value after events ↔
      Committed op before value after ∧ events = [] :=
  ⟨fun h => ⟨referenceDurability.acknowledged h.1, h.2⟩,
   fun h => ⟨referenceDurability.healthy h.1, h.2⟩⟩

theorem storeProtocol_failed_iff :
    storeProtocol.failed ctx op before after events ↔
      (after = before ∨ ∃ value, Committed op before value after) ∧ events = [] := by
  constructor
  · rintro ⟨⟨_, run⟩, silent⟩
    exact ⟨referenceDurability.uncertain run, silent⟩
  · rintro ⟨outcome, silent⟩
    let error := PddPersist.Failure.backend .execute "transaction result unavailable"
    rcases outcome with rfl | ⟨_, run⟩
    · exact ⟨⟨error, TransactionOutcome.rolledBack error⟩, silent⟩
    · exact ⟨⟨error, TransactionOutcome.lostReply error run⟩, silent⟩

theorem storeProtocol_recover_iff {actor : PddCore.ActorId} :
    storeProtocol.recover actor before after ↔ after = before :=
  ⟨referenceDurability.recovered, fun h => h.symm⟩

end Service
end PddPersistSQLite
