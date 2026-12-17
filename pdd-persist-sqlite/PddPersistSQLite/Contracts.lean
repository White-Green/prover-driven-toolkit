import PddPersistSQLite.ServiceSemantics

namespace PddPersistSQLite.Service

/-- Contract of a store shared by all releases. Failure can hide the commit of
the submitted transaction; a different transaction must take its own step. -/
structure StoreModel where
  run : {α : Type} → Effect α → DatabaseState → Except PddPersist.Failure α → DatabaseState → Prop
  recover : DatabaseState → DatabaseState → Prop

def Committed (op : Effect α) (before : DatabaseState) (value : α) (after : DatabaseState) :=
  ∃ trace, OperationStep op before value after trace

inductive TransactionOutcome (op : Effect α) (before : DatabaseState) :
    Except PddPersist.Failure α → DatabaseState → Prop where
  | acknowledged (run : Committed op before value after) : TransactionOutcome op before (.ok value) after
  | rolledBack (failure : PddPersist.Failure) : TransactionOutcome op before (.error failure) before
  | lostReply (failure : PddPersist.Failure) (run : Committed op before value after) :
      TransactionOutcome op before (.error failure) after

structure DurabilityLaws (model : StoreModel) : Prop where
  submitted : ∀ {α} {op : Effect α} {before reply after},
    model.run op before reply after → TransactionOutcome op before reply after
  healthy : ∀ {α} {op : Effect α} {before value after},
    Committed op before value after → model.run op before (.ok value) after
  recovered : ∀ {before after}, model.recover before after → after = before
  canRecover : ∀ db, model.recover db db

def referenceModel : StoreModel where
  run := TransactionOutcome
  recover := Eq

theorem referenceDurability : DurabilityLaws referenceModel :=
  ⟨id, .acknowledged, Eq.symm, fun _ => rfl⟩

theorem durabilityModelExists : ∃ model, DurabilityLaws model :=
  ⟨referenceModel, referenceDurability⟩

theorem DurabilityLaws.acknowledged {model : StoreModel} (laws : DurabilityLaws model)
    {op : Effect α} (h : model.run op before (.ok value) after) :
    Committed op before value after := by
  cases laws.submitted h with
  | acknowledged commit => exact commit

theorem DurabilityLaws.uncertain {model : StoreModel} (laws : DurabilityLaws model)
    {op : Effect α} {failure : PddPersist.Failure}
    (h : model.run op before (.error failure) after) :
    after = before ∨ ∃ value, Committed op before value after := by
  cases laws.submitted h with
  | rolledBack => exact .inl rfl
  | lostReply _ commit => exact .inr ⟨_, commit⟩

/-- The success and failure relations used by a deployment scheduler. Its
observable commit events always belong to the submitted physical operation. -/
def StoreModel.succeeded (model : StoreModel) (op : Effect α) (before : DatabaseState)
    (value : α) (after : DatabaseState) (events : List Event) : Prop :=
  model.run op before (.ok value) after ∧ OperationStep op before value after events

def StoreModel.failed (model : StoreModel) (op : Effect α) (before after : DatabaseState)
    (events : List Event) : Prop :=
  (∃ failure, model.run op before (.error failure) after) ∧
    ((after = before ∧ events = []) ∨ ∃ value, OperationStep op before value after events)

theorem DurabilityLaws.successEvents {model : StoreModel} (laws : DurabilityLaws model)
    {op : Effect α} (h : model.run op before (.ok value) after) :
    ∃ events, model.succeeded op before value after events := by
  obtain ⟨events, commit⟩ := laws.acknowledged h
  exact ⟨events, h, commit⟩

theorem DurabilityLaws.failureEvents {model : StoreModel} (laws : DurabilityLaws model)
    {op : Effect α} {failure : PddPersist.Failure} (h : model.run op before (.error failure) after) :
    ∃ events, model.failed op before after events := by
  rcases laws.uncertain h with eq | ⟨v, events, commit⟩
  · exact ⟨[], ⟨_, h⟩, .inl ⟨eq, rfl⟩⟩
  · exact ⟨events, ⟨_, h⟩, .inr ⟨v, commit⟩⟩

theorem DurabilityLaws.transactionCases {model : StoreModel} (laws : DurabilityLaws model)
    {p : TransactionProgram α} (h : model.run (.transaction mode p) before reply after) :
    after = before ∨ ∃ value events, TransactionProgramRuns p before (.ok value) after events := by
  cases laws.submitted h with
  | rolledBack => exact .inl rfl
  | acknowledged commit | lostReply _ commit =>
    obtain ⟨_, step⟩ := commit
    cases step with
    | transaction _ _ _ _ _ _ runs => exact .inr ⟨_, _, runs⟩

/-- Decompose a successful transaction without assuming that arbitrary
statements commute, or that an aborted prefix could have committed. -/
theorem TransactionProgramRuns.splitBind
    {α β : Type} (p : TransactionProgram α) (k : α → TransactionProgram β)
    {before value after trace}
    (run : TransactionProgramRuns (TransactionProgram.bind p k) before (.ok value) after trace) :
    ∃ x mid xs ys, TransactionProgramRuns p before (.ok x) mid xs ∧
      TransactionProgramRuns (k x) mid (.ok value) after ys ∧ trace = xs ++ ys := by
  induction p generalizing before trace with
  | pure x => exact ⟨x, before, [], trace, .pure x before, run, rfl⟩
  | abort f => cases run
  | step stmt next ih =>
    cases run with
    | step _ _ _ middle _ obs _ _ hStmt hTail =>
      obtain ⟨x, mid, xs, ys, h1, h2, rfl⟩ := ih obs hTail
      exact ⟨x, mid, _ :: xs, ys, .step _ _ _ _ _ _ _ _ hStmt h1, h2, rfl⟩

end PddPersistSQLite.Service
