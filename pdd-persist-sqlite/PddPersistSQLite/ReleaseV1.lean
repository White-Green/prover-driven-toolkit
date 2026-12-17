import SQLiteFormal.ReleaseV1
import PddPersistSQLite.ServiceSemantics

namespace PddPersistSQLite.Service.ReleaseV1

/-- Same reified continuation and histories interpreted with the original SQL
rules. Statement results, failure values and the complete statement trace are
part of the correspondence. -/
inductive TransactionProgramRuns : TransactionProgram α → DatabaseState →
    Except PddPersist.Failure α → DatabaseState → List StatementExecution → Prop where
  | pure (a : α) (db : DatabaseState) : TransactionProgramRuns (.pure a) db (.ok a) db []
  | abort (f : PddPersist.Failure) (db : DatabaseState) : TransactionProgramRuns (.abort f) db (.error f) db []
  | step (sql : BoundStatement) (next : StatementResult → TransactionProgram α)
      (statement : SQLiteFormal.ReleaseV1.StatementStep db sql observed mid)
      (tail : TransactionProgramRuns (next observed) mid outcome after events) :
      TransactionProgramRuns (.step sql next) db outcome after (⟨sql, observed⟩ :: events)

/-- Every continuation chosen by an observation remains in the original SQL
vocabulary. An archived reified program can supply this static predicate. -/
def OriginalProgram : TransactionProgram α → Prop
  | .pure _ | .abort _ => True
  | .step sql next => SQLiteFormal.ReleaseV1.IsOriginal sql.statement ∧ ∀ r, OriginalProgram (next r)

def OriginalTrace (events : List StatementExecution) : Prop :=
  ∀ e ∈ events, SQLiteFormal.ReleaseV1.IsOriginal e.statement.statement

theorem transactionRuns_iff_of_trace (old : OriginalTrace events) :
    Service.TransactionProgramRuns p before outcome after events ↔
      TransactionProgramRuns p before outcome after events := by
  constructor
  · intro run
    induction run with
    | pure => constructor
    | abort => constructor
    | step sql next _ _ _ obs _ _ stmt _ ih =>
      apply TransactionProgramRuns.step sql next
      · exact (SQLiteFormal.ReleaseV1.statementStep_iff (old ⟨sql, obs⟩ (by simp))).mp stmt
      · exact ih fun e he => old e (List.mem_cons_of_mem _ he)
  · intro run
    induction run with
    | pure => constructor
    | abort => constructor
    | step sql next stmt _ ih =>
      apply Service.TransactionProgramRuns.step
      · exact (SQLiteFormal.ReleaseV1.statementStep_iff (old _ (List.mem_cons_self))).mpr stmt
      · exact ih fun e he => old e (List.mem_cons_of_mem _ he)

theorem transactionRuns_iff (old : OriginalProgram p) :
    Service.TransactionProgramRuns p before outcome after events ↔
      TransactionProgramRuns p before outcome after events := by
  constructor
  · intro run
    induction run with
    | pure => constructor
    | abort => constructor
    | step sql next _ _ _ obs _ _ stmt _ ih =>
      exact .step sql next ((SQLiteFormal.ReleaseV1.statementStep_iff old.1).mp stmt) (ih (old.2 obs))
  · intro run
    induction run with
    | pure => constructor
    | abort => constructor
    | step sql next stmt _ ih =>
      exact .step _ _ _ _ _ _ _ _ ((SQLiteFormal.ReleaseV1.statementStep_iff old.1).mpr stmt) (ih (old.2 _))

end PddPersistSQLite.Service.ReleaseV1
