import PddPersistSQLite.Driver.Protocol
import PddPersistSQLite.Service

namespace PddPersistSQLite.Trusted

abbrev NativeWorld := Void IO.RealWorld
abbrev StoreSnapshot := Option DatabaseState

/-- The deployment selects physical store identities. Two paths for the same
database can resolve to the same identity. -/
structure NativeView (StoreId : Type) where
  resolve : System.FilePath → NativeWorld → StoreId
  handle : Service.Interpreter → StoreId
  snapshot : StoreId → NativeWorld → StoreSnapshot

abbrev emptyDatabase := PddPersistSQLite.emptyDatabase

private def preservesOther (view : NativeView StoreId) (store : StoreId)
    (before after : NativeWorld) : Prop :=
  ∀ other, other ≠ store → view.snapshot other after = view.snapshot other before

/-- Optional external correspondence for one native open or transaction
linearization. Concurrent writers have separate transaction steps. Clients
that assert this correspondence for an OS/FFI implementation carry it as
an explicit premise; the logical reference model requires no such premise. -/
structure ServiceRuntimeRefinesBackend
    (model : Service.StoreModel) (view : NativeView StoreId) : Prop where
  openStore : ∀ path config (world : NativeWorld),
    let store := view.resolve path world
    let before := view.snapshot store world
    match Service.Interpreter.openResult path config world with
    | .ok (.ok interp) world' =>
      view.handle interp = store ∧ view.snapshot store world' = some (before.getD emptyDatabase) ∧
        preservesOther view store world world'
    | .ok (.error _) world' | .error _ world' =>
      (view.snapshot store world' = before ∨
        (before = none ∧ view.snapshot store world' = some emptyDatabase)) ∧
        preservesOther view store world world'
  transaction : ∀ (interp : Service.Interpreter) {α : Type} (op : Service.Effect α)
      (world : NativeWorld) (before : DatabaseState),
    view.snapshot (view.handle interp) world = some before →
    match interp.fallibleHandler.run op world with
    | .ok reply world' =>
      ∃ after, model.run op before reply after ∧
        view.snapshot (view.handle interp) world' = some after ∧
        preservesOther view (view.handle interp) world world'
    | .error _ world' =>
      ∃ (failure : PddPersist.Failure) (after : DatabaseState), model.run op before (.error failure) after ∧
        view.snapshot (view.handle interp) world' = some after ∧
        preservesOther view (view.handle interp) world world'

end PddPersistSQLite.Trusted
