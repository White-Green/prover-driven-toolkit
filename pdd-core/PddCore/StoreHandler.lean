import PddCore.Protocol
import PddCore.Runtime

namespace PddCore

/-- The trusted adapter binds its native interpreter to the protocol it
    implements. Consumers must use that same protocol for their proofs.
    This index does not verify the native implementation itself. -/
structure StoreHandler {Op : Type → Type} (protocol : StoreProtocol Op) (Failure : Type) where
  handler : FallibleEffectHandler Op Failure

def StoreHandler.mapFailure {Op : Type → Type} {protocol : StoreProtocol Op} {F G : Type}
    (h : StoreHandler protocol F) (f : F → G) : StoreHandler protocol G :=
  ⟨h.handler.mapFailure f⟩

end PddCore
