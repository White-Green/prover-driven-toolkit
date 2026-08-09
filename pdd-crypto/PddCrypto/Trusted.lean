import PddCrypto.ServiceSemantics
import PddCrypto.RuntimeSecurity

namespace PddCrypto.Trusted

abbrev NativeWorld := Void IO.RealWorld

def ServiceRuntimeRefinesSemantics : Prop :=
  ∀ (interpreter : PddCrypto.Service.Interpreter)
    {result : Type}
    (operation : PddCrypto.Service.Effect result)
    (world : NativeWorld)
    (before : Nat),
    match interpreter.fallibleHandler.run operation world with
    | EST.Out.ok (Except.ok observed) _ =>
        ∃ after events,
          PddCrypto.Service.effectSemantics.step
            operation before observed after events
    | EST.Out.ok (Except.error _) _ => True
    | EST.Out.error _ _ => True

/--
Reviewed boundary for randomness, digest, MAC and RS256 operations, opaque
signing-key generation, password hashing and verification, and carrier
derivation. RSA private material remains inside the selected host provider.
Computational security remains a separate certificate.
-/
axiom service_runtime_refines_semantics :
  ServiceRuntimeRefinesSemantics

end PddCrypto.Trusted
