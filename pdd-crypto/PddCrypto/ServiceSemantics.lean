import PddCore.Application
import PddCrypto.Reference
import PddCrypto.Service

namespace PddCrypto.Service

def isLowerHexDigit (character : Char) : Bool :=
  character.isDigit || ('a' ≤ character && character ≤ 'f')

def CarrierOutputValid (carrier : IssuedCarrier) : Prop :=
  carrier.value.toList.length = PddCrypto.credentialCarrierBytes * 2
  ∧ carrier.value.toList.all isLowerHexDigit = true

def PasswordHashOutputValid
    (password : String)
    (hash : PddCrypto.Runtime.PasswordHash)
    : Prop :=
  hash.salt.size = PddCrypto.passwordSaltBytes
  ∧ hash.iterations = PddCrypto.Runtime.passwordIterations
  ∧ hash.algorithm = .pbkdf2HmacSha256
  ∧ hash.profileVersion = PddCrypto.nativePasswordProfileVersion
  ∧ PddCrypto.Reference.pbkdf2Sha256
      password.toUTF8 hash.salt hash.iterations = .ok hash.digest

def PasswordCheckResult
    (password : String)
    (stored : Option PddCrypto.Runtime.PasswordHash)
    : Bool :=
  match stored with
  | some hash => PddCrypto.Reference.verifyPassword password hash
  | none => false

inductive OperationStep :
    {result : Type} ->
    Effect result ->
    Nat ->
    result ->
    Nat ->
    List Event ->
    Prop where
  | randomCarrier
      (before : Nat)
      (carrier : IssuedCarrier)
      (valid : CarrierOutputValid carrier) :
      OperationStep
        .randomCarrier
        before
        carrier
        (before + 1)
        [.randomCarrier carrier]
  | hashPassword
      (before : Nat)
      (password : String)
      (hash : PddCrypto.Runtime.PasswordHash)
      (valid : PasswordHashOutputValid password hash) :
      OperationStep
        (.hashPassword password)
        before
        hash
        (before + 1)
        [.passwordHashed password hash]
  | verifyPassword
      (before : Nat)
      (password : String)
      (stored : Option PddCrypto.Runtime.PasswordHash)
      (accepted : Bool)
      (valid : accepted = PasswordCheckResult password stored) :
      OperationStep
        (.verifyPassword password stored)
        before
        accepted
        (before + 1)
        [.passwordChecked password stored accepted]
  | carrierVerifier
      (before : Nat)
      (carrier verifier : String)
      (valid :
        verifier = PddCrypto.Reference.carrierVerifier carrier) :
      OperationStep
        (.carrierVerifier carrier)
        before
        verifier
        (before + 1)
        [.carrierDerived carrier verifier]
  | digest
      (before : Nat)
      (algorithm : PddCrypto.DigestAlgorithm)
      (message : ByteArray)
      (digest : PddCrypto.Digest algorithm)
      (valid :
        match algorithm with
        | .sha256 => digest.bytes = PddCrypto.Reference.sha256 message) :
      OperationStep
        (.digest algorithm message)
        before
        digest
        (before + 1)
        [.digestComputed algorithm message digest]
  | generateSigningKey
      (before : Nat)
      (algorithm : PddCrypto.SignatureAlgorithm)
      (key : SigningKeyHandle algorithm)
      (generatedOrigin : key.origin = .generated)
      (valid : key.Valid) :
      OperationStep
        (.generateSigningKey algorithm)
        before
        key
        (before + 1)
        [.signingKeyGenerated algorithm key.identifier]
  | sign
      (before : Nat)
      (key : SigningKeyHandle algorithm)
      (message : ByteArray)
      (issued : IssuedSignature algorithm)
      (sameKey : issued.keyIdentifier = key.identifier)
      (sameOrigin : issued.keyOrigin = key.origin)
      (sameMessage : issued.message = message)
      (valid :
        SignatureValidFor key.verificationKey message issued.signature) :
      OperationStep
        (.sign key message)
        before
        issued
        (before + 1)
        [.signatureIssued algorithm issued.keyIdentifier issued.keyOrigin
          message issued.signature]
  | verifySignature
      (before : Nat)
      (key : VerificationKeyHandle algorithm)
      (message : ByteArray)
      (signature : PddCrypto.Signature algorithm)
      (accepted : Bool)
      (valid : SignatureVerificationResult key message signature accepted) :
      OperationStep
        (.verifySignature key message signature)
        before
        accepted
        (before + 1)
        [.signatureChecked algorithm key.identifier message signature accepted]

def effectSemantics : PddCore.EffectSemantics Effect where
  State := Nat
  Event := Event
  step := OperationStep

end PddCrypto.Service
