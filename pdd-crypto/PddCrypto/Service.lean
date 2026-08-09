import PddCore.Runtime
import PddCrypto.Failure
import PddCrypto.Reference
import PddCrypto.Runtime

namespace PddCrypto.Service

/-- A carrier value that can only be constructed by this package's runtime. -/
structure IssuedCarrier where
  private mk ::
  value : String
deriving DecidableEq

/-- A verification capability. For HS256 it still contains symmetric material. -/
structure VerificationKeyHandle (algorithm : PddCrypto.SignatureAlgorithm) where
  private mk ::
  private material : ByteArray
  rsaPublicKey? : Option PddCrypto.RsaPublicKey
  identifier : String
  origin : PddCrypto.SigningKeyOrigin

/-- Secret signing material is intentionally unavailable outside this module. -/
structure SigningKeyHandle (algorithm : PddCrypto.SignatureAlgorithm) where
  private mk ::
  private material : ByteArray
  private verification : VerificationKeyHandle algorithm
  identifier : String
  origin : PddCrypto.SigningKeyOrigin

def VerificationKeyHandle.ofRsaPublicKey
    (identifier : String)
    (publicKey : PddCrypto.RsaPublicKey) :
    Except String (VerificationKeyHandle .rsaSha256) := do
  if identifier.isEmpty then
    throw "RSA verification-key identifier must not be empty"
  unless decide publicKey.Valid do
    throw "RSA public key is outside the accepted profile"
  pure ⟨ByteArray.empty, some publicKey, identifier, .configured⟩

def SigningKeyHandle.verificationKey
    (key : SigningKeyHandle algorithm) : VerificationKeyHandle algorithm :=
  key.verification

def SigningKeyHandle.Valid
    (key : SigningKeyHandle algorithm) : Prop :=
  key.verification.identifier = key.identifier
  ∧ key.verification.origin = key.origin
  ∧ (match algorithm with
    | .hmacSha256 =>
        key.material.size = 32
        ∧ key.verification.material = key.material
        ∧ key.verification.rsaPublicKey? = none
    | .rsaSha256 =>
        key.material.size > 0
        ∧ ∃ publicKey,
          key.verification.rsaPublicKey? = some publicKey
          ∧ publicKey.Valid)
  ∧ match key.origin with
    | .generated =>
        match algorithm, key.verification.rsaPublicKey? with
        | .hmacSha256, _ =>
            key.identifier = PddCrypto.Encoding.encodeBase64Url
              (PddCrypto.Reference.sha256 key.material)
        | .rsaSha256, some publicKey =>
            key.identifier = PddCrypto.Reference.rsaKeyIdentifier publicKey
        | .rsaSha256, none => False
    | .configured => key.identifier.isEmpty = false

private def signatureMatches
    (key : VerificationKeyHandle algorithm)
    (message : ByteArray)
    (signature : PddCrypto.Signature algorithm) : Bool :=
  match algorithm with
  | .hmacSha256 =>
      signature.bytes == PddCrypto.Reference.hmacSha256 key.material message
  | .rsaSha256 =>
      match key.rsaPublicKey? with
      | none => false
      | some publicKey =>
          PddCrypto.Reference.rsaSha256SignatureValid
            publicKey message signature.bytes

def SignatureValidFor
    (key : VerificationKeyHandle algorithm)
    (message : ByteArray)
    (signature : PddCrypto.Signature algorithm) : Prop :=
  signatureMatches key message signature = true

def SignatureVerificationResult
    (key : VerificationKeyHandle algorithm)
    (message : ByteArray)
    (signature : PddCrypto.Signature algorithm)
    (accepted : Bool) : Prop :=
  accepted = signatureMatches key message signature

/-- A signature whose producing key and exact input are package-provenanced. -/
structure IssuedSignature (algorithm : PddCrypto.SignatureAlgorithm) where
  private mk ::
  keyIdentifier : String
  keyOrigin : PddCrypto.SigningKeyOrigin
  message : ByteArray
  signature : PddCrypto.Signature algorithm

def IssuedSignature.Valid
    (key : SigningKeyHandle algorithm)
    (message : ByteArray)
    (issued : IssuedSignature algorithm) : Prop :=
  issued.keyIdentifier = key.identifier
  ∧ issued.keyOrigin = key.origin
  ∧ issued.message = message
  ∧ SignatureValidFor key.verificationKey message issued.signature

/--
The concrete cryptographic runtime is available to this package, while
applications can only request operations from this closed vocabulary.
-/
inductive Effect : Type -> Type where
  | randomCarrier : Effect IssuedCarrier
  | hashPassword (password : String) : Effect PddCrypto.Runtime.PasswordHash
  | verifyPassword
      (password : String)
      (stored : Option PddCrypto.Runtime.PasswordHash) :
      Effect Bool
  | carrierVerifier (carrier : String) : Effect String
  | digest
      (algorithm : PddCrypto.DigestAlgorithm)
      (message : ByteArray) :
      Effect (PddCrypto.Digest algorithm)
  | generateSigningKey
      (algorithm : PddCrypto.SignatureAlgorithm) :
      Effect (SigningKeyHandle algorithm)
  | sign
      (key : SigningKeyHandle algorithm)
      (message : ByteArray) :
      Effect (IssuedSignature algorithm)
  | verifySignature
      (key : VerificationKeyHandle algorithm)
      (message : ByteArray)
      (signature : PddCrypto.Signature algorithm) :
      Effect Bool

abbrev M := PddCore.EffectProgram Effect

def randomCarrier : M IssuedCarrier :=
  PddCore.EffectProgram.perform .randomCarrier

def hashPassword
    (password : String)
    : M PddCrypto.Runtime.PasswordHash :=
  PddCore.EffectProgram.perform (.hashPassword password)

def verifyPassword
    (password : String)
    (stored : Option PddCrypto.Runtime.PasswordHash)
    : M Bool :=
  PddCore.EffectProgram.perform (.verifyPassword password stored)

def carrierVerifier (carrier : String) : M String :=
  PddCore.EffectProgram.perform (.carrierVerifier carrier)

def digest
    (algorithm : PddCrypto.DigestAlgorithm)
    (message : ByteArray) : M (PddCrypto.Digest algorithm) :=
  PddCore.EffectProgram.perform (.digest algorithm message)

def generateSigningKey
    (algorithm : PddCrypto.SignatureAlgorithm) :
    M (SigningKeyHandle algorithm) :=
  PddCore.EffectProgram.perform (.generateSigningKey algorithm)

def sign
    (key : SigningKeyHandle algorithm)
    (message : ByteArray) : M (IssuedSignature algorithm) :=
  PddCore.EffectProgram.perform (.sign key message)

def verifySignature
    (key : VerificationKeyHandle algorithm)
    (message : ByteArray)
    (signature : PddCrypto.Signature algorithm) : M Bool :=
  PddCore.EffectProgram.perform (.verifySignature key message signature)

inductive Event where
  | randomCarrier (carrier : IssuedCarrier)
  | passwordHashed
      (password : String)
      (hash : PddCrypto.Runtime.PasswordHash)
  | passwordChecked
      (password : String)
      (stored : Option PddCrypto.Runtime.PasswordHash)
      (accepted : Bool)
  | carrierDerived (carrier verifier : String)
  | digestComputed
      (algorithm : PddCrypto.DigestAlgorithm)
      (message : ByteArray)
      (digest : PddCrypto.Digest algorithm)
  | signingKeyGenerated
      (algorithm : PddCrypto.SignatureAlgorithm)
      (identifier : String)
  | signatureIssued
      (algorithm : PddCrypto.SignatureAlgorithm)
      (keyIdentifier : String)
      (keyOrigin : PddCrypto.SigningKeyOrigin)
      (message : ByteArray)
      (signature : PddCrypto.Signature algorithm)
  | signatureChecked
      (algorithm : PddCrypto.SignatureAlgorithm)
      (keyIdentifier : String)
      (message : ByteArray)
      (signature : PddCrypto.Signature algorithm)
      (accepted : Bool)

/--
The dummy verifier is package-owned. A missing account performs the same
password work but can never produce an accepted result.
-/
structure ConfiguredHmacSha256Key where
  private mk ::
  identifier : String
  private material : ByteArray

def ConfiguredHmacSha256Key.create
    (identifier : String)
    (material : ByteArray) : Except String ConfiguredHmacSha256Key := do
  if identifier.isEmpty then
    throw "configured signing key identifier must not be empty"
  unless material.size == 32 do
    throw "configured HS256 key must contain exactly 32 bytes"
  pure ⟨identifier, material⟩

/-- Provider-owned RSA private material validated and normalized by pdd-crypto. -/
structure ConfiguredRsaSha256Key where
  private mk ::
  identifier : String
  private material : ByteArray
  publicKey : PddCrypto.RsaPublicKey

def ConfiguredRsaSha256Key.create
    (identifier : String)
    (providerPrivateMaterial : ByteArray) :
    IO (Except String ConfiguredRsaSha256Key) := do
  if identifier.isEmpty then
    return .error "configured signing key identifier must not be empty"
  try
    let publicKey ← PddCrypto.Runtime.rsaPublicKey providerPrivateMaterial
    return .ok ⟨identifier, providerPrivateMaterial, publicKey⟩
  catch error =>
    return .error error.toString

structure InterpreterConfig where
  hmacSha256Keys : List ConfiguredHmacSha256Key := []
  rsaSha256Keys : List ConfiguredRsaSha256Key := []

structure Interpreter where
  private mk ::
  private dummyPassword : PddCrypto.Runtime.PasswordHash
  private config : InterpreterConfig

def Interpreter.openWithConfig
    (config : InterpreterConfig) : IO Interpreter := do
  let identifiers :=
    config.hmacSha256Keys.map (·.identifier) ++
      config.rsaSha256Keys.map (·.identifier)
  unless identifiers.eraseDups.length == identifiers.length do
    throw <| IO.userError
      "configured signing key identifiers must be unique"
  let dummyPlaintext ← PddCrypto.Runtime.randomCarrier
  let dummyPassword ← PddCrypto.Runtime.hashPassword dummyPlaintext
  pure ⟨dummyPassword, config⟩

def Interpreter.open : IO Interpreter :=
  Interpreter.openWithConfig {}

def Interpreter.configuredSigningKey
    (interpreter : Interpreter)
    (identifier : String) :
    Option (SigningKeyHandle .hmacSha256) :=
  interpreter.config.hmacSha256Keys.find?
      (fun key => key.identifier == identifier) |>.map fun key =>
    let verification : VerificationKeyHandle .hmacSha256 :=
      ⟨key.material, none, key.identifier, .configured⟩
    ⟨key.material, verification, key.identifier, .configured⟩

def Interpreter.configuredVerificationKey
    (interpreter : Interpreter)
    (identifier : String) :
    Option (VerificationKeyHandle .hmacSha256) :=
  (interpreter.configuredSigningKey identifier).map
    SigningKeyHandle.verificationKey

def Interpreter.configuredRsaSigningKey
    (interpreter : Interpreter)
    (identifier : String) :
    Option (SigningKeyHandle .rsaSha256) :=
  interpreter.config.rsaSha256Keys.find?
      (fun key => key.identifier == identifier) |>.map fun key =>
    let verification : VerificationKeyHandle .rsaSha256 :=
      ⟨ByteArray.empty, some key.publicKey, key.identifier, .configured⟩
    ⟨key.material, verification, key.identifier, .configured⟩

def Interpreter.configuredRsaVerificationKey
    (interpreter : Interpreter)
    (identifier : String) :
    Option (VerificationKeyHandle .rsaSha256) :=
  (interpreter.configuredRsaSigningKey identifier).map
    SigningKeyHandle.verificationKey

def Interpreter.openResultWithConfig
    (config : InterpreterConfig) :
    IO (Except PddCrypto.Failure Interpreter) := do
  try
    pure (.ok (← Interpreter.openWithConfig config))
  catch error =>
    pure (.error { operation := .initialize, detail := error.toString })

def Interpreter.openResult : IO (Except PddCrypto.Failure Interpreter) := do
  Interpreter.openResultWithConfig {}

private def Interpreter.runNative
    (interpreter : Interpreter)
    : {result : Type} -> Effect result -> IO result
  | _, .randomCarrier =>
      return ⟨← PddCrypto.Runtime.randomCarrier⟩
  | _, .hashPassword password =>
      PddCrypto.Runtime.hashPassword password
  | _, .verifyPassword password stored =>
      match stored with
      | some passwordHash =>
          PddCrypto.Runtime.verifyPassword password passwordHash
      | none => do
          let _ ←
            PddCrypto.Runtime.verifyPassword
              password interpreter.dummyPassword
          pure false
  | _, .carrierVerifier carrier =>
      PddCrypto.Runtime.carrierVerifier carrier
  | _, .digest algorithm message =>
      PddCrypto.Runtime.digest algorithm message
  | _, .generateSigningKey algorithm => do
      match algorithm with
      | .hmacSha256 =>
          let material ← PddCrypto.Native.randomBytes 32
          let identifier := PddCrypto.Encoding.encodeBase64Url
            (PddCrypto.Reference.sha256 material)
          let verification : VerificationKeyHandle .hmacSha256 :=
            ⟨material, none, identifier, .generated⟩
          pure ⟨material, verification, identifier, .generated⟩
      | .rsaSha256 =>
          let material ← PddCrypto.Runtime.generateRsaPrivateKey
          let publicKey ← PddCrypto.Runtime.rsaPublicKey material
          let identifier := PddCrypto.Reference.rsaKeyIdentifier publicKey
          let verification : VerificationKeyHandle .rsaSha256 :=
            ⟨ByteArray.empty, some publicKey, identifier, .generated⟩
          pure ⟨material, verification, identifier, .generated⟩
  | _, .sign key message => do
      let signature ←
        PddCrypto.Runtime.sign _ key.material message
      pure ⟨key.identifier, key.origin, message, signature⟩
  | _, .verifySignature key message signature =>
      match key.rsaPublicKey? with
      | none =>
          PddCrypto.Runtime.verify _ key.material ByteArray.empty
            message signature
      | some publicKey =>
          PddCrypto.Runtime.verify _ publicKey.modulus publicKey.exponent
            message signature

private def Interpreter.run
    (interpreter : Interpreter)
    (operation : Effect result) :
    IO result :=
  interpreter.runNative operation

def Interpreter.handler
    (interpreter : Interpreter)
    : PddCore.EffectHandler Effect where
  run := interpreter.run

private def failureOperation : Effect result -> PddCrypto.FailureOperation
  | .randomCarrier => .randomCarrier
  | .hashPassword _ => .hashPassword
  | .verifyPassword _ _ => .verifyPassword
  | .carrierVerifier _ => .carrierVerifier
  | .digest _ _ => .digest
  | .generateSigningKey _ => .generateSigningKey
  | .sign _ _ => .sign
  | .verifySignature _ _ _ => .verifySignature

def Interpreter.fallibleHandler
    (interpreter : Interpreter)
    : PddCore.FallibleEffectHandler Effect PddCrypto.Failure where
  run operation := do
    try
      pure (.ok (← interpreter.run operation))
    catch error =>
      pure
        (.error
          { operation := failureOperation operation
            detail := error.toString })

end PddCrypto.Service
