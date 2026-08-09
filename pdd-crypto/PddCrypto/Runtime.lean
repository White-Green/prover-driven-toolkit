import PddCrypto.Encoding
import PddCrypto.Native

namespace PddCrypto.Runtime

abbrev PasswordHash := PddCrypto.PasswordHash

def passwordIterations : Nat := PddCrypto.passwordIterations

private def checkedIterations (iterations : Nat) : IO UInt32 := do
  if !PddCrypto.passwordIterationsSupported iterations then
    throw <| IO.userError
      "PBKDF2 iteration count must be between 1 and 4294967295"
  pure (UInt32.ofNat iterations)

def hashPassword
    (password : String)
    (iterations : Nat := passwordIterations)
    : IO PasswordHash := do
  let nativeIterations ← checkedIterations iterations
  let salt ← PddCrypto.Native.randomBytes PddCrypto.passwordSaltBytes.toUSize
  let digest ←
    PddCrypto.Native.pbkdf2Sha256
      password.toUTF8 salt nativeIterations
  pure
    { salt, digest, iterations
      algorithm := .pbkdf2HmacSha256
      profileVersion := PddCrypto.nativePasswordProfileVersion }

def verifyPassword
    (password : String)
    (stored : PasswordHash)
    : IO Bool := do
  if stored.algorithm != .pbkdf2HmacSha256
      || stored.profileVersion != PddCrypto.nativePasswordProfileVersion
      || stored.salt.size != PddCrypto.passwordSaltBytes
      || stored.digest.size != PddCrypto.passwordDigestBytes
      || !PddCrypto.passwordIterationsSupported stored.iterations then
    pure false
  else
    let nativeIterations ← checkedIterations stored.iterations
    let candidate ←
      PddCrypto.Native.pbkdf2Sha256
        password.toUTF8 stored.salt nativeIterations
    PddCrypto.Native.constantTimeEqual candidate stored.digest

def randomCarrier
    (byteCount : USize := PddCrypto.credentialCarrierBytes.toUSize)
    : IO String :=
  PddCrypto.Encoding.encodeHex <$> PddCrypto.Native.randomBytes byteCount

def carrierVerifier (carrier : String) : IO String :=
  PddCrypto.Encoding.encodeHex <$>
    PddCrypto.Native.sha256 carrier.toUTF8

private def checkedDigest
    (algorithm : PddCrypto.DigestAlgorithm)
    (bytes : ByteArray) : IO (PddCrypto.Digest algorithm) :=
  match PddCrypto.Digest.ofBytes? algorithm bytes with
  | some digest => pure digest
  | none => throw <| IO.userError "native digest has an invalid size"

def digest
    (algorithm : PddCrypto.DigestAlgorithm)
    (message : ByteArray) : IO (PddCrypto.Digest algorithm) := do
  match algorithm with
  | .sha256 => checkedDigest algorithm (← PddCrypto.Native.sha256 message)

private def checkedSignature
    (algorithm : PddCrypto.SignatureAlgorithm)
    (bytes : ByteArray) : IO (PddCrypto.Signature algorithm) :=
  match PddCrypto.Signature.ofBytes? algorithm bytes with
  | some signature => pure signature
  | none => throw <| IO.userError "native signature has an invalid size"

private def readUInt32BigEndian (bytes : ByteArray) : Except String Nat := do
  if bytes.size < 4 then
    throw "RSA public component envelope is truncated"
  pure <|
    (bytes.get! 0).toNat * 0x1000000 +
    (bytes.get! 1).toNat * 0x10000 +
    (bytes.get! 2).toNat * 0x100 +
    (bytes.get! 3).toNat

def rsaPublicKey (privateKey : ByteArray) : IO PddCrypto.RsaPublicKey := do
  let encoded ← PddCrypto.Native.rsaPublicComponents privateKey
  let modulusSize ←
    match readUInt32BigEndian encoded with
    | .ok size => pure size
    | .error message => throw <| IO.userError message
  if modulusSize = 0 || encoded.size <= 4 + modulusSize then
    throw <| IO.userError "RSA public component envelope has invalid lengths"
  let modulus := encoded.extract 4 (4 + modulusSize)
  let exponent := encoded.extract (4 + modulusSize) encoded.size
  let publicKey : PddCrypto.RsaPublicKey := { modulus, exponent }
  unless decide publicKey.Valid do
    throw <| IO.userError "native RSA public key is outside the accepted profile"
  pure publicKey

def generateRsaPrivateKey
    (modulusBits : Nat := PddCrypto.generatedRsaModulusBits) :
    IO ByteArray := do
  unless PddCrypto.supportedGeneratedRsaModulusBits.contains modulusBits do
    throw <| IO.userError "RSA modulus size is not supported by this profile"
  PddCrypto.Native.rsaGeneratePrivateKey (UInt32.ofNat modulusBits)

def sign :
    (algorithm : PddCrypto.SignatureAlgorithm) ->
    ByteArray -> ByteArray -> IO (PddCrypto.Signature algorithm)
  | .hmacSha256, key, message => do
      unless key.size == 32 do
        throw <| IO.userError "HS256 signing key has an invalid size"
      checkedSignature .hmacSha256
        (← PddCrypto.Native.hmacSha256 key message)
  | .rsaSha256, key, message => do
      if key.size = 0 then
        throw <| IO.userError "RS256 private key is empty"
      checkedSignature .rsaSha256
        (← PddCrypto.Native.rsaSignSha256 key message)

def verify :
    (algorithm : PddCrypto.SignatureAlgorithm) ->
    ByteArray -> ByteArray -> ByteArray ->
    PddCrypto.Signature algorithm -> IO Bool
  | .hmacSha256, key, exponent, message, signature => do
      if key.size != 32 || exponent.size != 0 then
        pure false
      else
        let expected ← sign .hmacSha256 key message
        PddCrypto.Native.constantTimeEqual expected.bytes signature.bytes
  | .rsaSha256, key, exponent, message, signature => do
      if key.size * 8 < PddCrypto.minimumRsaModulusBits ||
          exponent.size = 0 || signature.bytes.size != key.size then
        pure false
      else
        PddCrypto.Native.rsaVerifySha256
          key exponent message signature.bytes

end PddCrypto.Runtime
