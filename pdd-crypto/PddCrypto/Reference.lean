import LeanSha256
import PddCrypto.Encoding
import PddCrypto.Model

namespace PddCrypto

namespace Reference

def sha256 (input : ByteArray) : ByteArray :=
  LeanSha256.hash input

private def appendBytes (left right : ByteArray) : ByteArray :=
  ⟨left.data ++ right.data⟩

private def normalizeHmacKey (key : ByteArray) : ByteArray :=
  let shortened := if key.size > 64 then sha256 key else key
  ⟨shortened.data ++ Array.replicate (64 - shortened.size) 0⟩

private def xorByte (mask : UInt8) (byte : UInt8) : UInt8 :=
  byte ^^^ mask

def hmacSha256 (key message : ByteArray) : ByteArray :=
  let normalized := normalizeHmacKey key
  let outer := ⟨normalized.data.map (xorByte 0x5c)⟩
  let inner := ⟨normalized.data.map (xorByte 0x36)⟩
  sha256 (appendBytes outer (sha256 (appendBytes inner message)))

private def xorBytes (left right : ByteArray) : ByteArray :=
  ((List.range (min left.size right.size)).map fun index =>
    left.get! index ^^^ right.get! index).toByteArray

/-- PBKDF2-HMAC-SHA256 specialized to one 32-byte output block. -/
def pbkdf2Sha256
    (password salt : ByteArray)
    (iterations : Nat)
    : Except String ByteArray := do
  unless PddCrypto.passwordIterationsSupported iterations do
    throw "PBKDF2 iteration count is outside the supported UInt32 range"
  pure <| Id.run do
    let first :=
      hmacSha256 password (appendBytes salt [0, 0, 0, 1].toByteArray)
    let mut previous := first
    let mut accumulated := first
    for _ in [1:iterations] do
      previous := hmacSha256 password previous
      accumulated := xorBytes accumulated previous
    return accumulated

def constantTimeEqual (left right : ByteArray) : Bool :=
  if left.size != right.size then
    false
  else
    let difference :=
      (List.range left.size).foldl
        (fun acc index => acc ||| (left.get! index ^^^ right.get! index))
        (0 : UInt8)
    difference == 0

def verifyPassword (password : String) (stored : PasswordHash) : Bool :=
  if stored.algorithm != .pbkdf2HmacSha256
      || stored.profileVersion != PddCrypto.nativePasswordProfileVersion
      || stored.salt.size != PddCrypto.passwordSaltBytes
      || stored.digest.size != PddCrypto.passwordDigestBytes
      || !PddCrypto.passwordIterationsSupported stored.iterations then
    false
  else match
      pbkdf2Sha256 password.toUTF8 stored.salt stored.iterations with
  | .ok candidate => constantTimeEqual candidate stored.digest
  | .error _ => false

def carrierVerifier (carrier : String) : String :=
  PddCrypto.Encoding.encodeHex (sha256 carrier.toUTF8)

def natOfBigEndian (bytes : ByteArray) : Nat :=
  bytes.data.foldl (fun value byte => value * 256 + byte.toNat) 0

private def natToFixedBigEndianList : Nat -> Nat -> List UInt8
  | 0, _ => []
  | size + 1, value =>
      natToFixedBigEndianList size (value / 256) ++
        [UInt8.ofNat (value % 256)]

def natToFixedBigEndian (size value : Nat) : ByteArray :=
  (natToFixedBigEndianList size value).toByteArray

private def modPowLoop : Nat -> Nat -> Nat -> Nat -> Nat -> Nat
  | 0, _, _, _, result => result
  | fuel + 1, base, exponent, modulus, result =>
      if exponent = 0 then
        result
      else
        let nextResult :=
          if exponent % 2 = 1 then
            (result * base) % modulus
          else
            result
        modPowLoop fuel ((base * base) % modulus) (exponent / 2)
          modulus nextResult

def modPow (base exponent modulus : Nat) : Nat :=
  if modulus = 0 then 0
  else modPowLoop (exponent + 1) (base % modulus) exponent modulus 1

private def sha256DigestInfoPrefix : List UInt8 :=
  [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48,
    0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04,
    0x20]

/-- RFC 8017 EMSA-PKCS1-v1_5 encoding specialized to SHA-256. -/
def emsaPkcs1v15Sha256
    (encodedSize : Nat)
    (message : ByteArray) : Option ByteArray :=
  let digestInfo := sha256DigestInfoPrefix ++ (sha256 message).data.toList
  if encodedSize < digestInfo.length + 11 then
    none
  else
    some <|
      ([0x00, 0x01] ++
        List.replicate (encodedSize - digestInfo.length - 3) 0xff ++
        [0x00] ++ digestInfo).toByteArray

/-- Pure mathematical verification predicate for JWA RS256 signatures. -/
def rsaSha256SignatureValid
    (key : RsaPublicKey)
    (message signature : ByteArray) : Bool :=
  if signature.size != key.modulus.size || !decide key.Valid then
    false
  else
    match emsaPkcs1v15Sha256 key.modulus.size message with
    | none => false
    | some expected =>
        let modulus := natOfBigEndian key.modulus
        let exponent := natOfBigEndian key.exponent
        let encodedSignature := natOfBigEndian signature
        modulus > 0 && exponent > 1 && encodedSignature < modulus &&
          natToFixedBigEndian key.modulus.size
            (modPow encodedSignature exponent modulus) == expected

/-- RFC 7638 member ordering for an RSA JWK thumbprint. -/
def rsaJwkThumbprintInput (key : RsaPublicKey) : String :=
  "{\"e\":\"" ++ PddCrypto.Encoding.encodeBase64Url key.exponent ++
    "\",\"kty\":\"RSA\",\"n\":\"" ++
    PddCrypto.Encoding.encodeBase64Url key.modulus ++ "\"}"

def rsaKeyIdentifier (key : RsaPublicKey) : String :=
  PddCrypto.Encoding.encodeBase64Url <|
    sha256 (rsaJwkThumbprintInput key).toUTF8

end Reference

end PddCrypto
