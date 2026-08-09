import Std

namespace PddCrypto

inductive RandomSource where
  | operatingSystemCsprng
  | named (provider : String)
deriving DecidableEq, Repr

inductive PasswordKdf where
  | argon2id
  | scrypt
  | pbkdf2HmacSha256
  | named (algorithm : String)
deriving DecidableEq, Repr

inductive CarrierVerifierAlgorithm where
  | sha256
  | sha512
  | named (algorithm : String)
deriving DecidableEq, Repr

inductive DigestAlgorithm where
  | sha256
deriving DecidableEq, Repr

inductive SignatureAlgorithm where
  | hmacSha256
  | rsaSha256
deriving DecidableEq, Repr

inductive SigningKeyOrigin where
  | generated
  | configured
deriving DecidableEq, Repr

def DigestAlgorithm.byteCount : DigestAlgorithm -> Nat
  | .sha256 => 32

def SignatureAlgorithm.joseName : SignatureAlgorithm -> String
  | .hmacSha256 => "HS256"
  | .rsaSha256 => "RS256"

def SignatureAlgorithm.fixedSignatureByteCount :
    SignatureAlgorithm -> Option Nat
  | .hmacSha256 => some 32
  | .rsaSha256 => none

def SignatureAlgorithm.symmetricSigningKeyByteCount :
    SignatureAlgorithm -> Option Nat
  | .hmacSha256 => some 32
  | .rsaSha256 => none

def minimumRsaModulusBits : Nat := 2048

def generatedRsaModulusBits : Nat := 2048

def supportedGeneratedRsaModulusBits : List Nat :=
  [2048, 3072, 4096]

structure RsaPublicKey where
  /-- Canonical unsigned big-endian modulus, without a leading zero octet. -/
  modulus : ByteArray
  /-- Canonical unsigned big-endian public exponent. -/
  exponent : ByteArray
deriving DecidableEq

def unsignedBigEndianNat (bytes : ByteArray) : Nat :=
  bytes.data.foldl (fun value byte => value * 256 + byte.toNat) 0

def RsaPublicKey.modulusBits (key : RsaPublicKey) : Nat :=
  if key.modulus.size = 0 then
    0
  else
    (key.modulus.size - 1) * 8 +
      Nat.log2 (key.modulus.get! 0).toNat + 1

def RsaPublicKey.Valid (key : RsaPublicKey) : Prop :=
  let modulus := unsignedBigEndianNat key.modulus
  let exponent := unsignedBigEndianNat key.exponent
  key.modulusBits >= minimumRsaModulusBits
  ∧ key.modulus.size > 0
  ∧ key.modulus.get! 0 != 0
  ∧ modulus % 2 = 1
  ∧ key.exponent.size > 0
  ∧ key.exponent.get! 0 != 0
  ∧ exponent >= 3
  ∧ exponent % 2 = 1
  ∧ exponent < modulus

instance (key : RsaPublicKey) : Decidable key.Valid := by
  unfold RsaPublicKey.Valid
  infer_instance

structure Digest (algorithm : DigestAlgorithm) where
  private mk ::
  bytes : ByteArray
deriving DecidableEq

def Digest.ofBytes?
    (algorithm : DigestAlgorithm)
    (bytes : ByteArray) : Option (Digest algorithm) :=
  if bytes.size == algorithm.byteCount then some ⟨bytes⟩ else none

structure Signature (algorithm : SignatureAlgorithm) where
  private mk ::
  bytes : ByteArray
deriving DecidableEq

def Signature.ofBytes?
    (algorithm : SignatureAlgorithm)
    (bytes : ByteArray) : Option (Signature algorithm) :=
  match algorithm.fixedSignatureByteCount with
  | some expected =>
      if bytes.size == expected then some ⟨bytes⟩ else none
  | none =>
      if bytes.size > 0 then some ⟨bytes⟩ else none

structure PasswordHash where
  salt : ByteArray
  digest : ByteArray
  iterations : Nat
  algorithm : PasswordKdf := .pbkdf2HmacSha256
  profileVersion : Nat := 1

def passwordSaltBytes : Nat := 16

def passwordDigestBytes : Nat := 32

/--
PBKDF2-HMAC-SHA256 work factor listed by the OWASP Password Storage Cheat
Sheet. It is stored with each digest so future profiles can migrate it.
-/
def passwordIterations : Nat := 600000

def nativePasswordProfileVersion : Nat := 1

def maximumPasswordIterations : Nat := 4294967295

def passwordIterationsSupported (iterations : Nat) : Bool :=
  iterations != 0 && iterations <= maximumPasswordIterations

def credentialCarrierBytes : Nat := 32

end PddCrypto
