import PddCrypto.Model

namespace PddCrypto

/-- Public, deterministic facts about the reviewed runtime configuration. -/
structure RuntimeSecurityProfile where
  randomSource : RandomSource
  carrierEntropyBits : Nat
  carrierVerifier : CarrierVerifierAlgorithm
  digestAlgorithms : List DigestAlgorithm
  signatureAlgorithms : List SignatureAlgorithm
  generatedSymmetricSigningKeyEntropyBits : Nat
  supportedRsaModulusBits : List Nat
  minimumRsaModulusBits : Nat
  passwordKdf : PasswordKdf
  passwordProfileVersion : Nat
  passwordSaltBytes : Nat
  passwordIterations : Nat
deriving DecidableEq, Repr

def nativeRuntimeSecurityProfile : RuntimeSecurityProfile :=
  { randomSource := .operatingSystemCsprng
    carrierEntropyBits := credentialCarrierBytes * 8
    carrierVerifier := .sha256
    digestAlgorithms := [.sha256]
    signatureAlgorithms := [.hmacSha256, .rsaSha256]
    generatedSymmetricSigningKeyEntropyBits :=
      32 * 8
    supportedRsaModulusBits := supportedGeneratedRsaModulusBits
    minimumRsaModulusBits := minimumRsaModulusBits
    passwordKdf := .pbkdf2HmacSha256
    passwordProfileVersion := nativePasswordProfileVersion
    passwordSaltBytes := passwordSaltBytes
    passwordIterations := passwordIterations }

/--
Application-owned lower bounds. Timing and general resource bounds are kept
out of this profile until the complexity model is introduced.
-/
structure RuntimeSecurityRequirements where
  acceptedRandomSources : List RandomSource
  acceptedCarrierVerifiers : List CarrierVerifierAlgorithm
  acceptedPasswordKdfs : List PasswordKdf
  requiredDigestAlgorithms : List DigestAlgorithm := []
  requiredSignatureAlgorithms : List SignatureAlgorithm := []
  minimumCarrierEntropyBits : Nat
  minimumGeneratedSymmetricSigningKeyEntropyBits : Nat := 0
  minimumRsaModulusBits : Nat := 0
  minimumPasswordProfileVersion : Nat
  minimumPasswordSaltBytes : Nat
  minimumPasswordIterations : Nat
deriving DecidableEq, Repr

def RuntimeSecurityProfile.Meets
    (profile : RuntimeSecurityProfile)
    (requirements : RuntimeSecurityRequirements)
    : Prop :=
  profile.randomSource ∈ requirements.acceptedRandomSources
  ∧ profile.carrierVerifier ∈ requirements.acceptedCarrierVerifiers
  ∧ profile.passwordKdf ∈ requirements.acceptedPasswordKdfs
  ∧ requirements.requiredDigestAlgorithms.all
      (fun algorithm => algorithm ∈ profile.digestAlgorithms) = true
  ∧ requirements.requiredSignatureAlgorithms.all
      (fun algorithm => algorithm ∈ profile.signatureAlgorithms) = true
  ∧ requirements.minimumCarrierEntropyBits ≤ profile.carrierEntropyBits
  ∧ requirements.minimumGeneratedSymmetricSigningKeyEntropyBits ≤
      profile.generatedSymmetricSigningKeyEntropyBits
  ∧ requirements.minimumRsaModulusBits ≤ profile.minimumRsaModulusBits
  ∧ requirements.minimumPasswordProfileVersion ≤
      profile.passwordProfileVersion
  ∧ requirements.minimumPasswordSaltBytes ≤ profile.passwordSaltBytes
  ∧ requirements.minimumPasswordIterations ≤ profile.passwordIterations

instance
    (profile : RuntimeSecurityProfile)
    (requirements : RuntimeSecurityRequirements) :
    Decidable (profile.Meets requirements) := by
  unfold RuntimeSecurityProfile.Meets
  infer_instance

end PddCrypto
