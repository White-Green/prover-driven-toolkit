import PddCrypto.Model

namespace PddCrypto.Native

/--
These operations are implemented by the host cryptographic provider:
Windows CNG, Apple CommonCrypto/Security, or OpenSSL on other Unix systems.
-/
@[extern "pdd_crypto_random_bytes"]
opaque randomBytes (byteCount : USize) : IO ByteArray

@[extern "pdd_crypto_sha256"]
opaque sha256 (input : @& ByteArray) : IO ByteArray

@[extern "pdd_crypto_hmac_sha256"]
opaque hmacSha256 (key message : @& ByteArray) : IO ByteArray

@[extern "pdd_crypto_pbkdf2_sha256"]
opaque pbkdf2Sha256
    (password salt : @& ByteArray)
    (iterations : UInt32) :
    IO ByteArray

@[extern "pdd_crypto_constant_time_equal"]
opaque constantTimeEqual (left right : @& ByteArray) : IO Bool

/--
The private-key encoding is deliberately provider-owned. It may be persisted
and supplied again only to the same host provider; applications never parse it.
-/
@[extern "pdd_crypto_rsa_generate_private_key"]
opaque rsaGeneratePrivateKey (modulusBits : UInt32) : IO ByteArray

/--
Returns `u32be(modulus length) || modulus || exponent`, with both integers in
canonical unsigned big-endian form.
-/
@[extern "pdd_crypto_rsa_public_components"]
opaque rsaPublicComponents (privateKey : @& ByteArray) : IO ByteArray

@[extern "pdd_crypto_rsa_sign_sha256"]
opaque rsaSignSha256
    (privateKey message : @& ByteArray) : IO ByteArray

@[extern "pdd_crypto_rsa_verify_sha256"]
opaque rsaVerifySha256
    (modulus exponent message signature : @& ByteArray) : IO Bool

end PddCrypto.Native
