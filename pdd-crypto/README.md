# pdd-crypto

`pdd-crypto` integrates cryptographic credential operations with
`PddCore.EffectProgram`.

`PddCrypto.Service.Effect` is the closed application-facing vocabulary:
credential-carrier generation, SHA-256 digests, HS256 and RS256 key
generation, signing and verification, password hashing and verification, and carrier-verifier
derivation. `PddCore.EffectSum` can combine it with
persistence, clock, and future package effects without exposing an arbitrary
application `IO` callback.

`PddCrypto.Runtime` delegates cryptographic primitives to reviewed native
providers: Windows CNG, Apple Security/CommonCrypto, or OpenSSL. It uses an OS
CSPRNG, SHA-256, HMAC-SHA256, RSA PKCS#1 v1.5 SHA-256, and
PBKDF2-HMAC-SHA256 with a 16-byte salt and a default 600,000-iteration work
factor. Persist carrier verifiers and password hashes, never bearer carriers
or plaintext passwords.

`PddCrypto.Service` is the managed concrete boundary used by applications. It
exposes only reified operations. Signing and verification keys are opaque
handles whose secret material has no application-visible projection, and an
issued signature records its key identifier, generated/configured origin, and
exact message. Reviewed dependency wiring can register persistent or managed
HS256 and provider-encoded RS256 private keys in `InterpreterConfig`;
application programs receive only opaque handles. RSA verification handles can
be imported through validated public JWKs without exposing private material.
Its interpreter owns the dummy password verifier, so a missing account
performs password work but cannot authenticate.

`PddCrypto.ServiceSemantics` gives functional semantics for each operation.
`PddCrypto.Trusted.service_runtime_refines_semantics` is the explicit native
functional boundary. `nativeRuntimeSecurityProfile` declares the intended
provider, algorithms, work factors, and password-hash profile version; the
current functional axiom does not itself prove that this declaration describes
the linked native provider or its entropy source. This package intentionally
makes no computational-security claim until PDD has a cost semantics and a
probabilistic polynomial-time adversary model.

Password hashes carry an algorithm and profile version so old and new formats
can coexist during an algorithm migration. The pure reference implementation
uses the pinned `LeanSha256` package for SHA-256 and keeps only the small
HMAC/PBKDF2 composition local. Strict unpadded base64url encoding uses the
pinned `lean4-base64` package; canonicality checks are package-owned.

`PddCrypto.Jose` provides compact JWS, RSA JWK/JWK Sets, active-key signing,
and add/activate/retire key-ring operations. Verification retains old public
keys during rotation and checks both `kid` and `alg`; unsupported critical
headers and unencoded payloads are rejected. `PddCrypto.Jwt` parses registered
claims and validates accepted algorithms, issuer, audience, subject,
expiration, not-before, issued-at, maximum age, and explicit clock skew. It
accepts `now` as a value, so applications obtain time through their own
reified clock effect rather than creating a crypto-to-clock dependency.

`lake test` runs published SHA-256, HMAC-SHA256, and PBKDF2-HMAC-SHA256
vectors, native-provider vectors, strict hex/base64url codec checks, password
verification checks, configured/generated HS256 and RS256 operations, pure RSA
verification, JWK round trips, key rotation, JWS/JWT claim validation, and
signature-substitution rejection.
