import PddCrypto.Reference
import PddCrypto.Runtime
import PddCrypto.Service
import PddCrypto.Jose
import PddCrypto.Jwt

open PddCrypto.Encoding
open PddCrypto.Reference

private def expectEqual (label actual expected : String) : IO Unit :=
  unless actual == expected do
    throw <| IO.userError s!"{label}: expected {expected}, got {actual}"

private def expectTrue (label : String) (actual : Bool) : IO Unit :=
  unless actual do
    throw <| IO.userError s!"{label}: expected true"

private def expectFalse (label : String) (actual : Bool) : IO Unit := do
  if actual then
    throw <| IO.userError s!"{label}: expected false"

private def expectPbkdf2
    (label : String)
    (iterations : Nat)
    (expected : String) :
    IO Unit := do
  match pbkdf2Sha256 "password".toUTF8 "salt".toUTF8 iterations with
  | .ok digest => expectEqual label (encodeHex digest) expected
  | .error message =>
      throw <| IO.userError s!"{label}: reference PBKDF2 failed: {message}"

def main : IO Unit := do
  let encodedBytes := [0, 1, 127, 255].toByteArray
  match decodeHex (encodeHex encodedBytes) with
  | .ok decoded =>
      unless decoded == encodedBytes do
        throw <| IO.userError "hex codec did not round-trip bytes"
  | .error message =>
      throw <| IO.userError s!"hex codec rejected its own output: {message}"
  if (decodeHex "0").isOk then
    throw <| IO.userError "hex codec accepted an odd number of digits"
  if (decodeHex "gg").isOk then
    throw <| IO.userError "hex codec accepted non-hexadecimal digits"
  let base64UrlBytes := [251, 255].toByteArray
  expectEqual "base64url encoding"
    (encodeBase64Url base64UrlBytes) "-_8"
  match decodeBase64Url "-_8" with
  | .ok decoded =>
      unless decoded == base64UrlBytes do
        throw <| IO.userError "base64url codec did not round-trip bytes"
  | .error message =>
      throw <| IO.userError s!"base64url decoder rejected canonical input: {message}"
  if (decodeBase64Url "-_8=").isOk then
    throw <| IO.userError "base64url decoder accepted padding"
  if (decodeBase64Url "AB").isOk then
    throw <| IO.userError "base64url decoder accepted non-canonical trailing bits"
  expectEqual "sha256(empty)"
    (encodeHex (sha256 "".toUTF8))
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  expectEqual "sha256(abc)"
    (encodeHex (sha256 "abc".toUTF8))
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  expectEqual "hmac-sha256"
    (encodeHex (hmacSha256 "key".toUTF8
      "The quick brown fox jumps over the lazy dog".toUTF8))
    "f7bc83f430538424b13298e6aa6fb143ef4d59a14946175997479dbc2d1a3cd8"
  let nativeHmac ← PddCrypto.Native.hmacSha256 "key".toUTF8
    "The quick brown fox jumps over the lazy dog".toUTF8
  expectEqual "native hmac-sha256"
    (encodeHex nativeHmac)
    "f7bc83f430538424b13298e6aa6fb143ef4d59a14946175997479dbc2d1a3cd8"
  expectPbkdf2 "pbkdf2-sha256(iteration 1)" 1
    "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b"
  expectPbkdf2 "pbkdf2-sha256(iteration 2)" 2
    "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43"
  if (pbkdf2Sha256 "password".toUTF8 "salt".toUTF8 0).isOk then
    throw <| IO.userError "reference PBKDF2 accepted zero iterations"
  let nativeSha256 ← PddCrypto.Native.sha256 "abc".toUTF8
  expectEqual "native sha256(abc)"
    (encodeHex nativeSha256)
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  let nativePbkdf2 ←
    PddCrypto.Native.pbkdf2Sha256
      "password".toUTF8 "salt".toUTF8 2
  expectEqual "native pbkdf2-sha256(iteration 2)"
    (encodeHex nativePbkdf2)
    "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43"
  let passwordHash ←
    PddCrypto.Runtime.hashPassword "correct horse battery staple" 2
  unless ←
      PddCrypto.Runtime.verifyPassword
        "correct horse battery staple" passwordHash do
    throw <| IO.userError "native password verification rejected a match"
  if ← PddCrypto.Runtime.verifyPassword "wrong password" passwordHash then
    throw <| IO.userError "native password verification accepted a mismatch"
  let malformedPasswordHash : PddCrypto.Runtime.PasswordHash :=
    { passwordHash with iterations := 0 }
  if ←
      PddCrypto.Runtime.verifyPassword
        "correct horse battery staple" malformedPasswordHash then
    throw <| IO.userError
      "native password verification accepted an invalid work factor"
  if PddCrypto.Reference.verifyPassword
      "correct horse battery staple" malformedPasswordHash then
    throw <| IO.userError
      "reference password verification accepted an invalid work factor"
  let malformedSaltHash :=
    { passwordHash with salt := ByteArray.empty }
  if PddCrypto.Reference.verifyPassword
      "correct horse battery staple" malformedSaltHash then
    throw <| IO.userError
      "reference password verification accepted an invalid salt size"
  let interpreter ← PddCrypto.Service.Interpreter.open
  let verifier ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.carrierVerifier "carrier")
  expectEqual "crypto interpreter carrier verifier" verifier
    (PddCrypto.Reference.carrierVerifier "carrier")
  let digest ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.digest .sha256 "abc".toUTF8)
  expectEqual "crypto interpreter digest" (encodeHex digest.bytes)
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  let signingKey ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.generateSigningKey .hmacSha256)
  unless signingKey.origin == .generated do
    throw <| IO.userError "generated signing key lost its origin"
  unless signingKey.identifier.length == 43 do
    throw <| IO.userError "generated HS256 key identifier has an invalid length"
  let message := "header.payload".toUTF8
  let issued ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.sign signingKey message)
  unless issued.keyIdentifier == signingKey.identifier do
    throw <| IO.userError "issued signature lost its key provenance"
  unless issued.keyOrigin == .generated do
    throw <| IO.userError "issued signature lost its generated-key origin"
  unless issued.message == message do
    throw <| IO.userError "issued signature lost its message provenance"
  expectTrue "generated signature verification" <| ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.verifySignature
        signingKey.verificationKey message issued.signature)
  expectFalse "signature message substitution" <| ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.verifySignature
        signingKey.verificationKey "header.changed".toUTF8 issued.signature)
  let configuredMaterial :=
    (List.range 32 |>.map fun value => UInt8.ofNat value).toByteArray
  let configuredKey ←
    match PddCrypto.Service.ConfiguredHmacSha256Key.create
        "stable-signing-key" configuredMaterial with
    | .ok key => pure key
    | .error message =>
        throw <| IO.userError s!"valid configured key was rejected: {message}"
  let configuredInterpreter ←
    PddCrypto.Service.Interpreter.openWithConfig
      { hmacSha256Keys := [configuredKey] }
  let configuredHandle ←
    match configuredInterpreter.configuredSigningKey "stable-signing-key" with
    | some key => pure key
    | none => throw <| IO.userError "configured signing key was not found"
  unless configuredHandle.origin == .configured do
    throw <| IO.userError "configured signing key lost its origin"
  let configuredIssued ←
    configuredInterpreter.handler.run
      (PddCrypto.Service.Effect.sign configuredHandle message)
  unless configuredIssued.keyOrigin == .configured do
    throw <| IO.userError "configured signature lost its key origin"
  expectTrue "configured signature verification" <| ←
    configuredInterpreter.handler.run
      (PddCrypto.Service.Effect.verifySignature
        configuredHandle.verificationKey message configuredIssued.signature)
  if (PddCrypto.Service.ConfiguredHmacSha256Key.create
      "short" [0].toByteArray).isOk then
    throw <| IO.userError "configured HS256 key accepted invalid key length"
  let configuredRsaMaterial ← PddCrypto.Runtime.generateRsaPrivateKey
  let configuredRsaKey ←
    match ← PddCrypto.Service.ConfiguredRsaSha256Key.create
        "stable-rsa-signing-key" configuredRsaMaterial with
    | .ok key => pure key
    | .error message =>
        throw <| IO.userError s!"valid configured RSA key was rejected: {message}"
  let configuredRsaInterpreter ←
    PddCrypto.Service.Interpreter.openWithConfig
      { rsaSha256Keys := [configuredRsaKey] }
  let configuredRsaHandle ←
    match configuredRsaInterpreter.configuredRsaSigningKey
        "stable-rsa-signing-key" with
    | some key => pure key
    | none => throw <| IO.userError "configured RSA key was not found"
  let configuredRsaIssued ←
    configuredRsaInterpreter.handler.run
      (PddCrypto.Service.Effect.sign configuredRsaHandle message)
  expectTrue "configured RS256 signature verification" <| ←
    configuredRsaInterpreter.handler.run
      (PddCrypto.Service.Effect.verifySignature
        configuredRsaHandle.verificationKey message
        configuredRsaIssued.signature)
  let unsupportedRsaSizeAccepted ←
    try
      let _ ← PddCrypto.Runtime.generateRsaPrivateKey 2056
      pure true
    catch _ => pure false
  if unsupportedRsaSizeAccepted then
    throw <| IO.userError "unsupported RSA modulus size was accepted"
  let rsaKey ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.generateSigningKey .rsaSha256)
  let rsaPublicKey ←
    match rsaKey.verificationKey.rsaPublicKey? with
    | some key => pure key
    | none => throw <| IO.userError "generated RS256 key has no public key"
  unless rsaPublicKey.modulusBits == PddCrypto.generatedRsaModulusBits do
    throw <| IO.userError "generated RS256 key has an invalid modulus size"
  let rsaIssued ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.sign rsaKey message)
  expectTrue "generated RS256 signature verification" <| ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.verifySignature
        rsaKey.verificationKey message rsaIssued.signature)
  expectFalse "RS256 message substitution" <| ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.verifySignature
        rsaKey.verificationKey "header.changed".toUTF8 rsaIssued.signature)
  expectTrue "pure RS256 verification" <|
    PddCrypto.Reference.rsaSha256SignatureValid
      rsaPublicKey message rsaIssued.signature.bytes
  let signingKey : PddCrypto.Jose.AnySigningKey :=
    { algorithm := .rsaSha256, key := rsaKey }
  let ring ←
    match PddCrypto.Jose.SigningKeyRing.create rsaKey.identifier [signingKey] with
    | .ok ring => pure ring
    | .error message =>
        throw <| IO.userError s!"valid signing key ring was rejected: {message}"
  let jwkSet ←
    match ring.jwkSet with
    | .ok set => pure set
    | .error message =>
        throw <| IO.userError s!"valid JWK Set was rejected: {message}"
  let renderedJwkSet := jwkSet.render
  let decodedJwkSet ←
    match Lean.Json.parse renderedJwkSet >>= PddCrypto.Jose.JwkSet.fromJson with
    | .ok set => pure set
    | .error message =>
        throw <| IO.userError s!"JWK Set did not round-trip: {message}"
  unless decide (decodedJwkSet = jwkSet) do
    throw <| IO.userError "JWK Set round-trip changed the public key"
  let jwtPayload := Lean.Json.mkObj [
    ("iss", .str "https://issuer.example"),
    ("sub", .str "subject")
  ]
  let issuedJwt ← PddCore.runEffect interpreter.handler <|
    PddCrypto.Jose.signJson rsaKey jwtPayload
  let verifiedJwt ← PddCore.runEffect interpreter.handler <|
    PddCrypto.Jose.verifyJsonWithKeys ring.verificationKeys issuedJwt.compact
  match verifiedJwt with
  | .ok payload =>
      unless payload == jwtPayload do
        throw <| IO.userError "verified JWT payload changed"
  | .error message =>
      throw <| IO.userError s!"issued JWT was rejected: {message}"
  let importedVerificationKeys ←
    match decodedJwkSet.anyVerificationKeys with
    | .ok keys => pure keys
    | .error message =>
        throw <| IO.userError s!"JWK verification-key import failed: {message}"
  match ← PddCore.runEffect interpreter.handler <|
      PddCrypto.Jose.verifyJsonWithKeys importedVerificationKeys issuedJwt.compact with
  | .ok payload =>
      unless payload == jwtPayload do
        throw <| IO.userError "JWK-imported key changed the JWT payload"
  | .error message =>
      throw <| IO.userError s!"JWK-imported key rejected the JWT: {message}"
  let nextRsaKey ←
    interpreter.handler.run
      (PddCrypto.Service.Effect.generateSigningKey .rsaSha256)
  let nextSigningKey : PddCrypto.Jose.AnySigningKey :=
    { algorithm := .rsaSha256, key := nextRsaKey }
  let rotatingRing ←
    match ring.addKey nextSigningKey >>= (·.activate nextRsaKey.identifier) with
    | .ok ring => pure ring
    | .error message =>
        throw <| IO.userError s!"key rotation failed: {message}"
  let rotatedJwt ←
    match ← PddCore.runEffect interpreter.handler <|
        rotatingRing.signJson jwtPayload with
    | .ok issued => pure issued
    | .error message =>
        throw <| IO.userError s!"active-key JWT signing failed: {message}"
  unless rotatedJwt.algorithm == .rsaSha256 do
    throw <| IO.userError "rotated key ring selected the wrong algorithm"
  match ← PddCore.runEffect interpreter.handler <|
      PddCrypto.Jose.verifyJsonWithKeys
        rotatingRing.verificationKeys issuedJwt.compact with
  | .ok _ => pure ()
  | .error message =>
      throw <| IO.userError s!"rotation stopped accepting the retained key: {message}"
  match ← PddCore.runEffect interpreter.handler <|
      PddCrypto.Jose.verifyJsonWithKeys
        rotatingRing.verificationKeys rotatedJwt.compact with
  | .ok _ => pure ()
  | .error message =>
      throw <| IO.userError s!"rotation rejected the active key: {message}"
  if (rotatingRing.retire nextRsaKey.identifier).isOk then
    throw <| IO.userError "key ring retired its active signing key"
  let retiredRing ←
    match rotatingRing.retire rsaKey.identifier with
    | .ok ring => pure ring
    | .error message =>
        throw <| IO.userError s!"old-key retirement failed: {message}"
  match ← PddCore.runEffect interpreter.handler <|
      PddCrypto.Jose.verifyJsonWithKeys retiredRing.verificationKeys issuedJwt.compact with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "retired key still verified an old JWT"
  let claims : PddCrypto.Jwt.RegisteredClaims :=
    { issuer := some "https://issuer.example"
      subject := some "subject"
      audience := ["client-id"]
      expirationTime := some 1100
      notBefore := some 900
      issuedAt := some 1000
      jwtId := some "token-1" }
  let claimsJson ←
    match claims.toJson [("nonce", .str "nonce-1")] with
    | .ok json => pure json
    | .error message =>
        throw <| IO.userError s!"JWT claim rendering failed: {message}"
  let claimsToken ←
    match ← PddCore.runEffect interpreter.handler <|
        rotatingRing.signJson claimsJson with
    | .ok issued => pure issued
    | .error message =>
        throw <| IO.userError s!"registered-claims JWT signing failed: {message}"
  let requirements : PddCrypto.Jwt.ValidationRequirements :=
    { acceptedAlgorithms := [.rsaSha256]
      expectedIssuer := some "https://issuer.example"
      acceptedAudiences := ["client-id"]
      requireSubject := true
      clockSkewSeconds := 5
      maximumAgeSeconds := some 100 }
  match ← PddCore.runEffect interpreter.handler <|
      PddCrypto.Jwt.verifyAndValidateWithKeys
        rotatingRing.verificationKeys claimsToken.compact requirements 1050 with
  | .ok validated =>
      unless validated.registered = claims do
        throw <| IO.userError "JWT validation changed registered claims"
  | .error message =>
      throw <| IO.userError s!"valid registered claims were rejected: {message}"
  match ← PddCore.runEffect interpreter.handler <|
      PddCrypto.Jwt.verifyAndValidateWithKeys
        rotatingRing.verificationKeys claimsToken.compact requirements 1200 with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "expired JWT was accepted"
  let invalidRequirements := { requirements with acceptedAlgorithms := [] }
  match ← PddCore.runEffect interpreter.handler <|
      PddCrypto.Jwt.verifyAndValidateWithKeys
        rotatingRing.verificationKeys claimsToken.compact invalidRequirements 1050 with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "invalid JWT requirements were accepted"
  if (claims.toJson [("iss", .str "replacement")]).isOk then
    throw <| IO.userError "private JWT claim replaced a registered claim"
  let criticalHeader :=
    PddCrypto.Encoding.encodeBase64Url
      "{\"alg\":\"RS256\",\"kid\":\"key\",\"crit\":[\"unsupported\"]}".toUTF8
  if (PddCrypto.Jose.parseCompact (criticalHeader ++ ".e30.AA")).isOk then
    throw <| IO.userError "unsupported critical JWS header was accepted"
