import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import PddCrypto.Service

namespace PddCrypto.Jose

structure RsaJwk where
  keyId : String
  publicKey : PddCrypto.RsaPublicKey
deriving DecidableEq

def RsaJwk.toJson (key : RsaJwk) : Lean.Json :=
  Lean.Json.mkObj [
    ("kty", .str "RSA"),
    ("use", .str "sig"),
    ("alg", .str "RS256"),
    ("kid", .str key.keyId),
    ("n", .str (PddCrypto.Encoding.encodeBase64Url key.publicKey.modulus)),
    ("e", .str (PddCrypto.Encoding.encodeBase64Url key.publicKey.exponent))
  ]

def RsaJwk.fromJson (json : Lean.Json) : Except String RsaJwk := do
  let _ ← json.getObj?
  let kty ← (← json.getObjVal? "kty").getStr?
  unless kty = "RSA" do
    throw "JWK `kty` must be `RSA`"
  let use ← (← json.getObjVal? "use").getStr?
  unless use = "sig" do
    throw "JWK `use` must be `sig`"
  let algorithm ← (← json.getObjVal? "alg").getStr?
  unless algorithm = "RS256" do
    throw "JWK `alg` must be `RS256`"
  let keyId ← (← json.getObjVal? "kid").getStr?
  if keyId.isEmpty then
    throw "JWK `kid` must not be empty"
  let modulusText ← (← json.getObjVal? "n").getStr?
  let exponentText ← (← json.getObjVal? "e").getStr?
  let modulus ← PddCrypto.Encoding.decodeBase64Url modulusText
  let exponent ← PddCrypto.Encoding.decodeBase64Url exponentText
  let publicKey : PddCrypto.RsaPublicKey := { modulus, exponent }
  unless decide publicKey.Valid do
    throw "JWK RSA public key is outside the accepted profile"
  pure { keyId, publicKey }

def RsaJwk.verificationKey
    (key : RsaJwk) :
    Except String
      (PddCrypto.Service.VerificationKeyHandle .rsaSha256) :=
  PddCrypto.Service.VerificationKeyHandle.ofRsaPublicKey
    key.keyId key.publicKey

structure JwkSet where
  keys : List RsaJwk
deriving DecidableEq

def JwkSet.Valid (set : JwkSet) : Prop :=
  (set.keys.map (·.keyId)).Nodup
  ∧ ∀ key, key ∈ set.keys -> key.publicKey.Valid

def JwkSet.create (keys : List RsaJwk) : Except String JwkSet := do
  let keyIds := keys.map (·.keyId)
  unless keyIds.eraseDups.length = keyIds.length do
    throw "JWK Set key identifiers must be unique"
  for key in keys do
    if key.keyId.isEmpty then
      throw "JWK Set key identifiers must not be empty"
    unless decide key.publicKey.Valid do
      throw s!"JWK `{key.keyId}` is outside the accepted RSA profile"
  pure { keys }

def JwkSet.toJson (set : JwkSet) : Lean.Json :=
  Lean.Json.mkObj [
    ("keys", .arr (set.keys.map RsaJwk.toJson).toArray)
  ]

def JwkSet.render (set : JwkSet) : String :=
  Lean.Json.compress set.toJson

def JwkSet.fromJson (json : Lean.Json) : Except String JwkSet := do
  let values ← (← json.getObjVal? "keys").getArr?
  JwkSet.create (← values.toList.mapM RsaJwk.fromJson)

def JwkSet.verificationKeys
    (set : JwkSet) :
    Except String
      (List (PddCrypto.Service.VerificationKeyHandle .rsaSha256)) :=
  set.keys.mapM RsaJwk.verificationKey

structure Header where
  algorithm : PddCrypto.SignatureAlgorithm
  keyId : String
  typ : Option String := none
deriving DecidableEq

def Header.toJson (header : Header) : Lean.Json :=
  Lean.Json.mkObj <|
    [("alg", .str header.algorithm.joseName), ("kid", .str header.keyId)] ++
      match header.typ with
      | none => []
      | some typ => [("typ", .str typ)]

def Header.fromJson (json : Lean.Json) : Except String Header := do
  let object ← json.getObj?
  if object.get? "crit" |>.isSome then
    throw "JWS critical protected-header extensions are unsupported"
  match object.get? "b64" with
  | none | some (.bool true) => pure ()
  | some (.bool false) =>
      throw "JWS unencoded payloads are unsupported"
  | some _ => throw "JWS `b64` must be a boolean"
  let algorithmText ← (← json.getObjVal? "alg").getStr?
  let algorithm ←
    match algorithmText with
    | "HS256" => pure PddCrypto.SignatureAlgorithm.hmacSha256
    | "RS256" => pure PddCrypto.SignatureAlgorithm.rsaSha256
    | other => throw s!"unsupported JWS algorithm `{other}`"
  let keyId ← (← json.getObjVal? "kid").getStr?
  if keyId.isEmpty then
    throw "JWS `kid` must not be empty"
  let typ ←
    match object.get? "typ" with
    | none => pure none
    | some value => some <$> value.getStr?
  pure { algorithm, keyId, typ }

structure ParsedCompact where
  header : Header
  protectedSegment : String
  payloadSegment : String
  payload : ByteArray
  signature : ByteArray

def parseCompact (source : String) : Except String ParsedCompact := do
  let parts := source.splitOn "."
  let (protectedSegment, payloadSegment, signatureSegment) ←
    match parts with
    | [protectedSegment, payloadSegment, signatureSegment] =>
        pure (protectedSegment, payloadSegment, signatureSegment)
    | _ => throw "JWS Compact Serialization must contain exactly three segments"
  let protectedBytes ← PddCrypto.Encoding.decodeBase64Url protectedSegment
  let protectedJsonText ←
    match String.fromUTF8? protectedBytes with
    | some value => pure value
    | none => throw "JWS protected header is not valid UTF-8"
  let protectedJson ← Lean.Json.parse protectedJsonText
  let header ← Header.fromJson protectedJson
  let payload ← PddCrypto.Encoding.decodeBase64Url payloadSegment
  let signature ← PddCrypto.Encoding.decodeBase64Url signatureSegment
  pure { header, protectedSegment, payloadSegment, payload, signature }

def signingInput (protectedSegment payloadSegment : String) : ByteArray :=
  (protectedSegment ++ "." ++ payloadSegment).toUTF8

structure IssuedCompact (algorithm : PddCrypto.SignatureAlgorithm) where
  header : Header
  payload : ByteArray
  issuedSignature : PddCrypto.Service.IssuedSignature algorithm
  compact : String

def signCompact
    (key : PddCrypto.Service.SigningKeyHandle algorithm)
    (payload : ByteArray)
    (typ : Option String := none) :
    PddCrypto.Service.M (IssuedCompact algorithm) := do
  let header : Header :=
    { algorithm, keyId := key.identifier, typ }
  let protectedSegment :=
    PddCrypto.Encoding.encodeBase64Url
      (Lean.Json.compress header.toJson).toUTF8
  let payloadSegment := PddCrypto.Encoding.encodeBase64Url payload
  let input := signingInput protectedSegment payloadSegment
  let issuedSignature ← PddCrypto.Service.sign key input
  let signatureSegment :=
    PddCrypto.Encoding.encodeBase64Url issuedSignature.signature.bytes
  pure
    { header, payload, issuedSignature
      compact := protectedSegment ++ "." ++ payloadSegment ++ "." ++
        signatureSegment }

def signJson
    (key : PddCrypto.Service.SigningKeyHandle algorithm)
    (payload : Lean.Json)
    (typ : Option String := some "JWT") :
    PddCrypto.Service.M (IssuedCompact algorithm) :=
  signCompact key (Lean.Json.compress payload).toUTF8 typ

def verifyCompact
    (key : PddCrypto.Service.VerificationKeyHandle algorithm)
    (source : String) :
    PddCrypto.Service.M (Except String ByteArray) := do
  match parseCompact source with
  | .error message => pure (.error message)
  | .ok parsed =>
      if parsed.header.algorithm != algorithm then
        pure (.error "JWS algorithm does not match the selected key")
      else if parsed.header.keyId != key.identifier then
        pure (.error "JWS key identifier does not match the selected key")
      else
        match PddCrypto.Signature.ofBytes? algorithm parsed.signature with
        | none => pure (.error "JWS signature has an invalid size")
        | some signature =>
            let accepted ← PddCrypto.Service.verifySignature key
              (signingInput parsed.protectedSegment parsed.payloadSegment)
              signature
            if accepted then pure (.ok parsed.payload)
            else pure (.error "JWS signature verification failed")

structure AnySigningKey where
  algorithm : PddCrypto.SignatureAlgorithm
  key : PddCrypto.Service.SigningKeyHandle algorithm

structure AnyVerificationKey where
  algorithm : PddCrypto.SignatureAlgorithm
  key : PddCrypto.Service.VerificationKeyHandle algorithm

def JwkSet.anyVerificationKeys
    (set : JwkSet) : Except String (List AnyVerificationKey) := do
  let keys ← set.verificationKeys
  pure <| keys.map fun key =>
    { algorithm := .rsaSha256, key }

def AnySigningKey.verificationKey (key : AnySigningKey) : AnyVerificationKey :=
  { algorithm := key.algorithm
    key := key.key.verificationKey }

structure SigningKeyRing where
  private mk ::
  activeKeyId : String
  keys : List AnySigningKey

def SigningKeyRing.create
    (activeKeyId : String)
    (keys : List AnySigningKey) : Except String SigningKeyRing := do
  let identifiers := keys.map (·.key.identifier)
  unless identifiers.eraseDups.length = identifiers.length do
    throw "signing key-ring identifiers must be unique"
  unless identifiers.contains activeKeyId do
    throw "active signing key is not present in the key ring"
  pure ⟨activeKeyId, keys⟩

def SigningKeyRing.activeKey? (ring : SigningKeyRing) : Option AnySigningKey :=
  ring.keys.find? fun key => key.key.identifier == ring.activeKeyId

def SigningKeyRing.verificationKeys
    (ring : SigningKeyRing) : List AnyVerificationKey :=
  ring.keys.map AnySigningKey.verificationKey

def AnyVerificationKey.rsaJwk? (key : AnyVerificationKey) : Option RsaJwk :=
  match key.algorithm with
  | .hmacSha256 => none
  | .rsaSha256 =>
      key.key.rsaPublicKey?.map fun publicKey =>
        { keyId := key.key.identifier, publicKey }

def SigningKeyRing.jwkSet (ring : SigningKeyRing) : Except String JwkSet :=
  JwkSet.create <|
    ring.verificationKeys.filterMap AnyVerificationKey.rsaJwk?

def SigningKeyRing.addKey
    (ring : SigningKeyRing)
    (key : AnySigningKey) : Except String SigningKeyRing :=
  SigningKeyRing.create ring.activeKeyId (key :: ring.keys)

def SigningKeyRing.activate
    (ring : SigningKeyRing)
    (keyId : String) : Except String SigningKeyRing :=
  SigningKeyRing.create keyId ring.keys

def SigningKeyRing.retire
    (ring : SigningKeyRing)
    (keyId : String) : Except String SigningKeyRing := do
  if keyId = ring.activeKeyId then
    throw "the active signing key cannot be retired"
  unless ring.keys.any fun key => key.key.identifier == keyId do
    throw "the signing key to retire is not present in the key ring"
  SigningKeyRing.create ring.activeKeyId <|
    ring.keys.filter fun key => key.key.identifier != keyId

structure AnyIssuedCompact where
  algorithm : PddCrypto.SignatureAlgorithm
  issued : IssuedCompact algorithm

def AnyIssuedCompact.compact (issued : AnyIssuedCompact) : String :=
  issued.issued.compact

def SigningKeyRing.signCompact
    (ring : SigningKeyRing)
    (payload : ByteArray)
    (typ : Option String := none) :
    PddCrypto.Service.M (Except String AnyIssuedCompact) := do
  match ring.activeKey? with
  | none => pure (.error "active signing key is unavailable")
  | some key =>
      match key with
      | ⟨.hmacSha256, signingKey⟩ => do
          let issued ← PddCrypto.Jose.signCompact signingKey payload typ
          pure (.ok { algorithm := .hmacSha256, issued })
      | ⟨.rsaSha256, signingKey⟩ => do
          let issued ← PddCrypto.Jose.signCompact signingKey payload typ
          pure (.ok { algorithm := .rsaSha256, issued })

def SigningKeyRing.signJson
    (ring : SigningKeyRing)
    (payload : Lean.Json)
    (typ : Option String := some "JWT") :
    PddCrypto.Service.M (Except String AnyIssuedCompact) :=
  ring.signCompact (Lean.Json.compress payload).toUTF8 typ

def verifyWithKeys
    (keys : List AnyVerificationKey)
    (source : String) :
    PddCrypto.Service.M (Except String ByteArray) := do
  match parseCompact source with
  | .error message => pure (.error message)
  | .ok parsed =>
      match keys.find? fun key => key.key.identifier == parsed.header.keyId with
      | none => pure (.error "JWS references an unknown key identifier")
      | some key =>
          match key.algorithm with
          | .hmacSha256 => verifyCompact key.key source
          | .rsaSha256 => verifyCompact key.key source

def verifyJsonWithKeys
    (keys : List AnyVerificationKey)
    (source : String) :
    PddCrypto.Service.M (Except String Lean.Json) := do
  match ← verifyWithKeys keys source with
  | .error message => pure (.error message)
  | .ok payload =>
      match String.fromUTF8? payload with
      | none => pure (.error "JWT payload is not valid UTF-8")
      | some text => pure (Lean.Json.parse text)

end PddCrypto.Jose
