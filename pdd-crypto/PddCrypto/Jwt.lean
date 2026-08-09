import PddCrypto.Jose

namespace PddCrypto.Jwt

structure RegisteredClaims where
  issuer : Option String := none
  subject : Option String := none
  audience : List String := []
  expirationTime : Option Nat := none
  notBefore : Option Nat := none
  issuedAt : Option Nat := none
  jwtId : Option String := none
deriving DecidableEq, Repr

def reservedClaimNames : List String :=
  ["iss", "sub", "aud", "exp", "nbf", "iat", "jti"]

private def parseAudience : Lean.Json -> Except String (List String)
  | .str audience =>
      if audience.isEmpty then throw "JWT `aud` must not be empty"
      else pure [audience]
  | .arr audiences => do
      if audiences.isEmpty then
        throw "JWT `aud` array must not be empty"
      let values ← audiences.toList.mapM Lean.Json.getStr?
      if values.any String.isEmpty then
        throw "JWT `aud` values must not be empty"
      pure values
  | _ => throw "JWT `aud` must be a string or an array of strings"

def RegisteredClaims.fromJson
    (json : Lean.Json) : Except String RegisteredClaims := do
  let object ← json.getObj?
  let issuer ←
    match object.get? "iss" with
    | none => pure none
    | some value => some <$> value.getStr?
  let subject ←
    match object.get? "sub" with
    | none => pure none
    | some value => some <$> value.getStr?
  let audience ←
    match object.get? "aud" with
    | none => pure []
    | some value => parseAudience value
  let expirationTime ←
    match object.get? "exp" with
    | none => pure none
    | some value => some <$> value.getNat?
  let notBefore ←
    match object.get? "nbf" with
    | none => pure none
    | some value => some <$> value.getNat?
  let issuedAt ←
    match object.get? "iat" with
    | none => pure none
    | some value => some <$> value.getNat?
  let jwtId ←
    match object.get? "jti" with
    | none => pure none
    | some value => some <$> value.getStr?
  if issuer.map String.isEmpty |>.getD false then
    throw "JWT `iss` must not be empty"
  if subject.map String.isEmpty |>.getD false then
    throw "JWT `sub` must not be empty"
  if jwtId.map String.isEmpty |>.getD false then
    throw "JWT `jti` must not be empty"
  pure
    { issuer, subject, audience, expirationTime, notBefore, issuedAt, jwtId }

def RegisteredClaims.toJson
    (claims : RegisteredClaims)
    (privateClaims : List (String × Lean.Json) := []) :
    Except String Lean.Json := do
  if claims.issuer.map String.isEmpty |>.getD false then
    throw "JWT `iss` must not be empty"
  if claims.subject.map String.isEmpty |>.getD false then
    throw "JWT `sub` must not be empty"
  if claims.audience.any String.isEmpty then
    throw "JWT `aud` values must not be empty"
  if claims.jwtId.map String.isEmpty |>.getD false then
    throw "JWT `jti` must not be empty"
  let privateNames := privateClaims.map Prod.fst
  if privateNames.any String.isEmpty then
    throw "private JWT claim names must not be empty"
  unless privateNames.eraseDups.length = privateNames.length do
    throw "private JWT claim names must be unique"
  if privateNames.any reservedClaimNames.contains then
    throw "private JWT claims must not replace registered claims"
  let registered :=
    (match claims.issuer with
      | none => []
      | some issuer => [("iss", Lean.Json.str issuer)]) ++
    (match claims.subject with
      | none => []
      | some subject => [("sub", Lean.Json.str subject)]) ++
    (match claims.audience with
      | [] => []
      | [audience] => [("aud", Lean.Json.str audience)]
      | audiences =>
          [("aud", Lean.Json.arr <|
            (audiences.map Lean.Json.str).toArray)]) ++
    (match claims.expirationTime with
      | none => []
      | some value =>
          [("exp", Lean.Json.num (Lean.JsonNumber.fromNat value))]) ++
    (match claims.notBefore with
      | none => []
      | some value =>
          [("nbf", Lean.Json.num (Lean.JsonNumber.fromNat value))]) ++
    (match claims.issuedAt with
      | none => []
      | some value =>
          [("iat", Lean.Json.num (Lean.JsonNumber.fromNat value))]) ++
    (match claims.jwtId with
      | none => []
      | some jwtId => [("jti", Lean.Json.str jwtId)])
  pure <| Lean.Json.mkObj (registered ++ privateClaims)

structure ValidationRequirements where
  acceptedAlgorithms : List PddCrypto.SignatureAlgorithm
  expectedIssuer : Option String := none
  acceptedAudiences : List String := []
  requireExpiration : Bool := true
  requireSubject : Bool := false
  clockSkewSeconds : Nat := 0
  maximumAgeSeconds : Option Nat := none
deriving DecidableEq, Repr

def ValidationRequirements.validBool
    (requirements : ValidationRequirements) : Bool :=
  !requirements.acceptedAlgorithms.isEmpty
  && requirements.acceptedAlgorithms.eraseDups.length =
      requirements.acceptedAlgorithms.length
  && !(requirements.expectedIssuer.map String.isEmpty |>.getD false)
  && !requirements.acceptedAudiences.any String.isEmpty
  && requirements.acceptedAudiences.eraseDups.length =
      requirements.acceptedAudiences.length

inductive ValidationError where
  | invalidRequirements
  | algorithmRejected
  | issuerMismatch
  | audienceMismatch
  | subjectRequired
  | expirationRequired
  | expired
  | notYetValid
  | issuedInFuture
  | issuedAtRequired
  | maximumAgeExceeded
deriving DecidableEq, Repr

def RegisteredClaims.validate
    (claims : RegisteredClaims)
    (requirements : ValidationRequirements)
    (now : Nat) : Except ValidationError Unit := do
  unless requirements.validBool do
    throw .invalidRequirements
  match requirements.expectedIssuer with
  | none => pure ()
  | some expected =>
      unless claims.issuer = some expected do
        throw .issuerMismatch
  unless requirements.acceptedAudiences.isEmpty do
    unless claims.audience.any requirements.acceptedAudiences.contains do
      throw .audienceMismatch
  if requirements.requireSubject && claims.subject.isNone then
    throw .subjectRequired
  match claims.expirationTime with
  | none =>
      if requirements.requireExpiration then
        throw .expirationRequired
  | some expiration =>
      unless now < expiration + requirements.clockSkewSeconds do
        throw .expired
  match claims.notBefore with
  | none => pure ()
  | some notBefore =>
      unless notBefore <= now + requirements.clockSkewSeconds do
        throw .notYetValid
  match claims.issuedAt with
  | none => pure ()
  | some issuedAt =>
      unless issuedAt <= now + requirements.clockSkewSeconds do
        throw .issuedInFuture
  match requirements.maximumAgeSeconds, claims.issuedAt with
  | none, _ => pure ()
  | some _, none => throw .issuedAtRequired
  | some maximumAge, some issuedAt =>
      unless now <= issuedAt + maximumAge + requirements.clockSkewSeconds do
        throw .maximumAgeExceeded

def RegisteredClaims.AcceptedAt
    (claims : RegisteredClaims)
    (requirements : ValidationRequirements)
    (now : Nat) : Prop :=
  match claims.validate requirements now with
  | .ok () => True
  | .error _ => False

instance
    (claims : RegisteredClaims)
    (requirements : ValidationRequirements)
    (now : Nat) : Decidable (claims.AcceptedAt requirements now) := by
  unfold RegisteredClaims.AcceptedAt
  split <;> infer_instance

structure ValidatedClaims where
  header : PddCrypto.Jose.Header
  registered : RegisteredClaims
  payload : Lean.Json

def verifyAndValidateWithKeys
    (keys : List PddCrypto.Jose.AnyVerificationKey)
    (source : String)
    (requirements : ValidationRequirements)
    (now : Nat) :
    PddCrypto.Service.M (Except String ValidatedClaims) := do
  let parsed ←
    match PddCrypto.Jose.parseCompact source with
    | .ok parsed => pure (some parsed)
    | .error _ => pure none
  match parsed with
  | none => pure (.error "JWT compact serialization is invalid")
  | some parsed =>
      unless requirements.validBool do
        return .error s!"JWT claims rejected: {repr ValidationError.invalidRequirements}"
      unless requirements.acceptedAlgorithms.contains parsed.header.algorithm do
        return .error s!"JWT claims rejected: {repr ValidationError.algorithmRejected}"
      match ← PddCrypto.Jose.verifyJsonWithKeys keys source with
      | .error message => pure (.error message)
      | .ok payload =>
          match RegisteredClaims.fromJson payload with
          | .error message => pure (.error message)
          | .ok registered =>
              match registered.validate requirements now with
              | .error failure =>
                  pure (.error s!"JWT claims rejected: {repr failure}")
              | .ok () =>
                  pure (.ok { header := parsed.header, registered, payload })

end PddCrypto.Jwt
