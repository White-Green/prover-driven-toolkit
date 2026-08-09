import Base64
import Std.Http

namespace PddHttpProfile

namespace Authorization

def headerName : Std.Http.Header.Name :=
  .mk "authorization"

inductive BearerHeader where
  | absent
  | malformed
  | carrier (value : String)
deriving DecidableEq, Repr

structure BasicCredentials where
  username : String
  password : String
deriving DecidableEq, Repr

inductive Header where
  | absent
  | malformed
  | bearer (value : String)
  | basic (credentials : BasicCredentials)
deriving DecidableEq, Repr

def isBearerTokenCharacter (character : Char) : Bool :=
  let code := character.toNat
  (0x41 ≤ code && code ≤ 0x5a) ||
    (0x61 ≤ code && code ≤ 0x7a) ||
    (0x30 ≤ code && code ≤ 0x39) ||
    character = '-' || character = '.' || character = '_' ||
    character = '~' || character = '+' || character = '/'

def isBearerCarrier (source : String) : Bool :=
  let rec loop (hasTokenCharacter padding : Bool) : List Char -> Bool
    | [] => hasTokenCharacter
    | character :: rest =>
        if character = '=' then
          loop hasTokenCharacter true rest
        else if padding || !isBearerTokenCharacter character then
          false
        else
          loop true false rest
  loop false false source.toList

def parseBearerHeader (source : String) : BearerHeader :=
  let fields :=
    source.trimAscii.toString
      |>.split (· = ' ')
      |>.filter (fun field => !field.isEmpty)
      |>.toList
      |>.map (·.toString)
  match fields with
  | [scheme, carrier] =>
      if scheme.toLower = "bearer" && isBearerCarrier carrier then
        .carrier carrier
      else
        .malformed
  | _ => .malformed

private def isBase64Character (character : Char) : Bool :=
  character.isAlphanum || character = '+' || character = '/'

private def isPaddedBase64 (source : String) : Bool :=
  let rec loop (padding : Nat) : List Char -> Bool
    | [] => padding ≤ 2
    | character :: rest =>
        if character = '=' then
          loop (padding + 1) rest
        else if padding != 0 || !isBase64Character character then
          false
        else
          loop 0 rest
  !source.isEmpty && source.length % 4 == 0 && loop 0 source.toList

private def splitBasicCredentials (source : String) : Option BasicCredentials :=
  match source.splitOn ":" with
  | [] | [_] => none
  | username :: passwordParts =>
      some { username := username, password := String.intercalate ":" passwordParts }

def parseHeader (source : String) : Header :=
  let fields :=
    source.trimAscii.toString
      |>.split (· = ' ')
      |>.filter (fun field => !field.isEmpty)
      |>.toList
      |>.map (·.toString)
  match fields with
  | [scheme, payload] =>
      if scheme.toLower = "bearer" then
        if isBearerCarrier payload then .bearer payload else .malformed
      else if scheme.toLower = "basic" then
        if !isPaddedBase64 payload then
          .malformed
        else
          match Base64.decode payload with
          | some bytes =>
              if Base64.encode bytes != payload then
                .malformed
              else
                match String.fromUTF8? bytes >>= splitBasicCredentials with
                | some credentials => .basic credentials
                | none => .malformed
          | none => .malformed
      else
        .malformed
  | _ => .malformed

def header (headers : Std.Http.Headers) : Header :=
  match headers.getAll? headerName with
  | none => .absent
  | some values =>
      match values.toList.map toString with
      | [source] => parseHeader source
      | _ => .malformed

/--
Duplicate Authorization headers are rejected. This prevents a proxy and the
application from selecting different credentials from the same request.
-/
def bearerHeader (headers : Std.Http.Headers) : BearerHeader :=
  match header headers with
  | .absent => .absent
  | .bearer value => .carrier value
  | .basic _ | .malformed => .malformed

end Authorization

end PddHttpProfile
