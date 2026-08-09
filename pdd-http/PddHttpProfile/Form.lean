import Lean.Data.Json.Parser
import Std.Http

namespace PddHttpProfile.Form

inductive ScalarKind where
  | string
  | integer
  | number
  | boolean
deriving DecidableEq, Repr

structure Field where
  name : String
  kind : ScalarKind
deriving DecidableEq, Repr

private def hexDigit (value : UInt8) : Char :=
  if value < 10 then
    Char.ofNat ('0'.toNat + value.toNat)
  else
    Char.ofNat ('A'.toNat + value.toNat - 10)

private def isUnreservedByte (byte : UInt8) : Bool :=
  let value := byte.toNat
  (0x41 ≤ value && value ≤ 0x5a) ||
    (0x61 ≤ value && value ≤ 0x7a) ||
    (0x30 ≤ value && value ≤ 0x39) ||
    byte = '-'.toNat.toUInt8 || byte = '.'.toNat.toUInt8 ||
    byte = '_'.toNat.toUInt8 || byte = '~'.toNat.toUInt8

/-- Canonical application/x-www-form-urlencoded component encoding. -/
def encodeComponent (source : String) : String :=
  String.ofList <| source.toUTF8.data.toList.flatMap fun byte =>
    if isUnreservedByte byte then
      [Char.ofNat byte.toNat]
    else if byte = ' '.toNat.toUInt8 then
      ['+']
    else
      ['%', hexDigit (byte >>> 4), hexDigit (byte &&& 0x0f)]

def isContentType (value : Std.Http.Header.Value) : Bool :=
  let mediaType :=
    (value.value.splitOn ";").head?.getD ""
      |>.trimAscii
      |>.toString
      |>.toLower
  mediaType == "application/x-www-form-urlencoded"

def requireContentType (headers : Std.Http.Headers) : Except String Unit := do
  match headers.getAll? Std.Http.Header.Name.contentType with
  | none =>
      throw "missing Content-Type: application/x-www-form-urlencoded"
  | some values =>
      match values.toList with
      | [value] =>
          unless isContentType value do
            throw "Content-Type must be application/x-www-form-urlencoded"
      | _ =>
          throw "request must contain exactly one Content-Type header"

def requireRequestBody
    (headers : Std.Http.Headers)
    (source : String) : Except String Unit := do
  requireContentType headers
  if source.isEmpty then
    throw "request body is required"

private def parseQuery (source : String) : Except String Std.Http.URI.Query := do
  if source.isEmpty then
    pure #[]
  else
    match Std.Http.RequestTarget.parse? ("/?" ++ source) with
    | some (.originForm _ (some query)) => pure query
    | _ => throw "malformed application/x-www-form-urlencoded body"

private def decodeParameter
    (entry : Std.Http.URI.EncodedQueryParam ×
      Option Std.Http.URI.EncodedQueryParam) :
    Except String (String × String) := do
  let name ←
    match entry.fst.decode with
    | some name => pure name
    | none => throw "form parameter name is not valid UTF-8"
  let value ←
    match entry.snd with
    | none => pure ""
    | some encoded =>
        match encoded.decode with
        | some value => pure value
        | none => throw s!"form parameter `{name}` is not valid UTF-8"
  pure (name, value)

def parse (source : String) : Except String (List (String × String)) := do
  let query ← parseQuery source
  query.toArray.toList.mapM decodeParameter

private def scalarJson
    (name value : String)
    (kind : ScalarKind) : Except String Lean.Json := do
  match kind with
  | .string => pure (.str value)
  | .integer | .number | .boolean =>
      (Lean.Json.parse value).mapError fun message =>
        s!"invalid form parameter `{name}`: {message}"

def objectJson
    (source : String)
    (fields : List Field) : Except String Lean.Json := do
  let values ← parse source
  let names := values.map Prod.fst
  for name in names do
    unless fields.any (fun field => field.name == name) do
      throw s!"unknown form parameter `{name}`"
  for field in fields do
    let occurrences := values.filter fun entry => entry.fst == field.name
    if occurrences.length > 1 then
      throw s!"form parameter `{field.name}` must occur at most once"
  let pairs ← fields.filterMapM fun field => do
    match values.find? fun entry => entry.fst == field.name with
    | none => pure none
    | some (_, value) =>
        pure <| some (field.name, ← scalarJson field.name value field.kind)
  pure (Lean.Json.mkObj pairs)

end PddHttpProfile.Form
