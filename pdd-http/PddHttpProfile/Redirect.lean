import PddHttpProfile.Form

namespace PddHttpProfile.Redirect

inductive ResponseMode where
  | query
  | fragment
  | formPost
deriving DecidableEq, Repr

inductive Rendered where
  | redirect (location : String)
  | formPost (html : String)
deriving DecidableEq, Repr

private def validateParameters
    (parameters : List (String × String)) : Except String Unit := do
  for (name, _) in parameters do
    if name.isEmpty then
      throw "redirect parameter names must not be empty"
  let names := parameters.map Prod.fst
  unless names.eraseDups.length == names.length do
    throw "redirect parameters must have unique names"

private def parseUri (source : String) : Except String Std.Http.URI :=
  match Std.Http.URI.parse? source with
  | some uri => pure uri
  | none => throw s!"invalid redirect URI `{source}`"

private def decodedQueryNames
    (query : Std.Http.URI.Query) : Except String (List String) :=
  query.toArray.toList.mapM fun entry =>
    match entry.fst.decode with
    | some name => pure name
    | none => throw "redirect URI contains a query name that is not valid UTF-8"

private def encodeParameter
    (entry : String × String) :
    Except String (Std.Http.URI.EncodedQueryParam ×
      Option Std.Http.URI.EncodedQueryParam) := do
  let name ←
    match Std.Http.URI.EncodedQueryParam.fromString?
        (PddHttpProfile.Form.encodeComponent entry.fst) with
    | some name => pure name
    | none => throw "redirect parameter name could not be encoded"
  let value ←
    match Std.Http.URI.EncodedQueryParam.fromString?
        (PddHttpProfile.Form.encodeComponent entry.snd) with
    | some value => pure value
    | none => throw s!"redirect parameter `{entry.fst}` could not be encoded"
  pure (name, some value)

private def appendParameters
    (query : Std.Http.URI.Query)
    (parameters : List (String × String)) :
    Except String Std.Http.URI.Query := do
  let encoded ← parameters.mapM encodeParameter
  pure <| Std.Http.URI.Query.ofList (query.toArray.toList ++ encoded)

def queryLocation
    (target : String)
    (parameters : List (String × String)) : Except String String := do
  validateParameters parameters
  let uri ← parseUri target
  let existingNames ← decodedQueryNames uri.query
  for (name, _) in parameters do
    if existingNames.contains name then
      throw s!"redirect URI already contains query parameter `{name}`"
  let query ← appendParameters uri.query parameters
  pure (toString { uri with query := query })

def fragmentLocation
    (target : String)
    (parameters : List (String × String)) : Except String String := do
  validateParameters parameters
  let uri ← parseUri target
  if uri.fragment.isSome then
    throw "redirect URI already contains a fragment"
  let fragmentQuery ← appendParameters {} parameters
  pure (toString { uri with fragment := some fragmentQuery.toRawString })

private def htmlEscape (source : String) : String :=
  String.join <| source.toList.map fun character =>
    match character with
    | '&' => "&amp;"
    | '<' => "&lt;"
    | '>' => "&gt;"
    | '"' => "&quot;"
    | '\'' => "&#39;"
    | other => String.singleton other

def formPostDocument
    (target : String)
    (parameters : List (String × String)) : Except String String := do
  validateParameters parameters
  let _ ← parseUri target
  let inputs := String.join <| parameters.map fun (name, value) =>
    "<input type=\"hidden\" name=\"" ++ htmlEscape name ++
      "\" value=\"" ++ htmlEscape value ++ "\">"
  pure <|
    "<!doctype html><html><head><meta charset=\"utf-8\">" ++
    "<title>Continue</title></head><body>" ++
    "<form method=\"post\" action=\"" ++ htmlEscape target ++ "\">" ++
    inputs ++ "<noscript><button type=\"submit\">Continue</button></noscript>" ++
    "</form><script>document.forms[0].submit()</script></body></html>"

def render
    (mode : ResponseMode)
    (target : String)
    (parameters : List (String × String)) : Except String Rendered :=
  match mode with
  | .query => .redirect <$> queryLocation target parameters
  | .fragment => .redirect <$> fragmentLocation target parameters
  | .formPost => .formPost <$> formPostDocument target parameters

def locationHeader
    (location : String) :
    Except String (Std.Http.Header.Name × Std.Http.Header.Value) := do
  let _ ← parseUri location
  match Std.Http.Header.Value.ofString? location with
  | some value => pure (.mk "location", value)
  | none => throw "redirect URI cannot be represented as a Location header"

def formPostContentType : String := "text/html; charset=utf-8"

end PddHttpProfile.Redirect
