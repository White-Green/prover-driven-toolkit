import Std.Http

namespace PddHttpProfile

/-- Preserve validated output verbatim, including credential carriers. Fall
back to the standard HTTP parser for values needing whitespace normalization. -/
def responseHeaderValue? (value : String) : Option Std.Http.Header.Value :=
  if valid : Std.Http.Header.IsValidHeaderValue value then
    some ⟨value, valid⟩
  else
    Std.Http.Header.Value.ofString? value

theorem responseHeaderValue?_of_valid {value : String}
    (valid : Std.Http.Header.IsValidHeaderValue value) :
    responseHeaderValue? value = some ⟨value, valid⟩ := by
  unfold responseHeaderValue?
  rw [dif_pos valid]

namespace Cookie

def cookieHeaderName : Std.Http.Header.Name :=
  .mk "cookie"

def setCookieHeaderName : Std.Http.Header.Name :=
  .mk "set-cookie"

inductive SameSite where
  | strict
  | lax
  | none
deriving DecidableEq, Repr

def SameSite.render : SameSite -> String
  | .strict => "Strict"
  | .lax => "Lax"
  | .none => "None"

structure SetCookieOptions where
  path : Option String := some "/"
  domain : Option String := none
  maxAge : Option Nat := none
  httpOnly : Bool := true
  secure : Bool := true
  sameSite : Option SameSite := some .lax
deriving Repr

def splitNameValue (source : String) : Option (String × String) :=
  match source.splitOn "=" with
  | [] => none
  | name :: rest =>
      let name := name.trimAscii.toString
      let value := String.join (rest.intersperse "=") |>.trimAscii.toString
      if name.isEmpty || rest.isEmpty then
        none
      else
        some (name, value)

def isCookieName (name : String) : Bool :=
  decide (Std.Http.Header.IsValidHeaderName name)

def isCookieOctet (char : Char) : Bool :=
  let code := char.toNat
  code == 0x21 ||
    (0x23 ≤ code && code ≤ 0x2b) ||
    (0x2d ≤ code && code ≤ 0x3a) ||
    (0x3c ≤ code && code ≤ 0x5b) ||
    (0x5d ≤ code && code ≤ 0x7e)

def isCookieValue (value : String) : Bool :=
  value.toList.all isCookieOctet

def isSafeAttributeValue (value : String) : Bool :=
  !value.isEmpty && value.toList.all fun char =>
    let code := char.toNat
    0x20 ≤ code && code < 0x7f && char != ';'

def parseCookieHeader (source : String) : List (String × String) :=
  source.splitOn ";" |>.filterMap splitNameValue

def cookieValuesFor
    (cookies : List (String × String))
    (name : String) :
    List String :=
  cookies.filterMap fun pair =>
    if pair.fst = name then some pair.snd else none

def headerValues (headers : Std.Http.Headers) (name : Std.Http.Header.Name) :
    List String :=
  match headers.getAll? name with
  | none => []
  | some values => values.toList.map toString

def parseCookieHeaders : List String -> List (String × String)
  | [] => []
  | header :: rest => parseCookieHeader header ++ parseCookieHeaders rest

def cookieValues (headers : Std.Http.Headers) : List (String × String) :=
  parseCookieHeaders (headerValues headers cookieHeaderName)

def renderAttribute (name : String) (value : Option String := none) : String :=
  match value with
  | none => name
  | some value => name ++ "=" ++ value

def renderSetCookie
    (name value : String)
    (options : SetCookieOptions := {}) :
    Except String String := do
  unless isCookieName name do
    throw "invalid cookie name"
  unless isCookieValue value do
    throw "invalid cookie value"
  match options.sameSite with
  | some .none =>
      unless options.secure do
        throw "SameSite=None cookies must also set Secure"
  | _ => pure ()
  for path in options.path do
    unless isSafeAttributeValue path do
      throw "invalid cookie Path attribute"
  for domain in options.domain do
    unless isSafeAttributeValue domain do
      throw "invalid cookie Domain attribute"
  let attrs :=
    [some s!"{name}={value}",
     options.path.map (fun path => renderAttribute "Path" (some path)),
     options.domain.map (fun domain => renderAttribute "Domain" (some domain)),
     options.maxAge.map (fun maxAge => renderAttribute "Max-Age" (some (toString maxAge))),
     if options.httpOnly then some (renderAttribute "HttpOnly") else none,
     if options.secure then some (renderAttribute "Secure") else none,
     options.sameSite.map (fun sameSite => renderAttribute "SameSite" (some sameSite.render))]
      |>.filterMap id
  pure (String.intercalate "; " attrs)

def setCookieHeader (name value : String) (options : SetCookieOptions := {}) :
    Except String (Std.Http.Header.Name × Std.Http.Header.Value) := do
  let rendered ← renderSetCookie name value options
  match responseHeaderValue? rendered with
  | some headerValue => pure (setCookieHeaderName, headerValue)
  | none => throw "rendered Set-Cookie value is not a valid HTTP header value"

def clearCookieHeader (name : String) (options : SetCookieOptions := {}) :
    Except String (Std.Http.Header.Name × Std.Http.Header.Value) :=
  let options := { options with maxAge := some 0 }
  setCookieHeader name "" options

structure CredentialPolicy (Operation : Type) where
  name : String
  options : SetCookieOptions := {}
  setOn : Operation -> Bool
  clearOn : Operation -> Bool

def CredentialPolicy.headers
    (policy : CredentialPolicy Operation)
    (operation : Operation)
    (value : Option String) :
    Except String (List (Std.Http.Header.Name × Std.Http.Header.Value)) :=
  if policy.setOn operation then
    match value with
    | some carrier => return [← setCookieHeader policy.name carrier policy.options]
    | none => pure []
  else if policy.clearOn operation then
    return [← clearCookieHeader policy.name policy.options]
  else
    pure []

end Cookie

end PddHttpProfile
