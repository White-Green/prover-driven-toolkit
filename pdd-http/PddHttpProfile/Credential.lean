import PddHttpProfile.Authorization
import PddHttpProfile.Cookie

namespace PddHttpProfile.Credential

inductive Material where
  | bearer (value : String)
  | cookie (cookieName value : String)
  | basic (username password : String)
deriving DecidableEq, Repr

inductive Presentation where
  | absent
  | malformed
  | present (schemeName : String) (material : Material)
deriving DecidableEq, Repr

inductive Scheme where
  | bearer (schemeName : String)
  | cookie (schemeName cookieName : String)
  | basic (schemeName : String)
deriving DecidableEq, Repr

private def cookiePresentation
    (schemeName : String)
    (headers : Std.Http.Headers)
    (cookieName : String) :
    Presentation :=
  if !PddHttpProfile.Cookie.isCookieName cookieName then
    .malformed
  else
    match
        PddHttpProfile.Cookie.cookieValuesFor
          (PddHttpProfile.Cookie.cookieValues headers)
          cookieName with
    | [] => .absent
    | [value] =>
        if value.isEmpty || !PddHttpProfile.Cookie.isCookieValue value then
          .malformed
        else
          .present schemeName (.cookie cookieName value)
    | _ => .malformed

private def authorizationPresentation
    (schemes : List Scheme)
    (headers : Std.Http.Headers) : Presentation :=
  let supportsAuthorization := schemes.any fun scheme =>
    match scheme with
    | .bearer _ | .basic _ => true
    | .cookie _ _ => false
  if !supportsAuthorization then
    .absent
  else
    match PddHttpProfile.Authorization.header headers with
    | .absent => .absent
    | .malformed => .malformed
    | .bearer value =>
        match schemes.find? fun scheme =>
            match scheme with
            | .bearer _ => true
            | _ => false with
        | some (.bearer schemeName) =>
            .present schemeName (.bearer value)
        | _ => .malformed
    | .basic credentials =>
        match schemes.find? fun scheme =>
            match scheme with
            | .basic _ => true
            | _ => false with
        | some (.basic schemeName) =>
            .present schemeName
              (.basic credentials.username credentials.password)
        | _ => .malformed

private def cookiePresentations
    (schemes : List Scheme)
    (headers : Std.Http.Headers) : List Presentation :=
  schemes.filterMap fun scheme =>
    match scheme with
    | .cookie schemeName cookieName =>
        match cookiePresentation schemeName headers cookieName with
        | .absent => none
        | .malformed => some .malformed
        | present => some present
    | _ => none

/--
Extracts exactly one credential from the alternatives declared by an OpenAPI
operation. Multiple credential sources and unsupported Authorization schemes
are rejected instead of being resolved by precedence.
-/
def fromSchemes
    (schemes : List Scheme)
    (headers : Std.Http.Headers) : Presentation :=
  let candidates :=
    authorizationPresentation schemes headers ::
      cookiePresentations schemes headers
  if candidates.any (· == .malformed) then
    .malformed
  else
    match candidates.filter fun candidate => candidate != .absent with
    | [] => .absent
    | [candidate] => candidate
    | _ => .malformed

end PddHttpProfile.Credential
