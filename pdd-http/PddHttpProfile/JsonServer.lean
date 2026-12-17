import PddHttpProfile.Credential
import PddCore.Application
import PddCore.Runtime
import Std.Http.Server
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import Lean.Data.Json.FromToJson

namespace PddHttpProfile

namespace Json

def parseString (source : String) : Except String Lean.Json :=
  Lean.Json.parse source

def objectOrEmpty (source : String) : Except String Lean.Json :=
  if source.trimAscii.toString.isEmpty then
    pure (Lean.Json.mkObj [])
  else
    parseString source

def objectAs [Lean.FromJson α] (source : String) : Except String α := do
  let json ← objectOrEmpty source
  Lean.fromJson? json

def isJsonContentType (value : Std.Http.Header.Value) : Bool :=
  let mediaType :=
    (value.value.splitOn ";").head?.getD ""
      |>.trimAscii
      |>.toString
      |>.toLower
  mediaType == "application/json"

def requireJsonContentType
    (headers : Std.Http.Headers) :
    Except String Unit := do
  match headers.getAll? Std.Http.Header.Name.contentType with
  | none => throw "missing Content-Type: application/json"
  | some values =>
      match values.toList with
      | [value] =>
          unless isJsonContentType value do
            throw "Content-Type must be application/json"
      | _ =>
          throw "request must contain exactly one Content-Type header"

def requireJsonRequestBody
    (headers : Std.Http.Headers)
    (source : String) :
    Except String Unit := do
  requireJsonContentType headers
  if source.trimAscii.toString.isEmpty then
    throw "request body is required"

def singleQueryValue?
    (query : Std.Http.URI.Query)
    (name : String) :
    Except String (Option String) := do
  let values := query.findAll name
  if values.size > 1 then
    throw s!"query parameter `{name}` must occur at most once"
  match values[0]? with
  | none => pure none
  | some none => pure (some "")
  | some (some encoded) =>
      match encoded.decode with
      | some value => pure (some value)
      | none => throw s!"query parameter `{name}` is not valid UTF-8"

def queryJsonValue
    (source : String)
    (stringEncoded : Bool) :
    Except String Lean.Json :=
  if stringEncoded then
    pure (.str source)
  else
    Lean.Json.parse source

def requiredQueryAs
    [Lean.FromJson α]
    (query : Std.Http.URI.Query)
    (name : String)
    (stringEncoded : Bool) :
    Except String α := do
  let source ←
    match ← singleQueryValue? query name with
    | none => throw s!"missing query parameter `{name}`"
    | some source => pure source
  let json ←
    (queryJsonValue source stringEncoded).mapError fun message =>
      s!"invalid query parameter `{name}`: {message}"
  (Lean.fromJson? json).mapError fun message =>
    s!"invalid query parameter `{name}`: {message}"

def optionalQueryAs
    [Lean.FromJson α]
    (query : Std.Http.URI.Query)
    (name : String)
    (stringEncoded : Bool) :
    Except String (Option α) := do
  match ← singleQueryValue? query name with
  | none => pure none
  | some source =>
      let json ←
        (queryJsonValue source stringEncoded).mapError fun message =>
          s!"invalid query parameter `{name}`: {message}"
      some <$> ((Lean.fromJson? json).mapError fun message =>
        s!"invalid query parameter `{name}`: {message}")

/-- A missing optional parameter uses its reviewed default; malformed input never does. -/
def defaultedQueryAs
    [Lean.FromJson α]
    (query : Std.Http.URI.Query)
    (name : String)
    (stringEncoded : Bool)
    (defaultValue : α) : Except String α := do
  pure ((← optionalQueryAs query name stringEncoded).getD defaultValue)

def requiredPathAs
    [Lean.FromJson α]
    (source : String)
    (name : String)
    (stringEncoded : Bool) :
    Except String α := do
  let json ←
    (queryJsonValue source stringEncoded).mapError fun message =>
      s!"invalid path parameter `{name}`: {message}"
  (Lean.fromJson? json).mapError fun message =>
    s!"invalid path parameter `{name}`: {message}"

def render (json : Lean.Json) : String :=
  Lean.Json.compress json

def readBodyString
    (body : Std.Http.Body.Stream)
    (maximumSize : Option UInt64 := some 1048576)
    : Std.Async.ContextAsync (Except String String) := do
  try
    let source : String ← body.readAll (maximumSize := maximumSize)
    pure (.ok source)
  catch error =>
    pure (.error error.toString)

def namedHeader (name : Std.Http.Header.Name) (value : String) :
    Except String (Std.Http.Header.Name × Std.Http.Header.Value) :=
  match responseHeaderValue? value with
  | some parsed => .ok (name, parsed)
  | none => .error s!"invalid value for HTTP header '{name}'"

def header
    (name value : String) :
    Except String (Std.Http.Header.Name × Std.Http.Header.Value) := do
  match Std.Http.Header.Name.ofString? name,
      responseHeaderValue? value with
  | some headerName, some headerValue => pure (headerName, headerValue)
  | none, _ => throw s!"invalid HTTP header name `{name}`"
  | _, none => throw s!"invalid value for HTTP header `{name}`"

inductive ResponseBody where
  | json (value : Lean.Json)
  | text (mediaType content : String)
  | bytes (mediaType : String) (content : ByteArray)

/--
A pure response representation. Generated OpenAPI adapters construct and
validate this value before the Std.Http I/O layer materializes it.
-/
structure ResponsePlan where
  status : Std.Http.Status
  headers : List (Std.Http.Header.Name × Std.Http.Header.Value) := []
  body : Option ResponseBody := none

def ResponsePlan.checked (status : Std.Http.Status)
    (headers : Except String (List (Std.Http.Header.Name × Std.Http.Header.Value)))
    (body : Except String (Option ResponseBody)) (required : Bool) : Except String ResponsePlan := do
  let headers ← headers
  let entity ← body
  if required && entity.isNone then throw "runtime response is missing an OpenAPI-required body"
  pure { status, headers, body := entity }

theorem ResponsePlan.checked_fields
    {status headers body required} {plan : ResponsePlan}
    (h : checked status headers body required = .ok plan) :
    plan.status = status ∧ body = .ok plan.body := by
  cases headers <;> cases body <;> simp only [checked, Bind.bind, Except.bind] at h
  all_goals try contradiction
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl⟩

def errorResponsePlan
    (status : Std.Http.Status)
    (message : String) :
    ResponsePlan :=
  { status := status
    body := some (.json (Lean.Json.mkObj [("error", message)])) }

private def replaceContentType
    (mediaType : String)
    (headers : List (Std.Http.Header.Name × Std.Http.Header.Value)) :
    Except String (List (Std.Http.Header.Name × Std.Http.Header.Value)) := do
  let value ←
    match Std.Http.Header.Value.ofString? mediaType with
    | some value => pure value
    | none => throw s!"invalid response media type `{mediaType}`"
  pure <|
    (headers.filter fun header =>
      header.fst != Std.Http.Header.Name.contentType) ++
    [(Std.Http.Header.Name.contentType, value)]

def ResponseBody.toBytes : ResponseBody → ByteArray
  | .json body => (render body).toUTF8
  | .text _ body => body.toUTF8
  | .bytes _ body => body

private def ResponsePlan.httpHeaders (plan : ResponsePlan) : Except String Std.Http.Headers := do
  match plan.body with
  | none => pure (Std.Http.Headers.ofList plan.headers)
  | some (.json _) =>
      pure ((Std.Http.Headers.ofList plan.headers).insert .contentType (.ofString! "application/json"))
  | some (.text mediaType _) | some (.bytes mediaType _) =>
      pure (Std.Http.Headers.ofList (← replaceContentType mediaType plan.headers))

/-- The status, headers and serialized bytes submitted to the HTTP transport. -/
def ResponsePlan.toHttpResponse (plan : ResponsePlan) : Except String (Std.Http.Response ByteArray) := do
  let headers ← plan.httpHeaders
  pure { line := { status := plan.status, headers }, body := (plan.body.map ResponseBody.toBytes).getD .empty }

theorem ResponsePlan.toHttpResponse_status {plan : ResponsePlan} {r : Std.Http.Response ByteArray}
    (h : plan.toHttpResponse = .ok r) : r.line.status = plan.status := by
  cases e : plan.httpHeaders with
  | error msg => simp [toHttpResponse, e, Bind.bind, Except.bind] at h
  | ok parts =>
    simp [toHttpResponse, e, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    subst r
    rfl

theorem ResponsePlan.toHttpResponse_body {plan : ResponsePlan} {r : Std.Http.Response ByteArray}
    (h : plan.toHttpResponse = .ok r) : r.body = (plan.body.map ResponseBody.toBytes).getD .empty := by
  cases e : plan.httpHeaders with
  | error msg => simp [toHttpResponse, e, Bind.bind, Except.bind] at h
  | ok headers =>
    simp [toHttpResponse, e, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    subst r
    rfl

def ResponsePlan.materialize
    (plan : ResponsePlan) :
    Std.Async.ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  let buffered := plan.toHttpResponse.toOption.getD
    { line := { status := .internalServerError }, body := ByteArray.empty }
  pure { line := buffered.line, body := (← Std.Http.Body.Full.ofByteArray buffered.body) }

end Json

namespace Server

abbrev HandlerFn :=
  Std.Http.Request Std.Http.Body.Stream →
    Std.Async.ContextAsync (Std.Http.Response Std.Http.Body.Any)

structure ResponseEnvelope (Response : Type) where
  response : Response
  credentialCookieValue : Option String := none
  headers : List (Std.Http.Header.Name × Std.Http.Header.Value) := []
  credentialHeaderValue : Option String := none

private def singleCredentialValue (values : List String) (kind : String) : Except String (Option String) :=
  match values with
  | [] => pure none
  | [value] => pure (some value)
  | _ => throw ("application result released more than one credential " ++ kind ++ " value")

def ResponseEnvelope.ofApplicationResult
    (encode : DomainResponse -> HttpResponse)
    (credentialCookieValue : Release -> Option String)
    (headers : Release ->
      Except String
        (List (Std.Http.Header.Name × Std.Http.Header.Value)))
    (result : PddCore.ApplicationResult DomainResponse Release)
    (credentialHeaderValue : Release -> Option String := fun _ => none) :
    Except String (ResponseEnvelope HttpResponse) := do
  let renderedHeaders ← result.releases.foldlM
    (fun accumulated release => do
      pure (accumulated ++ (← headers release)))
    []
  pure
    { response := encode result.response
      credentialCookieValue := ← singleCredentialValue (result.releases.filterMap credentialCookieValue) "cookie"
      credentialHeaderValue := ← singleCredentialValue (result.releases.filterMap credentialHeaderValue) "header"
      headers := renderedHeaders }

theorem ResponseEnvelope.ofApplicationResult_response
    {encode : DomainResponse → HttpResponse} {cookie key : Release → Option String}
    {headers : Release → Except String (List (Std.Http.Header.Name × Std.Http.Header.Value))}
    {result : PddCore.ApplicationResult DomainResponse Release}
    {envelope : ResponseEnvelope HttpResponse}
    (h : ofApplicationResult encode cookie headers result key = .ok envelope) :
    envelope.response = encode result.response := by
  simp only [ofApplicationResult, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  rfl

def effectProgramHandler
    (handler : PddCore.FallibleEffectHandler Effect Failure)
    (program :
      ApplicationRequest ->
        PddCore.EffectProgram Effect (Except String ApplicationResult))
    (projectRequest : Endpoint -> HttpRequest -> Except String ApplicationRequest)
    (routeNotFound : Result)
    (applicationFailure : String -> Failure)
    (encodeResult : ApplicationResult -> Except String Result) :
    Option Endpoint ->
      HttpRequest ->
      IO (Except Failure Result)
  | none, _ => pure (.ok routeNotFound)
  | some endpoint, request => do
      match projectRequest endpoint request with
      | .error message => pure (.error (applicationFailure message))
      | .ok applicationRequest =>
          match ←
              PddCore.runEffectFallible handler <|
                program applicationRequest with
          | .error failure => pure (.error failure)
          | .ok (.error message) =>
              pure (.error (applicationFailure message))
          | .ok (.ok result) =>
              match encodeResult result with
              | .ok encoded => pure (.ok encoded)
              | .error message =>
                  pure (.error (applicationFailure message))

structure RequestRuntime
    (Operation Request Failure Result : Type) where
  handle : Operation -> Request -> IO (Except Failure Result)
  unexpectedFailure : String -> Failure
  failureMessage : Failure -> String
  reportError : String -> IO Unit := IO.eprintln

structure RequestBoundary
    (Operation Request Failure Result : Type) where
  decode :
    Std.Http.Request String ->
      Except String (Operation × Request)
  respond :
    Operation ->
      Result ->
      Except String Json.ResponsePlan
  respondFailure :
    Operation ->
      Failure ->
      Except String Json.ResponsePlan
  respondBadRequest :
    String -> Json.ResponsePlan :=
    fun message =>
      Json.errorResponsePlan Std.Http.Status.badRequest message
  respondInternalError : Json.ResponsePlan :=
    Json.errorResponsePlan
      Std.Http.Status.internalServerError "internal server error"
  maximumBodySize : Option UInt64 := some 1048576

/-- Pure first stage of the real handler, after buffering and before effects.
The left branch is a complete rejection plan. No application action runs. -/
def classifyRequest
    (decode : Std.Http.Request String → Except String (Operation × Request))
    (badRequest : String → Json.ResponsePlan)
    (raw : Std.Http.Request String) : Except Json.ResponsePlan (Operation × Request) :=
  match decode raw with
  | .error message => .error (badRequest message)
  | .ok invocation => .ok invocation

/-- A malformed raw request is rejected with an encodable 400 response. -/
def RejectsBadRequest
    (decode : Std.Http.Request String → Except String (Operation × Request))
    (raw : Std.Http.Request String) : Prop :=
  ∃ plan reply,
    classifyRequest decode (Json.errorResponsePlan .badRequest) raw = .error plan ∧
    plan.toHttpResponse = .ok reply ∧ reply.line.status = .badRequest

theorem rejectsBadRequest_of_error
    {decode : Std.Http.Request String → Except String (Operation × Request)}
    {raw : Std.Http.Request String} {message : String}
    (failed : decode raw = .error message) : RejectsBadRequest decode raw := by
  unfold RejectsBadRequest classifyRequest
  rw [failed]
  exact ⟨_, _, rfl, rfl, rfl⟩

private def materializeOrInternal
    (runtime : RequestRuntime Operation Request Failure Result)
    (boundary : RequestBoundary Operation Request Failure Result)
    (planned : Except String Json.ResponsePlan) :
    Std.Async.ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  match planned with
  | .ok plan => plan.materialize
  | .error message =>
      runtime.reportError message
      boundary.respondInternalError.materialize

def handleRequest
    (runtime : RequestRuntime Operation Request Failure Result)
    (boundary : RequestBoundary Operation Request Failure Result)
    (request : Std.Http.Request Std.Http.Body.Stream) :
    Std.Async.ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  match ← Json.readBodyString request.body boundary.maximumBodySize with
  | .error message =>
      (boundary.respondBadRequest message).materialize
  | .ok bodyText =>
      let buffered : Std.Http.Request String :=
        { line := request.line, body := bodyText }
      match classifyRequest boundary.decode boundary.respondBadRequest buffered with
      | .error plan => plan.materialize
      | .ok (operation, decoded) =>
          try
            match ← runtime.handle operation decoded with
            | .ok result =>
                materializeOrInternal runtime boundary <|
                  boundary.respond operation result
            | .error failure =>
                runtime.reportError (runtime.failureMessage failure)
                materializeOrInternal runtime boundary <|
                  boundary.respondFailure operation failure
          catch error =>
            let failure := runtime.unexpectedFailure error.toString
            runtime.reportError (runtime.failureMessage failure)
            materializeOrInternal runtime boundary <|
              boundary.respondFailure operation failure

/--
Kernel-checked wiring certificate for a generated raw HTTP boundary. It keeps
the generated decoder and response planners in the acceptance theorem instead
of proving only a separate, already-decoded handler.
-/
structure RawServerCertificate
    (runtime : RequestRuntime Operation Request Failure Result)
    (boundary : RequestBoundary Operation Request Failure Result)
    (expectedDecode :
      Std.Http.Request String -> Except String (Operation × Request))
    (expectedRespond :
      Operation -> Result -> Except String Json.ResponsePlan)
    (expectedRespondFailure :
      Operation -> Failure -> Except String Json.ResponsePlan)
    (handler :
      Std.Http.Request Std.Http.Body.Stream ->
        Std.Async.ContextAsync (Std.Http.Response Std.Http.Body.Any)) : Prop where
  decodeOwned : boundary.decode = expectedDecode
  respondOwned : boundary.respond = expectedRespond
  failureResponseOwned : boundary.respondFailure = expectedRespondFailure
  badRequestStatus :
    ∀ message,
      (boundary.respondBadRequest message).status = Std.Http.Status.badRequest
  internalErrorStatus :
    boundary.respondInternalError.status = Std.Http.Status.internalServerError
  handlerOwned : handler = handleRequest runtime boundary

def handlerOf (handler : HandlerFn) : Std.Http.Server.StatelessHandler :=
  Std.Http.Server.Handler.ofFn handler

def serve
    (addr : Std.Net.SocketAddress)
    (handler : HandlerFn)
    (config : Std.Http.Config := {})
    (backlog : UInt32 := 1024)
    : Std.Async.Async Std.Http.Server :=
  Std.Http.Server.serve addr (handlerOf handler) config backlog

def serveOnLoopback
    (handler : HandlerFn)
    (port : UInt16)
    : IO Unit := Std.Async.Async.block do
  let address : Std.Net.SocketAddress :=
    .v4 ⟨.ofParts 127 0 0 1, port⟩
  let server ← serve address handler
  let actualPort := server.localAddr.map (·.port) |>.getD port
  IO.println
    s!"pdd HTTP server listening on http://127.0.0.1:{actualPort}"
  server.waitShutdown

def parsePort
    (args : List String)
    (defaultPort : UInt16 := 8080) :
    Except String UInt16 :=
  match args with
  | [] => pure defaultPort
  | [raw] =>
      match raw.toNat? with
      | none => throw s!"invalid port `{raw}`"
      | some port =>
          if port > UInt16.size - 1 then
            throw s!"port out of range `{raw}`"
          else
            pure (UInt16.ofNat port)
  | _ => throw "expected at most one port argument"

def runOnLoopback
    (handler : HandlerFn)
    (args : List String)
    (defaultPort : UInt16 := 8080) :
    IO UInt32 := do
  match parsePort args defaultPort with
  | .error message =>
      IO.eprintln message
      pure 1
  | .ok port =>
      serveOnLoopback handler port
      pure 0

end Server

end PddHttpProfile
