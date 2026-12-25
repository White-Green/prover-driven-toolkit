import PddHttpProfile.Config
import PddHttpProfile.Project
import PddHttpProfile.IncludedRuntime
import Lean.Data.Json.FromToJson

namespace PddHttp

namespace Include
open Lean Elab Command PddHttpProfile

/-- Reduce typed, closed configuration values without running application code. -/
private def setting (cfg : Syntax) : CommandElabM (String × Option String) := liftTermElabM do
  let value ← Term.elabTermEnsuringType cfg (mkConst ``Config)
  let path ← Meta.whnf (mkApp (mkConst ``Config.openapi_spec) value)
  let .lit (.strVal s) := path | throwErrorAt cfg "expected a closed OpenAPI path"
  let state ← Meta.whnf (mkApp (mkConst ``Config.state) value)
  if state.isAppOf ``Option.none then
    unless ← Meta.isDefEq (mkApp (mkConst ``Config.event) value) (mkConst ``Empty) do
      throwErrorAt cfg "public events require an HTTP state type"
    return (s, none)
  unless state.isAppOf ``Option.some do throwErrorAt cfg "expected a concrete HTTP state type"
  let .const name _ := value | throwErrorAt cfg "expected a named HTTP configuration"
  -- A type alias through a semireducible configuration hides instances such
  -- as HAdd and OfNat. Emit the reduced type and check it against the setting.
  let surface ← Meta.whnf state.getAppArgs.back!
  let event ← Meta.whnf (mkApp (mkConst ``Config.event) value)
  withOptions (·.setBool `pp.fullNames true) do
    let a := (← Meta.ppExpr surface).pretty
    let b := (← Meta.ppExpr event).pretty
    let cfg := name.toString
    return (s, some ("namespace PddHttp.Generated\n" ++
      "abbrev Surface := " ++ a ++ "\nabbrev Event := " ++ b ++ "\n" ++
      "def surfaceInvariant : Surface → Prop := " ++ cfg ++ ".invariant\n" ++
      "example : some Surface = " ++ cfg ++ ".state := rfl\n" ++
      "example : Event = " ++ cfg ++ ".event := rfl\nend PddHttp.Generated\n"))

private def selection (term : Syntax) : CommandElabM (List String) := liftTermElabM do
  let t := mkApp (mkConst ``List [Level.zero]) (mkConst ``SpecGenerator)
  let expr ← Term.elabTermEnsuringType term t
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut rest ← instantiateMVars expr
  let mut names := []
  for _ in [:spec_recommended.length + 1] do
    let xs ← Meta.whnf rest
    if xs.isAppOf ``List.nil then return names.reverse
    unless xs.isAppOfArity ``List.cons 3 do
      throwErrorAt term "expected a concrete List PddHttp.SpecGenerator"
    let item ← Meta.whnf xs.getAppArgs[1]!
    let .const id _ := item | throwErrorAt term "cannot reduce specification generator"
    unless id.getPrefix == ``SpecGenerator do throwErrorAt term "unknown specification generator"
    if names.contains id.toString then throwErrorAt term "duplicate generator {id}"
    names := id.toString :: names
    rest := xs.getAppArgs[2]!
  throwErrorAt term "invalid generator list"

/-- Reuse the application's normal OpenAPI compiler. Each result is a Lean
    module; headers are parsed by Lean and bodies elaborated in dependency order. -/
private def emit (filename source : String) : CommandElabM String := do
  let input := Parser.mkInputContext source filename
  let (header, start, errors) ← Parser.parseHeader input
  if errors.hasErrors then throwError "invalid generated header for {filename}"
  let mut parser := start
  repeat
    let ctx : Parser.ParserModuleContext := { env := ← getEnv, options := ← getOptions }
    let (cmd, next, msgs) := Parser.parseCommand input ctx parser {}
    if msgs.hasErrors then
      let errors ← msgs.toList.mapM (·.toString)
      throwError "{filename}: {String.intercalate "\n" errors}"
    if cmd.getKind == ``Parser.Command.eoi then break
    if next.pos.byteIdx ≤ parser.pos.byteIdx then throwError "stalled parser in {filename}"
    parser := next
    let forbidden := PddCore.forbiddenSyntaxIn (PddCore.forbiddenSyntaxForRole .reviewedComposition) #[cmd]
    unless forbidden.isEmpty do throwError "{filename}: forbidden generated syntax {forbidden}"
    elabCommand cmd
  let bytes := input.inputString.toUTF8
  return String.fromUTF8! (bytes.extract (header.raw.getTailPos?.getD 0).byteIdx bytes.size)

/-- Only edition preparation requests a snapshot. Ordinary builds write nothing.
    Replay imports IncludedRuntime and never opens a live application YAML file. -/
private def recordExpansion (stx : Syntax) (source : String)
    (generatorImports : List String := []) : CommandElabM Unit := do
  let some output ← IO.getEnv "PDD_EXPANSIONS" | return
  let some start := stx.getPos? | throwError "missing include position"
  let some stop := stx.getTailPos? | throwError "missing include end"
  let record := Json.mkObj [("start", toJson start.byteIdx), ("stop", toJson stop.byteIdx),
    ("source", toJson source), ("generatorImports", toJson generatorImports)]
  IO.FS.withFile output .append fun h => h.putStrLn record.compress

private def obligations (selected : List String) (fields : String) (stateful typed secured : Bool) : String :=
  let reply := if typed then " PddHttp.Generated.Properties.Reply" else ""
  let endpoint := if stateful then "PddHttp.Transition.status EndpointSpec"
    else if typed then "encodedEndpoint" else "EndpointSpec"
  let surface := if stateful then "" else "{Surface : Type} "
  let transition := if stateful then
    "  serial : model.Concurrent program
  reviewedInvariant : model.invariant = surfaceInvariant
  transitions : PddHttp.Transition.Refines EndpointSpec api model
" else if secured then
    -- A status-only specification may still use an effectful SharedApplication.
    -- Its endpoint checks the reply but cannot refer to the model's state.
    "  serial : model.Concurrent program
  credentials : ∀ c s out t events, model.action c s out t events →
    model.archived c.context.release = none → Input.requiresCredential c.input →
    ∃ reply, out = .ok {response := reply} ∧ PddHttp.RequiresCredential c.input.credential
      (PddHttp.httpStatus reply) (t = s ∧ events = [])
" else ""
  "namespace PddHttp.Generated
open HttpServer
def generators : List PddHttp.SpecGenerator := [" ++ String.intercalate ", " selected ++ "]
" ++ (if typed && !stateful then "
def encodedEndpoint (i : Input) (_ : Unit) (body : Properties.Reply) : Prop :=
  ∃ reply, encodeHttpResponse (some i.endpoint) {response := body} = .ok reply ∧
    replyBytes body = .ok reply.body ∧ EndpointSpec i () {line := reply.line, body}
" else "") ++ "
def api : PddHttp.StatusSpec Input" ++ reply ++ " where
  endpoint := " ++ endpoint ++ "
  encode req := encodeHttpResponse (some req.endpoint)
  Endpoint := EndpointId
  endpointOf := Input.endpoint
  operation := operationOf
  decode := httpRequestFromStd
  decoded := by pdd_verify_decoding httpRequestFromStd operationOf
  unrecognized := by
    intro raw h
    simp only [httpRequestFromStd, h]
    rfl
" ++ (if stateful then "" else "structure Contract (program : RuntimeProgram) : Prop where
  endpoints : api.Contract program
" ++ fields ++ "
structure Application where
  handle : RuntimeProgram
  correct : Contract handle
  failureStatus : EndpointId → String → Std.Http.Status
  failureAllowed : Properties.RuntimeFailureResponsePolicy failureStatus
  properties : Properties.OpenApiPropertiesHold

def handler : PddCore.FallibleEffectHandler PddHttp.Op String where
  run op := nomatch op

theorem accepted (app : Application) :
    RawHttpAcceptance (api.Obligations generators) handler app.handle
      app.failureStatus app.failureAllowed where
  transport := transportCertificate _
  programAccepted := api.certify generators app.handle app.correct.endpoints
  runtimeRefinesProperties := by intro status; rfl
  properties := app.properties
") ++ "
variable " ++ surface ++ "{Effect : Type → Type}
structure SharedContract (model : PddHttp.Shared Input Surface Effect" ++ reply ++ ")
    (program : RuntimeProgram Effect) : Prop where
  endpoints : model.Obligations api generators program
" ++ transition ++ fields ++ "
structure SharedApplication (model : PddHttp.Shared Input Surface Effect" ++ reply ++ ") where
  handle : RuntimeProgram Effect
  correct : SharedContract model handle
  failureStatus : EndpointId → String → Std.Http.Status
  failureAllowed : Properties.RuntimeFailureResponsePolicy failureStatus
  properties : Properties.OpenApiPropertiesHold

variable {model : PddHttp.Shared Input Surface Effect" ++ reply ++ "}
def SharedApplication.runtime (app : SharedApplication model)
    (h : PddCore.StoreHandler model.storeProtocol String) :=
  Runtime.ofEffectProgram h.handler app.handle app.failureStatus app.failureAllowed

theorem sharedAccepted (app : SharedApplication model)
    (h : PddCore.StoreHandler model.storeProtocol String) :
    TransportCertificate (app.runtime h) ∧ SharedContract model app.handle ∧
      Properties.OpenApiPropertiesHold :=
  ⟨transportCertificate _, app.correct, app.properties⟩
" ++ (if stateful then "
def serviceOf (handle : RuntimeProgram Effect) : PddHttp.Service Event where
  Input := Input
  Op := Effect
  Surface := Surface
  invariant := surfaceInvariant
  Output := PddHttp.StatusSpec.Output" ++ reply ++ "
  step := PddHttp.Transition.step EndpointSpec api
  handle := handle

def SharedApplication.service (app : SharedApplication model) :=
  serviceOf app.handle

theorem accepted (app : SharedApplication model) :
    model.Concurrent app.handle ∧ PddHttp.Transition.Refines EndpointSpec api model :=
  ⟨app.correct.serial, app.correct.transitions⟩

theorem SharedApplication.valid (app : SharedApplication model) :
    ∀ w, model.initial w → ∀ history final,
      PddHttp.History.Run model.ops model.failed (model.dispatch app.handle) model.recover
        0 [] w history final →
      (∃ s, model.represents s final) ∧ ∀ s, model.represents s final → surfaceInvariant s := by
  rw [← app.correct.reviewedInvariant]
  exact app.correct.endpoints.required .invariant (by decide)
" else "") ++ "
end PddHttp.Generated
namespace PddHttp.EntryPoint
open PddHttp.Generated HttpServer
" ++ (if stateful then "" else "def run (app : Application) : List String → IO UInt32 :=
  runServe (Runtime.ofEffectProgram handler app.handle app.failureStatus app.failureAllowed)
") ++ "
def runShared " ++ surface ++ "{Effect : Type → Type} {model : PddHttp.Shared Input Surface Effect" ++ reply ++ "}
    (app : SharedApplication model) (h : PddCore.StoreHandler model.storeProtocol String) :
    List String → IO UInt32 :=
  runServe (app.runtime h)
end PddHttp.EntryPoint
"

-- The umbrella adapter supplies the deployment machine. Standalone HTTP
-- users do not need persistence or an additional scheduler.
private def rolloutObligations (fields : String) : String :=
  "namespace PddHttp.Generated
open HttpServer
variable {Effect : Type → Type}

structure RollingContract (deployment : PddHttp.Rollout.DeploymentCheck)
    (rules : deployment.Rules) (program : RuntimeProgram Effect) : Prop where
  endpoints : deployment.Ready rules (serviceOf program) PddHttp.Rollout.denied generators
" ++ fields ++ "
structure RollingApplication (deployment : PddHttp.Rollout.DeploymentCheck)
    (rules : deployment.Rules) (Effect : Type → Type) where
  handle : RuntimeProgram Effect
  correct : RollingContract deployment rules handle
  failureStatus : EndpointId → String → Std.Http.Status
  failureAllowed : Properties.RuntimeFailureResponsePolicy failureStatus
  properties : Properties.OpenApiPropertiesHold

variable {deployment : PddHttp.Rollout.DeploymentCheck} {rules : deployment.Rules}
theorem RollingContract.preserves {program : RuntimeProgram Effect}
    (h : RollingContract deployment rules program) :
    deployment.Preserves (serviceOf program) := h.endpoints.preserves

def RollingApplication.runtime (app : RollingApplication deployment rules Effect)
    (h : PddCore.FallibleEffectHandler Effect String) :=
  Runtime.ofEffectProgram h app.handle app.failureStatus app.failureAllowed

theorem rollingAccepted (app : RollingApplication deployment rules Effect)
    (h : PddCore.FallibleEffectHandler Effect String) :
    TransportCertificate (app.runtime h) ∧ RollingContract deployment rules app.handle ∧
      Properties.OpenApiPropertiesHold ∧ deployment.scenario.plan.Checked :=
  ⟨transportCertificate _, app.correct, app.properties, deployment.checked⟩
end PddHttp.Generated

namespace PddHttp.EntryPoint
open PddHttp.Generated HttpServer
def runRolling {deployment : PddHttp.Rollout.DeploymentCheck} {rules : deployment.Rules}
    {Effect : Type → Type} (app : RollingApplication deployment rules Effect)
    (h : PddCore.FallibleEffectHandler Effect String) : List String → IO UInt32 :=
  runServe (app.runtime h)
end PddHttp.EntryPoint
"

private def credentialProof : String :=
  "namespace PddHttp.Generated
open HttpServer
theorem decodedCredential (raw : Std.Http.Request String) (op req)
    (h : httpRequestFromStd raw = .ok (op, req)) :
    (req.body.map Input.credential).getD .absent =
      credentialPresentationFromHeaders op raw.line.headers := by
  cases hop : operationOf raw.line.method raw.line.uri with
  | none =>
    simp only [httpRequestFromStd, hop] at h
    cases h
    rfl
  | some e =>
    cases e <;> simp only [httpRequestFromStd, hop] at h
    all_goals
      try simp only [Bind.bind, Except.bind] at h
      repeat' split at h <;> try contradiction
      cases h
      rfl
end PddHttp.Generated
"

private def document (cfg : Syntax) (config : OpenApiApplicationConfig) (checkImports : Bool) :
    CommandElabM OpenApi.Model.Document := do
  unless ← PddCore.validateProjectPath config.sourcePath do throwErrorAt cfg "invalid OpenAPI path"
  let doc ← config.readDocument
  if checkImports then
    let modules := (← getEnv).header.moduleNames
    for dep in (doc.defaultImports ++ doc.operations.flatMap (·.imports)).eraseDups do
      unless modules.contains dep.toName do
        throwErrorAt cfg "Add `import {dep}` to the specification module before including this API"
  for operation in doc.operations do
    if operation.specStatement.isNone then
      throwError "{operation.operationId}: missing x-pdd.leanStatement"
  return doc

private def emitPart (config : OpenApiApplicationConfig) (files : List PddCore.GeneratedFile)
    (leaf : String) : CommandElabM String := do
  let some (_, source) := files.find? (·.1 == config.layout.filePath leaf)
    | throwError "missing generated {leaf}"
  withScope (fun s => {s with opts := s.opts.setBool `linter.unusedVariables false}) do
    return (← emit (config.sourcePath.toString ++ "/" ++ leaf) source) ++ "\n"

/-- Load only an imported, named, type-checked renderer. Renderers are pure
    configuration (including application-specific projections), never an IO
    action. The reviewed HTTP setting always selects the actual input file.
    Apply the same syntax checks and edition capture as for the default profile. -/
@[command_elab PddHttp.includeOpenApiStage]
unsafe def elabStage : CommandElab := fun stx => do
  let `(PddHttp.include_openapi_spec $cfg:ident using $profile:ident [$leaves:ident,*]) := stx
    | throwUnsupportedSyntax
  let (path, _) ← setting cfg
  let name ← resolveGlobalConstNoOverload profile
  let some owner ← findModuleOf? name | throwErrorAt profile "import the reviewed profile module"
  let some settings ← findModuleOf? (← resolveGlobalConstNoOverload cfg)
    | throwErrorAt cfg "import the reviewed HTTP configuration module"
  let renderer ← Lean.evalConstCheck OpenApiApplicationConfig ``OpenApiApplicationConfig name
  let config := { renderer with sourcePath := path }
  -- The domain types can be prerequisites of the YAML's Lean imports.
  -- Require the imports where the property statements are actually elaborated.
  let doc ← document cfg config (leaves.getElems.any (·.getId == `OpenApiPropertyObligations))
  let files ← config.renderFiles doc
  let mut expansion := ""
  for leaf in leaves.getElems do
    expansion := expansion ++ (← emitPart config files leaf.getId.toString)
  recordExpansion stx expansion [settings.toString, owner.toString]

@[command_elab PddHttp.includeOpenApiSpec]
def elabInclude : CommandElab := fun stx => do
  let (path, stateConfig) ← setting stx[1]
  let selected ← selection stx[2]
  -- A state predicate is part of the versioned specification, independent
  -- of the optional list of HTTP checks.
  let invName := (``SpecGenerator.invariant).toString
  let selected := if stateConfig.isSome && !selected.contains invName then invName :: selected else selected
  let mut fields := ""
  if !stx[3].getArgs.isEmpty then
    for field in stx[3][1].getArgs do
      let some sig := field[2].reprint | throwErrorAt field "expected a theorem signature"
      fields := fields ++ "  " ++ field[1].getId.toString ++ " " ++ sig.trimAscii.toString ++ "\n"
  let config := OpenApiApplicationConfig.statusOnly "PddHttp" "PddHttpProfile.Include" path
  let config := if stateConfig.isSome then config.withTransitions
      "PddHttp.Generated.Surface" "(PddHttp.Context PddHttp.Generated.Event)" else config
  let config := if stateConfig.isSome then
      { config with domainGeneration? := config.domainGeneration?.map fun d =>
          { d with endpointSpecName := "OperationSpec" } }
    else config
  let doc ← document stx[1] config true
  for operation in doc.operations do
    if operation.responses.any (fun r => r.headers.any (·.credential.isSome)) then
      throwError "{operation.operationId}: provide a release adapter to issue or clear credentials"
    for r in operation.responses do
      if r.schemaName.isSome && r.failureCondition.isSome then
        throwError "{operation.operationId}: failure policy for {r.statusText} cannot supply a response body"
  let typed := doc.operations.any fun op => op.responses.any (·.schemaName.isSome)
  let config := if typed then config.withTypedResponses doc stateConfig.isSome else config
  let config ← match config.withCredentials doc stateConfig.isSome with
    | .ok value => pure value
    | .error message => throwErrorAt stx[1] "{message}"
  let files ← config.renderFiles doc
  let mut expansion := ""
  if let some source := stateConfig then
    expansion ← emit (path ++ "/State") source
  let order := if stateConfig.isSome || typed then
      ["EndpointId", "Input", "OpenApiPropertyObligations", "Contracts", "EndpointSpec", "HttpServer"]
    else ["EndpointId", "Input", "Contracts", "EndpointSpec", "OpenApiPropertyObligations", "HttpServer"]
  for leaf in order do
    expansion := expansion ++ (← emitPart config files leaf)
    if stateConfig.isSome && leaf == "EndpointSpec" then
      expansion := expansion ++ (← emit (path ++ "/StateContract")
        "namespace PddHttp.Generated
def EndpointSpec := PddHttp.Transition.checked OperationSpec surfaceInvariant
end PddHttp.Generated
")
  if typed then
    expansion := expansion ++ (← emit (path ++ "/ReplyWire") (doc.replyWireLean config.layout.generatedNamespace)) ++ "\n"
  if doc.operations.any (fun op => op.security.any (!·.schemes.isEmpty)) then
    expansion := expansion ++ (← emit (path ++ "/Credentials") credentialProof) ++ "\n"
  let secured := doc.operations.any fun op =>
    !op.security.isEmpty && op.security.all fun r => !r.schemes.isEmpty
  expansion := expansion ++
    (← emit (path ++ "/Obligations") (obligations selected fields stateConfig.isSome typed secured))
  if stateConfig.isSome && (← getEnv).contains `PddHttp.Rollout.DeploymentCheck then
    expansion := expansion ++ "\n" ++ (← emit (path ++ "/Rolling") (rolloutObligations fields))
  recordExpansion stx expansion

end Include
end PddHttp
