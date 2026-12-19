import L4YAML.Parser.Composition
import L4YAML.Spec.Types
import PddCore.Basic
import Std.Http.Data.URI

namespace PddHttpProfile

namespace OpenApi

abbrev OpenApiYaml := L4YAML.YamlValue

namespace Value

def asString? (value : OpenApiYaml) : Option String :=
  L4YAML.YamlValue.asString? value

def get? (value : OpenApiYaml) (key : String) : Option OpenApiYaml :=
  L4YAML.YamlValue.lookup? value key

def getPath? (value : OpenApiYaml) : List String -> Option OpenApiYaml
  | [] => some value
  | key :: rest =>
      match get? value key with
      | none => none
      | some child => getPath? child rest

def stringAt? (value : OpenApiYaml) (path : List String) : Option String :=
  match getPath? value path with
  | some child => child.asString?
  | _ => none

end Value

def parseDocument (source : String) : Except L4YAML.ScanError OpenApiYaml :=
  L4YAML.TokenParser.parseYamlSingle source

structure OpenApiBinder where
  name : String
  typeExpr : String

structure OpenApiContext where
  binders : List OpenApiBinder
  assumptions : List String

def emptyOpenApiContext : OpenApiContext :=
  { binders := [], assumptions := [] }

structure OpenApiProperty where
  operationId : String
  specName : String
  propertyId : String
  statement : String
  context : OpenApiContext

structure OpenApiResponseSchema where
  statusCode : String
  schemaName : String

structure OpenApiOperationSchemas where
  operationId : String
  requestSchema : Option String
  responseSchemas : List OpenApiResponseSchema
  parameterRefs : List String

structure OperationBindingConfig where
  generatedNamespace : String
  httpRequestExpr : String
  responseExpr : String

structure OperationBodyRenderConfig where
  httpRequestType : String
  responseType : String
  requestSourceExpr : String := "httpReq.body"
  responseSourceExpr : String := "response"
  parameterSourceExpr : String := "httpReq.body"
  /-- Extracts an operation-local payload from a tagged request source. -/
  requestPayloadExpr? : Option (String → String → String) := none
  /-- Extracts an operation/status-local payload from a tagged response source. -/
  responsePayloadExpr? : Option (String → Nat → String → String) := none

/-- Domain-specific witnesses that connect a runtime step with the HTTP codec.
Execution expressions can use `wireReq` (buffered request) and `wireResp`
(encoded response). In a property written in OpenAPI, `httpReq` and `httpResp`
instead carry the schema types selected by its operation and response status. -/
structure WirePropertyConfig where
  codecNamespace : String
  invocationType : String
  payloadType : String → String
  nullaryOperations : List String := []
  executionBinders : List OpenApiBinder
  executionLocals : List (String × String)
  /-- Reachability of the input state and effect material. The encoding
  obligation never assumes a response was produced by the HTTP codec. -/
  executionInput : String := "True"
  step : String
  refinementType : String
  refinementApplication : String
  /-- Proofs for the application's contextual assumptions, in binder order. -/
  contextProofs : List String

structure OpenApiPropertyObligationsRenderConfig where
  imports : List String
  namespaceName : String
  openNamespaces : List String := []
  /-- Optional generated response domain referring to the wire schema types. -/
  replyDeclarations : String := ""
  bodyRenderConfig : OperationBodyRenderConfig
  operationBindingConfig : OperationBindingConfig
  /-- Optional `RequestSource -> EndpointId` projection for operation-tagged requests. -/
  requestEndpointProjectionExpr : Option String := none
  domainContext : OpenApiContext := emptyOpenApiContext
  responseStatusToNatExpr : String
  theoremStructureName : String := "OpenApiPropertyTheorems"
  holdDefinitionName : String := "OpenApiPropertiesHold"
  endpointIdType : String := "EndpointId"
  runtimeFailureType : Option String := none
  failureAllowedDefinitionName : String := "RuntimeFailureResponseAllowed"
  failurePolicyDefinitionName : String := "RuntimeFailureResponsePolicy"
  wire? : Option WirePropertyConfig := none

def readOpenApiYamlDocument (yaml : String) : IO OpenApiYaml := do
  match parseDocument yaml with
  | .ok doc => pure doc
  | .error _ => throw <| IO.userError "invalid OpenAPI YAML"

def openApiYamlStringAt? (value : OpenApiYaml) (path : List String) : Option String :=
  Value.stringAt? value path

def isAsciiDigit (char : Char) : Bool :=
  '0' <= char && char <= '9'

def stringAllDigits (value : String) : Bool :=
  value.toList.all isAsciiDigit

def openApiResponseStatusAssumption (responseStatusToNatExpr statusCode : String) : String :=
  responseStatusToNatExpr ++ " = " ++ statusCode

def openApiResponsePropertyId (statusCode : String) : String :=
  "response_" ++ statusCode

def openApiResponseNestedPropertyId (statusCode propertyId : String) : String :=
  openApiResponsePropertyId statusCode ++ "_" ++ propertyId

def sanitizeOpenApiName (name : String) : String :=
  ((((name.replace "-" "_").replace "." "_").replace "/" "_").replace ":" "_").replace " " "_"

def renderOpenApiBinders : List OpenApiBinder -> String
  | [] => ""
  | binder :: rest =>
      rest.foldl
        (fun acc b => acc ++ "\n  (" ++ b.name ++ " : " ++ b.typeExpr ++ ")")
        ("(" ++ binder.name ++ " : " ++ binder.typeExpr ++ ")")

def expandOpenApiAssumption (specName assumption : String) : String :=
  assumption.replace "<operationSpec>" specName

def renderOpenApiAssumptions (specName : String) (assumptions : List String) : String :=
  String.join (assumptions.map fun assumption =>
    "  " ++ expandOpenApiAssumption specName assumption ++ " →\n")

def mergeOpenApiContext (global operation : OpenApiContext) : OpenApiContext :=
  { binders := global.binders ++ operation.binders
    assumptions := global.assumptions ++ operation.assumptions }

def extractOpenApiRefName (refPrefix ref : String) : Option String :=
  if refPrefix.isPrefixOf ref then
    some ((ref.drop refPrefix.length).toString)
  else
    none

def extractOpenApiSchemaRef (ref : String) : Option String :=
  extractOpenApiRefName "#/components/schemas/" ref

def extractOpenApiParameterRef (ref : String) : Option String :=
  extractOpenApiRefName "#/components/parameters/" ref

def schemaBodyTypeName (schema : String) : String :=
  schema ++ "Body"

def schemaBodyToJsonName (schema : String) : String :=
  "toJson" ++ schemaBodyTypeName schema

def schemaBodyFromJsonName (schema : String) : String :=
  "fromJson" ++ schemaBodyTypeName schema

def operationRequestBodyTypeName (operationId : String) : String :=
  sanitizeOpenApiName operationId ++ "RequestBody"

def operationResponseStatusBodyTypeName (operationId statusCode : String) : String :=
  sanitizeOpenApiName operationId ++ "Response" ++ sanitizeOpenApiName statusCode ++ "Body"

def operationRequestParamsTypeName (operationId : String) : String :=
  sanitizeOpenApiName operationId ++ "RequestParams"

def operationRequestBodyBindingName (operationId : String) : String :=
  sanitizeOpenApiName operationId ++ "RequestBodyBinding"

def operationResponseStatusBodyBindingName (operationId statusCode : String) : String :=
  sanitizeOpenApiName operationId ++ "Response" ++ sanitizeOpenApiName statusCode ++ "BodyBinding"

def operationRequestParamsBindingName (operationId : String) : String :=
  sanitizeOpenApiName operationId ++ "RequestParamsBinding"

def bindSchemaRequestBodyName (schema : String) : String :=
  "bind" ++ schemaBodyTypeName schema ++ "FromRequest"

def bindSchemaResponseBodyName (schema : String) : String :=
  "bind" ++ schemaBodyTypeName schema ++ "FromResponse"

def isAsciiLetter (char : Char) : Bool :=
  ('a' <= char && char <= 'z') || ('A' <= char && char <= 'Z')

def isLeanIdentifierStart (char : Char) : Bool :=
  isAsciiLetter char || char = '_'

def isLeanIdentifierChar (char : Char) : Bool :=
  isLeanIdentifierStart char || isAsciiDigit char

def leanReservedWords : List String :=
  ["abbrev", "axiom", "by", "class", "def", "deriving", "do", "else", "end",
   "example", "for", "forall", "fun", "if", "import", "in", "inductive",
   "instance", "let", "match", "namespace", "open", "opaque", "partial",
   "private", "protected", "structure", "syntax", "theorem", "then", "where"]

def sanitizeLeanIdentifier (fallback name : String) : String :=
  let cleaned :=
    String.ofList <| name.toList.map fun char =>
      if isLeanIdentifierChar char then char else '_'
  let withStart :=
    match cleaned.toList with
    | [] => fallback
    | first :: _ =>
        if isLeanIdentifierStart first then cleaned else fallback ++ "_" ++ cleaned
  if leanReservedWords.contains withStart then
    fallback ++ "_" ++ withStart
  else
    withStart

def leanStringLiteral (value : String) : String :=
  value.quote

def openApiLeanTypeOverride? (schema : OpenApiYaml) : Option String :=
  openApiYamlStringAt? schema ["x-pdd", "leanType"]

def openApiDefaultExpr? (schema : OpenApiYaml) : Option String :=
  openApiYamlStringAt? schema ["x-pdd", "defaultExpr"]

def openApiComponentSchema? (doc : OpenApiYaml) (schemaName : String) : Option OpenApiYaml :=
  Value.getPath? doc ["components", "schemas", schemaName]

inductive OpenApiFieldKind where
  | string
  | integer
  | array
  | other
deriving DecidableEq

structure OpenApiFieldConstraints where
  kind : OpenApiFieldKind := .other
  enumValues : List String := []
  leanTypeOverridden : Bool := false
  minimum : Option Int := none
  maximum : Option Int := none
  minLength : Option Nat := none
  maxLength : Option Nat := none
  minItems : Option Nat := none
  maxItems : Option Nat := none
deriving DecidableEq

/-- Wire presence is independent of the Lean type chosen for the payload. -/
inductive FieldPresence where
  | required
  | optional
  | defaulted (expression : String)
deriving DecidableEq

structure OpenApiGeneratedField where
  sourceName : String
  leanName : String
  baseType : String
  typeExpr : String
  defaultExpr : Option String
  presence : FieldPresence
  constraints : OpenApiFieldConstraints
  /-- A standard schema default selected for domain normalization only. -/
  domainDefault : Option String := none

def openApiFieldDefinition (field : OpenApiGeneratedField) : String :=
  let defaultText :=
    match field.defaultExpr with
    | none => ""
    | some expr => " := " ++ expr
  "  " ++ field.leanName ++ " : " ++ field.typeExpr ++ defaultText ++ "\n"

def openApiObjectDerivingClause : String :=
  "deriving Repr\n\n"

def openApiEnumDerivingClause : String :=
  "deriving DecidableEq, Repr, BEq\n\n"

def openApiEnumNamedJsonCodecsLean
    (typeName toJsonName fromJsonName : String)
    (entries : List (String × String)) : String :=
  "def " ++ toJsonName ++ " : " ++ typeName ++ " -> Lean.Json\n" ++
  String.join (entries.map fun entry =>
    "  | ." ++ entry.snd ++ " => Lean.Json.str " ++
      leanStringLiteral entry.fst ++ "\n") ++
  "\ndef " ++ fromJsonName ++
    " (json : Lean.Json) : Except String " ++ typeName ++ " := do\n" ++
  "  let value ← json.getStr?\n" ++
  "  match value with\n" ++
  String.join (entries.map fun entry =>
    "  | " ++ leanStringLiteral entry.fst ++ " => pure ." ++ entry.snd ++ "\n") ++
  "  | _ => throw (\"invalid " ++ typeName ++ " value `\" ++ value ++ \"`\")\n\n"

def openApiJsonObjectPairsLean (fields : List OpenApiGeneratedField) : String :=
  let fragments := fields.map fun field =>
    if field.presence == .optional then
      "(match value." ++ field.leanName ++ " with\n" ++
      "      | none => []\n" ++
      "      | some fieldValue => [(" ++ leanStringLiteral field.sourceName ++
        ", Lean.toJson fieldValue)])"
    else
      "[(" ++ leanStringLiteral field.sourceName ++ ", Lean.toJson value." ++
        field.leanName ++ ")]"
  match fragments with
  | [] => "[]"
  | first :: rest =>
      rest.foldl (fun result fragment => result ++ " ++\n      " ++ fragment)
        first

def openApiJsonReadFieldLean (field : OpenApiGeneratedField) : String :=
  if field.presence == .optional then
    "    let " ++ field.leanName ++ " : " ++ field.typeExpr ++ " ←\n" ++
    "      match object.get? " ++ leanStringLiteral field.sourceName ++ " with\n" ++
    "      | none => pure none\n" ++
    "      | some .null => throw " ++
      leanStringLiteral ("field `" ++ field.sourceName ++ "` must not be null") ++ "\n" ++
    "      | some value => some <$> " ++
      "(Lean.fromJson? value : Except String (" ++ field.baseType ++ "))\n"
  else match field.presence with
  | .defaulted defaultExpr =>
      "    let " ++ field.leanName ++ " : " ++ field.typeExpr ++ " ←\n" ++
      "      match object.get? " ++ leanStringLiteral field.sourceName ++ " with\n" ++
      "      | none => pure (" ++ defaultExpr ++ ")\n" ++
      "      | some .null => throw " ++
        leanStringLiteral ("field `" ++ field.sourceName ++ "` must not be null") ++ "\n" ++
      "      | some value => " ++
        "(Lean.fromJson? value : Except String (" ++ field.typeExpr ++ "))\n"
  | _ =>
      "    let " ++ field.leanName ++ " : " ++ field.typeExpr ++
        " ← (Lean.fromJson? (← json.getObjVal? " ++
        leanStringLiteral field.sourceName ++ ") : Except String (" ++
        field.typeExpr ++ "))\n"

def openApiConstraintChecks
    (field : OpenApiGeneratedField)
    (valueExpr : String)
    : List (String × String) :=
  match field.constraints.kind with
  | .string =>
      let lengthExpr := valueExpr ++ ".toList.length"
      let minimum :=
        field.constraints.minLength.map fun bound =>
          (lengthExpr ++ " < " ++ toString bound,
            s!"field `{field.sourceName}` is shorter than minLength {bound}")
      let maximum :=
        field.constraints.maxLength.map fun bound =>
          (lengthExpr ++ " > " ++ toString bound,
            s!"field `{field.sourceName}` is longer than maxLength {bound}")
      let enumValues := field.constraints.enumValues
      let enumCheck :=
        if enumValues.isEmpty ||
            field.constraints.leanTypeOverridden then
          none
        else
          some
            ("!([" ++
                String.intercalate ", " (enumValues.map leanStringLiteral) ++
                "].contains " ++ valueExpr ++ ")",
              s!"field `{field.sourceName}` is not an allowed enum value")
      [minimum, maximum, enumCheck].filterMap id
  | .integer =>
      let minimum :=
        field.constraints.minimum.map fun bound =>
          (valueExpr ++ " < " ++ toString bound,
            s!"field `{field.sourceName}` is less than minimum {bound}")
      let maximum :=
        field.constraints.maximum.map fun bound =>
          (valueExpr ++ " > " ++ toString bound,
            s!"field `{field.sourceName}` is greater than maximum {bound}")
      [minimum, maximum].filterMap id
  | .array =>
      let lengthExpr := valueExpr ++ ".length"
      let minimum :=
        field.constraints.minItems.map fun bound =>
          (lengthExpr ++ " < " ++ toString bound,
            s!"field `{field.sourceName}` has fewer than minItems {bound}")
      let maximum :=
        field.constraints.maxItems.map fun bound =>
          (lengthExpr ++ " > " ++ toString bound,
            s!"field `{field.sourceName}` has more than maxItems {bound}")
      [minimum, maximum].filterMap id
  | _ => []

def openApiValidationChecksLean
    (indent : String)
    (checks : List (String × String))
    : String :=
  String.join <| checks.map fun check =>
    indent ++ "if " ++ check.fst ++ " then\n" ++
    indent ++ "  throw " ++ leanStringLiteral check.snd ++ "\n"

def openApiJsonValidateFieldLean (field : OpenApiGeneratedField) : String :=
  if field.presence == .optional then
    let checks := openApiConstraintChecks field "value"
    if checks.isEmpty then
      ""
    else
      "    let _ : Unit ←\n" ++
      "      match (" ++ field.leanName ++ " : " ++ field.typeExpr ++ ") with\n" ++
      "      | some value => do\n" ++
      openApiValidationChecksLean "          " checks ++
      "          pure ()\n" ++
      "      | none => pure ()\n"
  else
    openApiValidationChecksLean "    "
      (openApiConstraintChecks field field.leanName)

def openApiQueryValidateFieldLean (field : OpenApiGeneratedField) : String :=
  if field.presence == .optional then
    let checks := openApiConstraintChecks field "value"
    if checks.isEmpty then
      ""
    else
      "  let _ : Unit ←\n" ++
      "    match (" ++ field.leanName ++ " : " ++ field.typeExpr ++ ") with\n" ++
      "    | some value => do\n" ++
      openApiValidationChecksLean "        " checks ++
      "        pure ()\n" ++
      "    | none => pure ()\n"
  else
    openApiValidationChecksLean "  "
      (openApiConstraintChecks field field.leanName)

def openApiObjectLiteralFromLocalFields (fields : List OpenApiGeneratedField) : String :=
  if fields.isEmpty then
    "{}"
  else
    "{ " ++ String.intercalate ", "
      (fields.map fun field => field.leanName ++ " := " ++ field.leanName) ++ " }"

def openApiFromJsonObjectBindingLean (fields : List OpenApiGeneratedField) : String :=
  if fields.any (fun field => field.presence != .required) then
    "    let object ← json.getObj?\n"
  else if fields.isEmpty then
    "    let _ ← json.getObj?\n"
  else
    ""

/-- Validate each field immediately. Rejection of a malformed field never
depends on the values or parseability of subsequent optional fields. -/
private def decodeJsonFields (fields : List OpenApiGeneratedField) : String :=
  String.join <| fields.map fun field =>
    openApiJsonReadFieldLean field ++ openApiJsonValidateFieldLean field

def openApiObjectJsonInstancesLean (typeName : String) (fields : List OpenApiGeneratedField) : String :=
  "instance : Lean.ToJson " ++ typeName ++ " where\n" ++
  "  toJson value :=\n" ++
  "    Lean.Json.mkObj (" ++ openApiJsonObjectPairsLean fields ++ ")\n\n" ++
  "instance : Lean.FromJson " ++ typeName ++ " where\n" ++
  "  fromJson? json := do\n" ++
  openApiFromJsonObjectBindingLean fields ++
  decodeJsonFields fields ++
  "    pure " ++ openApiObjectLiteralFromLocalFields fields ++ "\n\n"

def openApiLocalToJsonInstancesLean
    (references : List String) : String :=
  String.join <| references.map fun schemaName =>
    "  let _ : Lean.ToJson " ++ schemaBodyTypeName schemaName ++ " :=\n" ++
    "    { toJson := " ++ schemaBodyToJsonName schemaName ++ " }\n"

def openApiLocalFromJsonInstancesLean
    (references : List String) : String :=
  String.join <| references.map fun schemaName =>
    "  let _ : Lean.FromJson " ++ schemaBodyTypeName schemaName ++ " :=\n" ++
    "    { fromJson? := " ++ schemaBodyFromJsonName schemaName ++ " }\n"

structure ObjectConstraints where
  additionalProperties : Bool := true
  minProperties : Nat := 0

private def objectChecks (fields : List OpenApiGeneratedField) (checks : ObjectConstraints) : String :=
  if checks.additionalProperties && checks.minProperties == 0 then "" else
  let names := String.intercalate ", " (fields.map (leanStringLiteral ·.sourceName))
  "    let entries ← json.getObj?\n" ++
  (if checks.additionalProperties then "" else
    "    for (name, _) in entries.toList do\n" ++
    "      unless ([" ++ names ++ "] : List String).contains name do\n" ++
    "        throw (\"unknown field \" ++ name)\n") ++
  (if checks.minProperties == 0 then "" else
    "    if entries.size < " ++ toString checks.minProperties ++
    " then throw \"object has fewer than minProperties fields\"\n")

def openApiObjectNamedJsonCodecsLean
    (typeName toJsonName fromJsonName : String)
    (fields : List OpenApiGeneratedField)
    (localCodecSchemas : List String) (checks : ObjectConstraints := {}) : String :=
  "def " ++ toJsonName ++ " (value : " ++ typeName ++ ") : Lean.Json :=\n" ++
  openApiLocalToJsonInstancesLean localCodecSchemas ++
  "  Lean.Json.mkObj (" ++ openApiJsonObjectPairsLean fields ++ ")\n\n" ++
  "def " ++ fromJsonName ++
    " (json : Lean.Json) : Except String " ++ typeName ++ " := do\n" ++
  openApiLocalFromJsonInstancesLean localCodecSchemas ++
  "  let decoded : " ++ typeName ++ " ← (do\n" ++
  openApiFromJsonObjectBindingLean fields ++
  decodeJsonFields fields ++ objectChecks fields checks ++
  "    pure " ++ openApiObjectLiteralFromLocalFields fields ++ "\n" ++
  "  )\n" ++
  "  pure decoded\n\n"

def openApiJsonInstancesFromNamedCodecsLean
    (typeName toJsonName fromJsonName : String) : String :=
  "instance : Lean.ToJson " ++ typeName ++ " where\n" ++
  "  toJson := " ++ toJsonName ++ "\n\n" ++
  "instance : Lean.FromJson " ++ typeName ++ " where\n" ++
  "  fromJson? := " ++ fromJsonName ++ "\n\n"

def openApiBindingFieldExpr (sourceExpr : String) (field : OpenApiGeneratedField) : String :=
  sourceExpr ++ "." ++ field.leanName

def openApiBindingLiteral (sourceExpr : String) (fields : List OpenApiGeneratedField) : String :=
  let assignments :=
    fields.map fun field =>
      field.leanName ++ " := " ++ openApiBindingFieldExpr sourceExpr field
  if assignments.isEmpty then
    "{}"
  else
    "{ " ++ String.intercalate ", " assignments ++ " }"

def collectRequestSchemaNames (schemas : List OpenApiOperationSchemas) : List String :=
  List.eraseDups <| schemas.filterMap fun operation => operation.requestSchema

def collectResponseSchemaNames (schemas : List OpenApiOperationSchemas) : List String :=
  List.eraseDups <| schemas.foldl
    (fun names operation => names ++ operation.responseSchemas.map (fun response => response.schemaName))
    []

def openApiParameter? (doc : OpenApiYaml) (parameterName : String) : Option OpenApiYaml :=
  Value.getPath? doc ["components", "parameters", parameterName]

def openApiOperationSchema? (schemas : List OpenApiOperationSchemas) (operationId : String)
    : Option OpenApiOperationSchemas :=
  schemas.find? fun schema => schema.operationId = operationId

def qualifyOpenApiName (moduleName name : String) : String :=
  if moduleName.isEmpty then name else moduleName ++ "." ++ name

def openApiOperationContext
    (config : OperationBindingConfig)
    (schemas : List OpenApiOperationSchemas)
    (operationId : String)
    : OpenApiContext :=
  match openApiOperationSchema? schemas operationId with
  | none => emptyOpenApiContext
  | some schema =>
      let requestBinders :=
        match schema.requestSchema with
        | none => []
        | some _ =>
            [ { name := "requestBody"
                typeExpr := qualifyOpenApiName config.generatedNamespace
                  (operationRequestBodyTypeName operationId) } ]
      let parameterBinders :=
        if schema.parameterRefs.isEmpty then
          []
        else
            [ { name := "requestParams"
                typeExpr := qualifyOpenApiName config.generatedNamespace
                  (operationRequestParamsTypeName operationId) } ]
      let requestAssumptions :=
        match schema.requestSchema with
        | none => []
        | some _ =>
            [ qualifyOpenApiName config.generatedNamespace
                (operationRequestBodyBindingName operationId) ++
              " " ++ config.httpRequestExpr ++ " requestBody" ]
      let parameterAssumptions :=
        if schema.parameterRefs.isEmpty then
          []
        else
            [ qualifyOpenApiName config.generatedNamespace
                (operationRequestParamsBindingName operationId) ++
              " " ++ config.httpRequestExpr ++ " requestParams" ]
      { binders := requestBinders ++ parameterBinders
        assumptions := requestAssumptions ++ parameterAssumptions }

def openApiResponseBodyContext
    (config : OperationBindingConfig)
    (operationId statusCode : String)
    (schemaName : Option String)
    : OpenApiContext :=
  match schemaName with
  | none => emptyOpenApiContext
  | some _ =>
      { binders :=
          [ { name := "responseBody"
              typeExpr := qualifyOpenApiName config.generatedNamespace
                (operationResponseStatusBodyTypeName operationId statusCode) } ]
        assumptions :=
          [ qualifyOpenApiName config.generatedNamespace
              (operationResponseStatusBodyBindingName operationId statusCode) ++
            " " ++ config.responseExpr ++ " responseBody" ] }

def contextualOpenApiStatement (property : OpenApiProperty) : String :=
  let trimmed := property.statement.trimAscii.toString
  if "∀".isPrefixOf trimmed || "forall ".isPrefixOf trimmed then
    property.statement
  else
    let binderText := renderOpenApiBinders property.context.binders
    let assumptionText := renderOpenApiAssumptions property.specName property.context.assumptions
    if binderText.isEmpty then
      assumptionText ++ property.statement
    else
      "∀ " ++ binderText ++ ",
" ++ assumptionText ++
      "  " ++ property.statement

def openApiPropertyName (property : OpenApiProperty) : String :=
  sanitizeOpenApiName (property.operationId ++ "_" ++ property.propertyId)

def openApiPropertyDefinition (property : OpenApiProperty) : String :=
  let name := openApiPropertyName property
  let statement := contextualOpenApiStatement property
  "def " ++ name ++ " : Prop :=
  " ++ statement ++ "
"

def openApiPropertyTheoremField (property : OpenApiProperty) : String :=
  "  " ++ openApiPropertyName property ++ " : " ++ openApiPropertyName property ++ "\n"

/-- A literal retains its URI encoding; a template parameter is a separate syntax node. -/
inductive PathTemplateSegment where
  | literal (value : Std.Http.URI.EncodedSegment)
  | parameter (name : String)

structure PathTemplate where
  private mk ::
  source : String
  segments : List PathTemplateSegment

namespace PathTemplate

private def freshMarker (source : String) : Nat → String → String
  | 0, markerPrefix => markerPrefix
  | fuel + 1, markerPrefix =>
      if source.contains markerPrefix then freshMarker source fuel (markerPrefix ++ "x")
      else markerPrefix

/-- Lex only the template holes; Std.Http owns all URI parsing and percent encoding. -/
def parse (source : String) : Except String PathTemplate := do
  unless source.startsWith "/" do throw "must start with `/`"
  let markerPrefix := freshMarker source (source.length + 1) "pdd-path-parameter"
  let mut encoded := ""
  let mut parameter : Option String := none
  let mut holes : List (String × String) := []
  for character in source.toList do
    match character, parameter with
    | '{', none => parameter := some ""
    | '{', some _ => throw "contains a malformed path-template parameter"
    | '}', none => throw "contains an unmatched path-template brace"
    | '}', some name =>
        if name.isEmpty then throw "contains an empty path-template parameter"
        let marker := markerPrefix ++ toString holes.length
        holes := holes ++ [(marker, name)]
        encoded := encoded ++ marker
        parameter := none
    | character, some name =>
        if character == '/' || character == '?' || character == '#' then
          throw "contains a malformed path-template parameter"
        parameter := some (name.push character)
    | character, none => encoded := encoded.push character
  if parameter.isSome then throw "contains an unclosed path-template parameter"
  let uriPath ←
    match Std.Http.RequestTarget.parse? encoded with
    | some (.originForm path none) => pure path
    | some (.originForm _ (some _)) => throw "must not contain a query string"
    | _ => throw "is not a valid HTTP origin-form path"
  let segments ← uriPath.segments.toList.mapM fun segment => do
    let raw := toString segment
    match holes.find? (fun hole => hole.fst == raw) with
    | some (_, name) => pure (.parameter name)
    | none =>
        if holes.any (fun hole => raw.contains hole.fst) then
          throw "path-template parameters must occupy an entire segment"
        if segment.decode.isNone then
          throw "contains a literal path segment that is not valid UTF-8"
        pure (.literal segment)
  pure { source, segments }

def parameterNames (path : PathTemplate) : List String :=
  path.segments.filterMap fun
    | .parameter name => some name
    | .literal _ => none

def parameterIndex? (path : PathTemplate) (name : String) : Option Nat :=
  let rec visit (index : Nat) : List PathTemplateSegment → Option Nat
    | [] => none
    | .parameter candidate :: rest =>
        if candidate == name then some index else visit (index + 1) rest
    | .literal _ :: rest => visit (index + 1) rest
  visit 0 path.segments

end PathTemplate

/- Compare decoded segments, just as the generated matcher does. A path can
   specialize another at one or more positions. Crossing specializations
   have no unique winner, even if their parameter names differ. -/
private def PathTemplate.overlap (a b : PathTemplate) : Bool :=
  a.segments.length == b.segments.length &&
    (a.segments.zip b.segments).all fun
      | (.literal x, .literal y) => x.decode == y.decode
      | _ => true

private def PathTemplate.specializes (a b : PathTemplate) : Bool :=
  (a.segments.zip b.segments).any fun
    | (.literal _, .parameter _) => true
    | _ => false

private def orderedRoutePatterns (source : String) (paths : List PathTemplate) :
    Except String (List PathTemplate) := do
  let mut ordered : List PathTemplate := []
  for path in paths do
    for other in ordered do
      if path.overlap other && path.specializes other == other.specializes path then
        throw s!"{source}: ambiguous HTTP paths `{other.source}` and `{path.source}`"
    let (earlier, later) := ordered.span fun other =>
      !(path.overlap other && path.specializes other)
    ordered := earlier ++ path :: later
  return ordered

structure OpenApiEndpointOperation where
  path : PathTemplate
  methodName : String
  operationId : String

structure HttpRouteRenderConfig where
  endpointIdType : String := "EndpointId"

structure OpenApiRequestBodyDerivedAssignment where
  operationId : String
  targetFieldName : String
  valueExpr : String
  fromCredential : Bool := false
  fromRequestHead : Bool := false

structure OpenApiSecurityRenderConfig where
  /--
  Enriches an application request body with the source-preserving credential
  presentation selected from the operation's OpenAPI security requirements.
  The expression must have the shape
  `RequestBody -> Credential.Presentation -> RequestBody`.
  -/
  requestBodyWithPresentationExpr : Option String := none
  credentialCookieName : Option String := none
  credentialCookieOptionsExpr : String := "{}"
  credentialCookieValueFromReleaseExpr : Option String := none
  credentialHeaderValueFromReleaseExpr : Option String := none

structure OpenApiHttpServerRenderConfig where
  imports : List String
  /-- Domain types and codecs needed by the pure HTTP boundary. -/
  wireImports : List String := []
  nullaryOperations : List String := []
  namespaceName : String
  openNamespaces : List String := []
  openApiPropertiesNamespace : String
  /-- Application proof that successful runtime actions induce the binders and
  assumptions consumed by the generated OpenAPI property theorems. -/
  runtimePropertiesRefinementType : String
  /-- Certificate expected by the HTTP handler; defaults to the configured property namespace. -/
  propertiesHoldType : Option String := none
  httpRequestBodyType : String
  httpRequestType : String
  httpResponseType : String
  applicationRequestType : String
  domainResponseType : String
  /-- Extracts the operation/status-specific payload from a domain response.
  The expression must have the shape `DomainResponse -> Option Payload`. -/
  responsePayloadExpr? : Option (String → Nat → String → String) := none
  releaseType : String
  /-- Custom projection for adapters without wire properties. -/
  applicationRequestFromHttpRequestExpr : String :=
    "fun _ request => match request.body with | some body => .ok body | none => .error \"routed HTTP request has no application request\""
  /-- Custom body construction for adapters without wire properties. -/
  applicationRequestToHttpRequestBodyExpr : String := "id"
  /-- Transport body used only when no OpenAPI route matched. -/
  unroutedHttpRequestBodyExpr : String := "none"
  encodeResponseExpr : String
  routeNotFoundResponseExpr : String
  headersFromReleaseExpr : String := "fun _ => pure []"
  requestBodyDerivedAssignments :
    List OpenApiRequestBodyDerivedAssignment := []
  runtimeFailureType : String
  failureResponseFromStatusExpr : String
  applicationFailureFromMessageExpr : String
  unexpectedFailureFromMessageExpr : String
  runtimeFailureMessageExpr : String
  endpointIdType : String := "EndpointId"
  effectType : String
  /-- Raw body reading and decoding can reject every routed operation. -/
  requireTransportBadRequestResponse : Bool := true
  security? : Option OpenApiSecurityRenderConfig := none

def asciiUpperChar : Char -> Char
  | 'a' => 'A'
  | 'b' => 'B'
  | 'c' => 'C'
  | 'd' => 'D'
  | 'e' => 'E'
  | 'f' => 'F'
  | 'g' => 'G'
  | 'h' => 'H'
  | 'i' => 'I'
  | 'j' => 'J'
  | 'k' => 'K'
  | 'l' => 'L'
  | 'm' => 'M'
  | 'n' => 'N'
  | 'o' => 'O'
  | 'p' => 'P'
  | 'q' => 'Q'
  | 'r' => 'R'
  | 's' => 'S'
  | 't' => 'T'
  | 'u' => 'U'
  | 'v' => 'V'
  | 'w' => 'W'
  | 'x' => 'X'
  | 'y' => 'Y'
  | 'z' => 'Z'
  | other => other

def capitalizeAscii (text : String) : String :=
  match text.toList with
  | [] => ""
  | first :: rest => String.ofList (asciiUpperChar first :: rest)

def openApiOperationPropertyTheoremStructureName (operationId : String) : String :=
  capitalizeAscii (sanitizeOpenApiName operationId) ++ "PropertyTheorems"

def openApiOperationPropertyTheoremFieldName (operationId : String) : String :=
  sanitizeLeanIdentifier "operation" (sanitizeOpenApiName operationId)

def leanEndpointConstructorName (operationId : String) : String :=
  sanitizeLeanIdentifier "endpoint" (sanitizeOpenApiName operationId)

def applicationRequestBuilderName (operationId : String) : String :=
  "mk" ++ capitalizeAscii (sanitizeOpenApiName operationId)

def pathWords (path : PathTemplate) : List String :=
  path.segments.foldl
    (fun words segment =>
      match segment with
      | .parameter name => words ++ ["by", name]
      | .literal encoded =>
          let value := encoded.decode.getD (toString encoded)
          if value.isEmpty then words ++ ["empty"]
          else words ++ (value.splitOn "-" |>.filter fun word => !word.isEmpty))
    []

def leanHttpPathConstructorName (path : PathTemplate) : String :=
  let words := pathWords path
  let raw :=
    match words with
    | [] => "root"
    | first :: rest => first ++ String.join (rest.map capitalizeAscii)
  sanitizeLeanIdentifier "path" raw

def uniqueEndpointPaths (endpoints : List OpenApiEndpointOperation) : List PathTemplate :=
  endpoints.foldl
    (fun paths endpoint =>
      if paths.any (fun path => path.source == endpoint.path.source) then paths
      else paths ++ [endpoint.path])
    []

def openApiMethodConstructorName (methodName : String) : String :=
  match methodName with
  | "get" => ".get"
  | "post" => ".post"
  | "put" => ".put"
  | "patch" => ".patch"
  | "delete" => ".delete"
  | "options" => ".options"
  | "head" => ".head"
  | other => "." ++ other

def openApiPathPatternLean (path : PathTemplate) : String :=
  "[" ++ String.intercalate ", "
    (path.segments.map fun segment =>
      match segment with
      | .parameter name => sanitizeLeanIdentifier "pathParam" name
      | .literal encoded => leanStringLiteral (encoded.decode.getD (toString encoded))) ++ "]"

def openApiHttpPathConstructorDefinition (path : PathTemplate) : String :=
  let parameters := path.parameterNames
  let arguments := String.join <| parameters.map fun name =>
    " (" ++ sanitizeLeanIdentifier "pathParam" name ++ " : String)"
  "  | " ++ leanHttpPathConstructorName path ++ arguments ++ "\n"

def openApiHttpPathConstructorPattern (path : PathTemplate) : String :=
  let wildcards := String.join <| path.parameterNames.map fun _ => " _"
  "." ++ leanHttpPathConstructorName path ++ wildcards

def openApiHttpPathConstructorValue (path : PathTemplate) : String :=
  let arguments := String.join <| path.parameterNames.map fun name =>
    " " ++ sanitizeLeanIdentifier "pathParam" name
  "." ++ leanHttpPathConstructorName path ++ arguments

def openApiHttpPathEncodeExpr (path : PathTemplate) : String :=
  let base := "Std.Http.URI.Path.parseOrRoot \"/\""
  let encodedPath := path.segments.foldl
    (fun expression segment =>
      match segment with
      | .parameter name =>
          "(" ++ expression ++ ").append " ++ sanitizeLeanIdentifier "pathParam" name
      | .literal encoded =>
          "(" ++ expression ++ ").appendEncoded (Std.Http.URI.EncodedString.ofString! " ++
            leanStringLiteral (toString encoded) ++ ")")
    base
  "Std.Http.RequestTarget.originForm (" ++ encodedPath ++ ") none"

def openApiHttpPathDefinitionsLeanFromEndpoints
    (sourceName : String)
    (config : HttpRouteRenderConfig)
    (endpoints : List OpenApiEndpointOperation)
    : Except String String :=
  let endpointConstructorDuplicates :=
    PddCore.duplicateStrings (endpoints.map fun endpoint =>
      leanEndpointConstructorName endpoint.operationId)
  let pathConstructorDuplicates :=
    PddCore.duplicateStrings
      (uniqueEndpointPaths endpoints |>.map leanHttpPathConstructorName)
  match endpointConstructorDuplicates, pathConstructorDuplicates with
  | duplicate :: _, _ =>
      .error
        s!"policy violation: {sourceName} generates duplicate EndpointId constructor `{duplicate}`"
  | [], duplicate :: _ =>
      .error
        s!"policy violation: {sourceName} generates duplicate HttpPath constructor `{duplicate}`"
  | [], [] => do
      let paths := uniqueEndpointPaths endpoints
      let patterns ← orderedRoutePatterns sourceName paths
      pure <|
        "inductive HttpPath where
" ++ String.join (paths.map fun path =>
  openApiHttpPathConstructorDefinition path) ++
"deriving DecidableEq, Repr

def route : Std.Http.Method -> HttpPath -> Option " ++ config.endpointIdType ++ "
" ++ String.join (endpoints.map fun endpoint =>
  "  | " ++ openApiMethodConstructorName endpoint.methodName ++
    ", " ++ openApiHttpPathConstructorPattern endpoint.path ++
    " => some ." ++ leanEndpointConstructorName endpoint.operationId ++ "\n") ++
"  | _, _ => none

def decodeHttpPath (target : Std.Http.RequestTarget) : Option HttpPath :=
  match target.path.toDecodedSegments.toList with
" ++ String.join (patterns.map fun path =>
  "  | " ++ openApiPathPatternLean path ++
    " => some (" ++ openApiHttpPathConstructorValue path ++ ")\n") ++
"  | _ => none

def encodeHttpPath : HttpPath -> Std.Http.RequestTarget
" ++ String.join (paths.map fun path =>
  "  | " ++ openApiHttpPathConstructorValue path ++
    " => " ++ openApiHttpPathEncodeExpr path ++ "\n") ++
"\n"

def renderLeanImports (imports : List String) : String :=
  String.join (imports.map fun moduleName => "import " ++ moduleName ++ "\n")

def renderLeanOpenNamespaces (namespaces : List String) : String :=
  String.join (namespaces.map fun namespaceName => "open " ++ namespaceName ++ "\n")

def schemaPath (path : String) (part : String) : String :=
  if path.isEmpty then part else path ++ "." ++ part

def renderOpenApiPropertyTheoremStructure
    (structureName holdName : String)
    (properties : List OpenApiProperty)
    (boundaryFields : String := "")
    : String :=
  let operationIds := List.eraseDups (properties.map (·.operationId))
  let operationStructures := String.join <| operationIds.map fun operationId =>
    let operationProperties := properties.filter (·.operationId == operationId)
    "structure " ++ openApiOperationPropertyTheoremStructureName operationId ++ " where\n" ++
      String.join (operationProperties.map openApiPropertyTheoremField) ++ "\n"
  let rootFields :=
    if operationIds.isEmpty then
      "  noProperties : Unit := ()\n"
    else
      String.join <| operationIds.map fun operationId =>
        "  " ++ openApiOperationPropertyTheoremFieldName operationId ++ " : " ++
          openApiOperationPropertyTheoremStructureName operationId ++ "\n"
  operationStructures ++
  "structure " ++ structureName ++ " where\n" ++
  boundaryFields ++ rootFields ++
  "\n" ++
  "def " ++ holdName ++ " : Prop :=\n" ++
  "  Nonempty " ++ structureName ++ "\n"

def openApiServerOperationPattern (operationId : String) : String :=
  "some ." ++ leanEndpointConstructorName operationId

def openApiServerBodyType
    (config : OpenApiHttpServerRenderConfig)
    (typeName : String)
    : String :=
  qualifyOpenApiName config.openApiPropertiesNamespace typeName

def openApiHttpServerRequestBodyDecodeName (operationId : String) : String :=
  sanitizeOpenApiName operationId ++ "DecodeRequestBody"

def openApiHttpServerRequestParamsParseName (operationId : String) : String :=
  sanitizeOpenApiName operationId ++ "ParseRequestParams"

def openApiHttpServerResponseJsonName (operationId statusCode : String) : String :=
  sanitizeOpenApiName operationId ++ "Response" ++ statusCode ++ "Json"

def openApiQueryParserLine (field : OpenApiGeneratedField) : String :=
  let stringEncoded :=
    if field.constraints.kind == .string then
      "true"
    else
      "false"
  let decoder :=
    match field.presence with
    | .required => "PddHttpProfile.Json.requiredQueryAs"
    | .optional => "PddHttpProfile.Json.optionalQueryAs"
    | .defaulted _ => "PddHttpProfile.Json.defaultedQueryAs"
  let defaultArgument :=
    match field.presence with
    | .defaulted expression => " (" ++ expression ++ ")"
    | _ => ""
  "  let " ++ field.leanName ++ " : " ++ field.typeExpr ++ " ←\n" ++
    "    " ++ decoder ++ " query " ++ leanStringLiteral field.sourceName ++
      " " ++ stringEncoded ++ defaultArgument ++ "\n"

def openApiPathParserLine
    (field : OpenApiGeneratedField)
    (segmentIndex : Nat) : String :=
  let stringEncoded :=
    if field.constraints.kind == .string then "true" else "false"
  "  let " ++ field.leanName ++ "Source ←\n" ++
    "    match target.path.toDecodedSegments[" ++ toString segmentIndex ++ "]? with\n" ++
    "    | some value => pure value\n" ++
    "    | none => throw " ++
      leanStringLiteral ("missing path parameter `" ++ field.sourceName ++ "`") ++ "\n" ++
    "  let " ++ field.leanName ++ " : " ++ field.typeExpr ++ " ←\n" ++
    "    PddHttpProfile.Json.requiredPathAs " ++ field.leanName ++
      "Source " ++ leanStringLiteral field.sourceName ++ " " ++ stringEncoded ++ "\n"

def openApiHttpServerResponseJsonCaseLean
    (operation : OpenApiOperationSchemas)
    : String :=
  let clauses := operation.responseSchemas.map fun responseSchema =>
    "    if status.toCode.toNat = " ++ responseSchema.statusCode ++ " then\n" ++
    "      some <$> " ++
      openApiHttpServerResponseJsonName operation.operationId
        responseSchema.statusCode ++ " response\n" ++
    "    else "
  let body :=
    if clauses.isEmpty then
      "    pure none\n"
    else
      String.join clauses ++ "pure none\n"
  "  | " ++ openApiServerOperationPattern operation.operationId ++ " =>\n" ++
    body

end OpenApi

end PddHttpProfile
