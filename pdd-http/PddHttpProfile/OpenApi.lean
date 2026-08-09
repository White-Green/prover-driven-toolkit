import L4YAML.Parser.Composition
import L4YAML.Spec.Types
import PddCore.Basic

namespace PddHttpProfile

namespace OpenApi

abbrev OpenApiYaml := L4YAML.YamlValue

namespace Value

def asString? (value : OpenApiYaml) : Option String :=
  L4YAML.YamlValue.asString? value

def asSequence? (value : OpenApiYaml) : Option (List OpenApiYaml) :=
  match L4YAML.YamlValue.asArray? value with
  | some items => some items.toList
  | none => none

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

def sequenceAt (value : OpenApiYaml) (path : List String) : List OpenApiYaml :=
  match getPath? value path with
  | some child => (asSequence? child).getD []
  | _ => []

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

structure OpenApiPropertyObligationsRenderConfig where
  imports : List String
  namespaceName : String
  openNamespaces : List String := []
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

def readOpenApiYamlDocument (yaml : String) : IO OpenApiYaml := do
  match parseDocument yaml with
  | .ok doc => pure doc
  | .error _ => throw <| IO.userError "invalid OpenAPI YAML"

def openApiYamlStringAt? (value : OpenApiYaml) (path : List String) : Option String :=
  Value.stringAt? value path

def openApiYamlSequenceAt (value : OpenApiYaml) (path : List String) : List OpenApiYaml :=
  Value.sequenceAt value path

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
deriving DecidableEq, Repr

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
deriving Repr

structure OpenApiGeneratedField where
  sourceName : String
  leanName : String
  baseType : String
  typeExpr : String
  defaultExpr : Option String
  constraints : OpenApiFieldConstraints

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

def openApiEnumJsonInstancesLean
    (typeName : String)
    (entries : List (String × String))
    : String :=
  "instance : Lean.ToJson " ++ typeName ++ " where\n" ++
  "  toJson\n" ++
  String.join (entries.map fun entry =>
    "    | ." ++ entry.snd ++ " => Lean.Json.str " ++ leanStringLiteral entry.fst ++ "\n") ++
  "\ninstance : Lean.FromJson " ++ typeName ++ " where\n" ++
  "  fromJson? json := do\n" ++
  "    let value ← json.getStr?\n" ++
  "    match value with\n" ++
  String.join (entries.map fun entry =>
    "    | " ++ leanStringLiteral entry.fst ++ " => pure ." ++ entry.snd ++ "\n") ++
  "    | _ => throw (\"invalid " ++ typeName ++ " value `\" ++ value ++ \"`\")\n\n"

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
    if "Option ".isPrefixOf field.typeExpr then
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
  if "Option ".isPrefixOf field.typeExpr then
    "    let " ++ field.leanName ++ " : " ++ field.typeExpr ++ " ←\n" ++
    "      match object.get? " ++ leanStringLiteral field.sourceName ++ " with\n" ++
    "      | none => pure none\n" ++
    "      | some .null => throw " ++
      leanStringLiteral ("field `" ++ field.sourceName ++ "` must not be null") ++ "\n" ++
    "      | some value => some <$> " ++
      "(Lean.fromJson? value : Except String (" ++ field.baseType ++ "))\n"
  else match field.defaultExpr with
  | some defaultExpr =>
      "    let " ++ field.leanName ++ " : " ++ field.typeExpr ++ " ←\n" ++
      "      match object.get? " ++ leanStringLiteral field.sourceName ++ " with\n" ++
      "      | none => pure (" ++ defaultExpr ++ ")\n" ++
      "      | some .null => throw " ++
        leanStringLiteral ("field `" ++ field.sourceName ++ "` must not be null") ++ "\n" ++
      "      | some value => " ++
        "(Lean.fromJson? value : Except String (" ++ field.typeExpr ++ "))\n"
  | none =>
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
  if "Option ".isPrefixOf field.typeExpr then
    let checks := openApiConstraintChecks field "value"
    if checks.isEmpty then
      ""
    else
      "    let _ : Unit ←\n" ++
      "      match (" ++ field.leanName ++ " : " ++ field.typeExpr ++ ") with\n" ++
      "      | some value =>\n" ++
      openApiValidationChecksLean "          " checks ++
      "      | none => pure ()\n"
  else
    openApiValidationChecksLean "    "
      (openApiConstraintChecks field field.leanName)

def openApiQueryValidateFieldLean (field : OpenApiGeneratedField) : String :=
  if "Option ".isPrefixOf field.typeExpr then
    let checks := openApiConstraintChecks field "value"
    if checks.isEmpty then
      ""
    else
      "  let _ : Unit ←\n" ++
      "    match (" ++ field.leanName ++ " : " ++ field.typeExpr ++ ") with\n" ++
      "    | some value =>\n" ++
      openApiValidationChecksLean "        " checks ++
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
  if fields.any (fun field => field.defaultExpr.isSome) then
    "    let object ← json.getObj?\n"
  else if fields.isEmpty then
    "    let _ ← json.getObj?\n"
  else
    ""

def openApiObjectJsonInstancesLean (typeName : String) (fields : List OpenApiGeneratedField) : String :=
  "instance : Lean.ToJson " ++ typeName ++ " where\n" ++
  "  toJson value :=\n" ++
  "    Lean.Json.mkObj (" ++ openApiJsonObjectPairsLean fields ++ ")\n\n" ++
  "instance : Lean.FromJson " ++ typeName ++ " where\n" ++
  "  fromJson? json := do\n" ++
  openApiFromJsonObjectBindingLean fields ++
  String.join (fields.map openApiJsonReadFieldLean) ++
  String.join (fields.map openApiJsonValidateFieldLean) ++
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

def openApiObjectNamedJsonCodecsLean
    (typeName toJsonName fromJsonName : String)
    (fields : List OpenApiGeneratedField)
    (localCodecSchemas : List String) : String :=
  "def " ++ toJsonName ++ " (value : " ++ typeName ++ ") : Lean.Json :=\n" ++
  openApiLocalToJsonInstancesLean localCodecSchemas ++
  "  Lean.Json.mkObj (" ++ openApiJsonObjectPairsLean fields ++ ")\n\n" ++
  "def " ++ fromJsonName ++
    " (json : Lean.Json) : Except String " ++ typeName ++ " := do\n" ++
  openApiLocalFromJsonInstancesLean localCodecSchemas ++
  "  let decoded : " ++ typeName ++ " ← (do\n" ++
  openApiFromJsonObjectBindingLean fields ++
  String.join (fields.map openApiJsonReadFieldLean) ++
  String.join (fields.map openApiJsonValidateFieldLean) ++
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

structure OpenApiEndpointOperation where
  pathName : String
  methodName : String
  operationId : String
  specName : Option String

structure HttpRouteRenderConfig where
  endpointIdType : String := "EndpointId"

structure OpenApiRequestBodyDerivedAssignment where
  operationId : String
  targetFieldName : String
  valueExpr : String

structure OpenApiSecurityRenderConfig where
  /--
  Enriches an application request body with the source-preserving credential
  presentation selected from the operation's OpenAPI security requirements.
  The expression must have the shape
  `RequestBody -> Credential.Presentation -> RequestBody`.
  -/
  requestBodyWithPresentationExpr : String
  credentialCookieName : Option String := none
  credentialCookieOptionsExpr : String := "{}"
  credentialCookieValueFromReleaseExpr : Option String := none
  credentialCookieSetOperationIds : List String := []
  credentialCookieClearOperationIds : List String := []

structure OpenApiHttpServerRenderConfig where
  imports : List String
  namespaceName : String
  openNamespaces : List String := []
  openApiPropertiesNamespace : String
  /-- Application proof that successful runtime actions induce the binders and
  assumptions consumed by the generated OpenAPI property theorems. -/
  runtimePropertiesRefinementType : String
  httpRequestBodyType : String
  httpRequestType : String
  httpResponseType : String
  applicationRequestType : String
  domainResponseType : String
  /-- Extracts the operation/status-specific payload from a domain response.
  The expression must have the shape `DomainResponse -> Option Payload`. -/
  responsePayloadExpr? : Option (String → Nat → String → String) := none
  releaseType : String
  /-- `EndpointId -> HttpRequest -> Except String ApplicationRequest`. -/
  applicationRequestFromHttpRequestExpr : String
  /-- `ApplicationRequest -> HttpRequestBody`. -/
  applicationRequestToHttpRequestBodyExpr : String := "id"
  /-- Transport body used only when no OpenAPI route matched. -/
  unroutedHttpRequestBodyExpr : String
  encodeResponseExpr : String
  routeNotFoundResponseExpr : String
  headersFromReleaseExpr : String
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

def pathSegments (path : String) : List String :=
  path.splitOn "/" |>.filter fun segment => !segment.isEmpty

def pathTemplateParameter? (segment : String) : Option String :=
  if segment.startsWith "{" && segment.endsWith "}" then
    let name := String.ofList (segment.toList.drop 1).dropLast
    if name.isEmpty then none else some name
  else
    none

def pathTemplateParameterNames (path : String) : List String :=
  pathSegments path |>.filterMap pathTemplateParameter?

def pathTemplateParameterIndex? (path name : String) : Option Nat :=
  let rec visit (index : Nat) : List String -> Option Nat
    | [] => none
    | segment :: rest =>
        if pathTemplateParameter? segment == some name then some index
        else visit (index + 1) rest
  visit 0 (pathSegments path)

def pathTemplateForValidation (path : String) : String :=
  let segments := pathSegments path |>.map fun segment =>
    if (pathTemplateParameter? segment).isSome then "pdd-path-parameter"
    else segment
  "/" ++ String.intercalate "/" segments

def pathWords (path : String) : List String :=
  pathSegments path |>.foldl
    (fun words segment =>
      match pathTemplateParameter? segment with
      | some name => words ++ ["by", name]
      | none =>
          words ++ (segment.splitOn "-" |>.filter fun word => !word.isEmpty))
    []

def leanHttpPathConstructorName (path : String) : String :=
  let words := pathWords path
  let raw :=
    match words with
    | [] => "root"
    | first :: rest => first ++ String.join (rest.map capitalizeAscii)
  sanitizeLeanIdentifier "path" raw

def uniqueEndpointPaths (endpoints : List OpenApiEndpointOperation) : List String :=
  endpoints.foldl
    (fun paths endpoint =>
      if paths.contains endpoint.pathName then paths else paths ++ [endpoint.pathName])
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

def openApiPathPatternLean (path : String) : String :=
  "[" ++ String.intercalate ", "
    (pathSegments path |>.map fun segment =>
      match pathTemplateParameter? segment with
      | some name => sanitizeLeanIdentifier "pathParam" name
      | none => leanStringLiteral segment) ++ "]"

def openApiHttpPathConstructorDefinition (path : String) : String :=
  let parameters := pathTemplateParameterNames path
  let arguments := String.join <| parameters.map fun name =>
    " (" ++ sanitizeLeanIdentifier "pathParam" name ++ " : String)"
  "  | " ++ leanHttpPathConstructorName path ++ arguments ++ "\n"

def openApiHttpPathConstructorPattern (path : String) : String :=
  let wildcards := String.join <| pathTemplateParameterNames path |>.map fun _ => " _"
  "." ++ leanHttpPathConstructorName path ++ wildcards

def openApiHttpPathConstructorValue (path : String) : String :=
  let arguments := String.join <| pathTemplateParameterNames path |>.map fun name =>
    " " ++ sanitizeLeanIdentifier "pathParam" name
  "." ++ leanHttpPathConstructorName path ++ arguments

def openApiHttpPathEncodeExpr (path : String) : String :=
  let base := "Std.Http.URI.Path.parseOrRoot \"/\""
  let encodedPath := pathSegments path |>.foldl
    (fun expression segment =>
      let value :=
        match pathTemplateParameter? segment with
        | some name => sanitizeLeanIdentifier "pathParam" name
        | none => leanStringLiteral segment
      "(" ++ expression ++ ").append " ++ value)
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
  | [], [] =>
      let paths := uniqueEndpointPaths endpoints
      .ok <|
        "inductive HttpPath where
" ++ String.join (paths.map fun path =>
  openApiHttpPathConstructorDefinition path) ++
"deriving DecidableEq, Repr

def route : Std.Http.Method -> HttpPath -> Option " ++ config.endpointIdType ++ "
" ++ String.join (endpoints.map fun endpoint =>
  "  | " ++ openApiMethodConstructorName endpoint.methodName ++
    ", " ++ openApiHttpPathConstructorPattern endpoint.pathName ++
    " => some ." ++ leanEndpointConstructorName endpoint.operationId ++ "\n") ++
"  | _, _ => none

def decodeHttpPath (target : Std.Http.RequestTarget) : Option HttpPath :=
  match target.path.toDecodedSegments.toList with
" ++ String.join (paths.map fun path =>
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
  rootFields ++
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

def openApiHttpServerRequestBodyApplyName (operationId : String) : String :=
  sanitizeOpenApiName operationId ++ "ApplyRequestBody"

def openApiHttpServerRequestBodyDecodeName (operationId : String) : String :=
  sanitizeOpenApiName operationId ++ "DecodeRequestBody"

def openApiHttpServerRequestParamsParseName (operationId : String) : String :=
  sanitizeOpenApiName operationId ++ "ParseRequestParams"

def openApiHttpServerRequestParamsApplyName (operationId : String) : String :=
  sanitizeOpenApiName operationId ++ "ApplyRequestParams"

def openApiHttpServerResponseJsonName (operationId statusCode : String) : String :=
  sanitizeOpenApiName operationId ++ "Response" ++ statusCode ++ "Json"

def renderRecordUpdate (recordExpr : String) (assignments : List String) : String :=
  if assignments.isEmpty then
    recordExpr
  else
    "{ " ++ recordExpr ++ " with " ++
      String.intercalate ", " assignments ++ " }"

def openApiRequestBodyAssignments
    (config : OpenApiHttpServerRenderConfig)
    (operationId : String)
    (fields : List OpenApiGeneratedField)
    : List String :=
  fields.map (fun field =>
      field.leanName ++ " := requestBody." ++ field.leanName) ++
    (config.requestBodyDerivedAssignments.filterMap fun assignment =>
      if assignment.operationId == operationId then
        some (assignment.targetFieldName ++ " := " ++ assignment.valueExpr)
      else
        none)

def openApiRequestParamsAssignments
    (fields : List OpenApiGeneratedField)
    : List String :=
  fields.map fun field =>
    field.leanName ++ " := requestParams." ++ field.leanName

def openApiQueryParserLine (field : OpenApiGeneratedField) : String :=
  let stringEncoded :=
    if field.constraints.kind == .string then
      "true"
    else
      "false"
  let decoder :=
    if "Option ".isPrefixOf field.typeExpr then
      "PddHttpProfile.Json.optionalQueryAs"
    else
      "PddHttpProfile.Json.requiredQueryAs"
  "  let " ++ field.leanName ++ " : " ++ field.typeExpr ++ " ←\n" ++
    "    " ++ decoder ++ " query " ++ leanStringLiteral field.sourceName ++
      " " ++ stringEncoded ++ "\n"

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

def openApiHttpServerOperationRequestCaseLean
    (operation : OpenApiOperationSchemas)
    : String :=
  let opPattern := openApiServerOperationPattern operation.operationId
  let bodyStep :=
    match operation.requestSchema with
    | none => ""
    | some _ =>
        "      PddHttpProfile.Json.requireJsonRequestBody request.line.headers bodyText\n" ++
        "      let requestBody : " ++ operationRequestBodyTypeName operation.operationId ++
          " ← " ++ openApiHttpServerRequestBodyDecodeName operation.operationId ++
          " bodyText\n" ++
        "      let body := " ++ openApiHttpServerRequestBodyApplyName operation.operationId ++
          " body requestBody\n"
  let paramsStep :=
    if operation.parameterRefs.isEmpty then
      ""
    else
      "      let requestParams ← " ++ openApiHttpServerRequestParamsParseName operation.operationId ++
        " request.line.uri\n" ++
      "      let body := " ++ openApiHttpServerRequestParamsApplyName operation.operationId ++
        " body requestParams\n"
  "  | " ++ opPattern ++ " =>\n" ++
    bodyStep ++
    paramsStep ++
    "      pure (operation, { line := request.line, body := body })\n"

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

def openApiHttpServerCookieOperationCases
    (operationIds : List String)
    (body : String)
    : String :=
  String.join (operationIds.map fun operationId =>
    "  | " ++ openApiServerOperationPattern operationId ++ " =>\n" ++ body)

end OpenApi

end PddHttpProfile
