import PddHttpProfile.OpenApi
import PddHttpProfile.Form
import L4YAML.Schema.Schema
import Std.Http

namespace PddHttpProfile.OpenApi.Model

inductive Method where
  | get
  | post
  | put
  | patch
  | delete
  | options
  | head
deriving DecidableEq

inductive MediaType where
  | json
  | formUrlEncoded
  | utf8 (value : String)
deriving DecidableEq

def MediaType.value : MediaType -> String
  | .json => "application/json"
  | .formUrlEncoded => "application/x-www-form-urlencoded"
  | .utf8 value => value

structure SchemaDefaults where
  /-- An explicit Lean wire default supplied by x-pdd.defaultExpr. -/
  wireExpr : Option String
  /-- Standard OpenAPI annotation, materialized only by an opted-in domain field. -/
  annotation : Option OpenApiYaml

inductive Schema where
  | reference
      (component : String)
      (leanType : Option String)
      (defaults : SchemaDefaults)
  | string
      (values : List String)
      (leanType : Option String)
      (minLength maxLength : Option Nat)
      (defaults : SchemaDefaults)
  | integer
      (leanType : String)
      (minimum maximum : Option Int)
      (defaults : SchemaDefaults)
  | number
      (leanType : Option String)
      (defaults : SchemaDefaults)
  | boolean
      (leanType : Option String)
      (defaults : SchemaDefaults)
  | array
      (items : Schema)
      (leanType : Option String)
      (minItems maxItems : Option Nat)
      (defaults : SchemaDefaults)
  | object
      (fields : List (String × Schema))
      (required : List String)
      (checks : ObjectConstraints)
      (leanType : Option String)
      (defaults : SchemaDefaults)

inductive ParameterLocation where
  | query
  | path
deriving DecidableEq

structure Parameter where
  componentName : String
  sourceName : String
  location : ParameterLocation
  required : Bool
  schema : Schema

inductive CredentialHeaderAction where
  | issue
  | clear
deriving DecidableEq

structure ResponseHeader where
  name : String
  schema : Schema
  required : Bool
  credential : Option CredentialHeaderAction := none

inductive SecurityScheme where
  | apiKeyCookie (cookieName : String)
  | httpBearer (format : Option String)
  | httpBasic
deriving DecidableEq

structure SecurityRequirement where
  schemes : List String
deriving DecidableEq

structure Property where
  id : String
  statement : String
  context : OpenApiContext

structure Response where
  statusCode : Nat
  statusText : String
  schemaName : Option String
  mediaType : Option MediaType
  headers : List ResponseHeader
  properties : List Property
  failureCondition : Option String

def Response.issuesCredential (response : Response) : Bool :=
  response.headers.any fun header => header.credential == some .issue

structure Operation where
  path : String
  pathTemplate : PathTemplate
  method : Method
  operationId : String
  specName : Option String
  specStatement : Option String
  requestSchemaName : Option String
  requestMediaType : Option MediaType
  parameters : List Parameter
  responses : List Response
  security : List SecurityRequirement
  imports : List String
  context : OpenApiContext
  properties : List Property
  /-- Raw request conditions that must yield a 400 before dispatch. -/
  rejections : List (String × String) := []

structure Document where
  private mk ::
  schemas : List (String × Schema)
  operations : List Operation
  securitySchemes : List (String × SecurityScheme)
  globalSecurity : List SecurityRequirement
  defaultImports : List String
  globalContext : OpenApiContext

private def failure (sourceName path message : String) : Except String α :=
  throw s!"policy violation: {sourceName} `{path}` {message}"

private def strictMapping
    (sourceName path : String)
    (value : OpenApiYaml) :
    Except String (List (String × OpenApiYaml)) := do
  let pairs ←
    match L4YAML.YamlValue.asPairs? value with
    | some pairs => pure pairs.toList
    | none => failure sourceName path "must be a mapping"
  let entries ← pairs.mapM fun (key, child) =>
    match L4YAML.YamlValue.asString? key with
    | some text => pure (text, child)
    | none => failure sourceName path "contains a non-string key"
  match PddCore.duplicateStrings (entries.map Prod.fst) with
  | duplicate :: _ =>
      failure sourceName path s!"contains duplicate key `{duplicate}`"
  | [] => pure entries

private def strictSequence
    (sourceName path : String)
    (value : OpenApiYaml) :
    Except String (List OpenApiYaml) :=
  match L4YAML.YamlValue.asArray? value with
  | some items => pure items.toList
  | none => failure sourceName path "must be a sequence"

private def requiredMappingAt
    (sourceName path : String)
    (value : OpenApiYaml)
    (key : String) :
    Except String (List (String × OpenApiYaml)) :=
  match Value.get? value key with
  | some child => strictMapping sourceName (schemaPath path key) child
  | none => failure sourceName path s!"is missing required mapping `{key}`"

private def optionalMappingAt
    (sourceName path : String)
    (value : OpenApiYaml)
    (key : String) :
    Except String (List (String × OpenApiYaml)) :=
  match Value.get? value key with
  | some child => strictMapping sourceName (schemaPath path key) child
  | none => pure []

private def optionalSequenceAt
    (sourceName path : String)
    (value : OpenApiYaml)
    (key : String) :
    Except String (List OpenApiYaml) :=
  match Value.get? value key with
  | some child => strictSequence sourceName (schemaPath path key) child
  | none => pure []

private def requiredStringAt
    (sourceName path : String)
    (value : OpenApiYaml)
    (key : String) :
    Except String String :=
  match openApiYamlStringAt? value [key] with
  | some text =>
      if text.trimAscii.toString.isEmpty then
        failure sourceName (schemaPath path key) "must not be empty"
      else
        pure text
  | none => failure sourceName path s!"is missing string `{key}`"

private def optionalBoolAt
    (sourceName path : String)
    (value : OpenApiYaml)
    (key : String)
    (fallback : Bool := false) :
    Except String Bool :=
  match Value.get? value key with
  | none => pure fallback
  | some child =>
      match Value.asString? child with
      | some "true" => pure true
      | some "false" => pure false
      | _ => failure sourceName (schemaPath path key) "must be boolean"

private def ensureOnlyKeys
    (sourceName path : String)
    (entries : List (String × OpenApiYaml))
    (allowed : List String) :
    Except String Unit := do
  for (key, _) in entries do
    unless allowed.contains key || "x-".isPrefixOf key do
      failure sourceName path s!"uses unsupported key `{key}`"

private def ensureExactKeys
    (sourceName path : String)
    (entries : List (String × OpenApiYaml))
    (allowed : List String) :
    Except String Unit := do
  for (key, _) in entries do
    unless allowed.contains key do
      failure sourceName path s!"uses unsupported key `{key}`"

private def isLeanModuleStart (character : Char) : Bool :=
  ('a' ≤ character && character ≤ 'z') ||
    ('A' ≤ character && character ≤ 'Z') ||
    character == '_'

private def isLeanModuleRest (character : Char) : Bool :=
  isLeanModuleStart character ||
    ('0' ≤ character && character ≤ '9') ||
    character == '\''

private def isSupportedLeanModuleName (name : String) : Bool :=
  !name.isEmpty &&
    (name.splitOn ".").all fun segment =>
      match segment.toList with
      | [] => false
      | first :: rest =>
          isLeanModuleStart first && rest.all isLeanModuleRest

private def parseStringSequenceAt
    (sourceName path : String)
    (value : OpenApiYaml)
    (key : String) :
    Except String (List String) := do
  let items ← optionalSequenceAt sourceName path value key
  items.mapM fun item =>
    match Value.asString? item with
    | some text =>
        if text.trimAscii.toString.isEmpty then
          failure sourceName (schemaPath path key)
            "contains an empty string"
        else if !isSupportedLeanModuleName text then
          failure sourceName (schemaPath path key)
            s!"contains unsupported Lean module name `{text}`"
        else
          pure text
    | none =>
        failure sourceName (schemaPath path key)
          "must contain only strings"

private def method? : String -> Option Method
  | "get" => some .get
  | "post" => some .post
  | "put" => some .put
  | "patch" => some .patch
  | "delete" => some .delete
  | "options" => some .options
  | "head" => some .head
  | _ => none

private def schemaMetadataKeys : List String :=
  ["title", "description", "deprecated", "example", "examples"]

private def optionalNatAt
    (sourceName path : String)
    (value : OpenApiYaml)
    (key : String) :
    Except String (Option Nat) :=
  match Value.get? value key with
  | none => pure none
  | some _ =>
      match (openApiYamlStringAt? value [key]).bind String.toNat? with
      | some number => pure (some number)
      | none =>
          failure sourceName (schemaPath path key)
            "must be a natural number"

private def optionalIntAt
    (sourceName path : String)
    (value : OpenApiYaml)
    (key : String) :
    Except String (Option Int) :=
  match Value.get? value key with
  | none => pure none
  | some _ =>
      match (openApiYamlStringAt? value [key]).bind String.toInt? with
      | some number => pure (some number)
      | none =>
          failure sourceName (schemaPath path key)
            "must be an integer"

private def ensureOrdered
    [LE α] [DecidableRel (fun left right : α => left ≤ right)]
    (sourceName path lowerName upperName : String)
    (lower upper : Option α) :
    Except String Unit :=
  match lower, upper with
  | some lower, some upper =>
      unless lower ≤ upper do
        failure sourceName path
          s!"has `{lowerName}` greater than `{upperName}`"
  | _, _ => pure ()

private inductive SchemaUse where
  | component
  | field
  | arrayItem
  | responseHeader
deriving BEq

private partial def parseSchema
    (sourceName path : String)
    (doc schema : OpenApiYaml)
    (use : SchemaUse) :
    Except String Schema := do
  let entries ← strictMapping sourceName path schema
  match Value.get? schema "x-pdd" with
  | some extension =>
      let extensionPath := schemaPath path "x-pdd"
      let extensionEntries ← strictMapping sourceName extensionPath extension
      ensureExactKeys sourceName extensionPath extensionEntries
        ["leanType", "defaultExpr"]
  | none => pure ()
  let defaults : SchemaDefaults := ⟨openApiDefaultExpr? schema, Value.get? schema "default"⟩
  let leanType := openApiLeanTypeOverride? schema
  match leanType with
  | some value =>
      if value.trimAscii.toString.isEmpty then
        failure sourceName (schemaPath path "x-pdd.leanType")
          "must not be empty"
      else
        pure ()
  | none => pure ()
  match openApiYamlStringAt? schema ["$ref"] with
  | some reference =>
      if use == .responseHeader then
        failure sourceName path
          "response header schemas must be unconstrained strings"
      ensureOnlyKeys sourceName path entries
        (["$ref"] ++ schemaMetadataKeys)
      match extractOpenApiSchemaRef reference with
      | none =>
          failure sourceName path s!"has unsupported schema reference `{reference}`"
      | some component =>
          match openApiComponentSchema? doc component with
          | none =>
              failure sourceName path
                s!"references missing component schema `{component}`"
          | some _ => pure (.reference component leanType defaults)
  | none =>
      match openApiYamlStringAt? schema ["type"] with
      | some "string" =>
          ensureOnlyKeys sourceName path entries <|
            ["type", "enum", "minLength", "maxLength", "default"] ++
              schemaMetadataKeys
          let enumNodes ← optionalSequenceAt sourceName path schema "enum"
          let values ← enumNodes.mapM fun value =>
            match Value.asString? value with
            | some text => pure text
            | none => failure sourceName (schemaPath path "enum")
                "contains a non-string value"
          if (Value.get? schema "enum").isSome && values.isEmpty then
            failure sourceName (schemaPath path "enum") "must not be empty"
          else
            pure ()
          match PddCore.duplicateStrings
              (values.map (sanitizeLeanIdentifier "case")) with
          | duplicate :: _ =>
              failure sourceName (schemaPath path "enum")
                s!"contains values that collide as Lean constructor `{duplicate}`"
          | [] => pure ()
          let minLength ← optionalNatAt sourceName path schema "minLength"
          let maxLength ← optionalNatAt sourceName path schema "maxLength"
          ensureOrdered sourceName path "minLength" "maxLength"
            minLength maxLength
          match use with
          | .component =>
              if minLength.isSome || maxLength.isSome then
                failure sourceName path
                  "uses scalar constraints where the generated codec cannot enforce them; use an object field or a referenced enum component"
              else
                pure ()
          | .arrayItem =>
              if !values.isEmpty || minLength.isSome || maxLength.isSome then
                failure sourceName path
                  "uses constraints on array items that the generated codec cannot enforce; use a referenced component"
              else
                pure ()
          | .responseHeader =>
              if !values.isEmpty || minLength.isSome || maxLength.isSome ||
                  leanType.isSome then
                failure sourceName path
                  "response header schemas must be unconstrained strings"
              else
                pure ()
          | .field => pure ()
          pure
            (.string values leanType minLength maxLength defaults)
      | some "integer" =>
          ensureOnlyKeys sourceName path entries <|
            ["type", "minimum", "maximum", "default"] ++
              schemaMetadataKeys
          let minimum ← optionalIntAt sourceName path schema "minimum"
          let maximum ← optionalIntAt sourceName path schema "maximum"
          ensureOrdered sourceName path "minimum" "maximum"
            minimum maximum
          match use with
          | .component | .arrayItem =>
              if minimum.isSome || maximum.isSome then
                failure sourceName path
                  "uses integer constraints where the generated codec cannot enforce them; use an object field or query parameter"
              else
                pure ()
          | .responseHeader =>
              failure sourceName path
                "response header schemas must be unconstrained strings"
          | .field => pure ()
          let generatedLeanType :=
            leanType.getD <|
              match minimum with
              | some bound => if bound < 0 then "Int" else "Nat"
              | none => "Int"
          pure
            (.integer generatedLeanType minimum maximum defaults)
      | some "number" =>
          ensureOnlyKeys sourceName path entries <|
            ["type", "default"] ++ schemaMetadataKeys
          if use == .responseHeader then
            failure sourceName path
              "response header schemas must be unconstrained strings"
          pure (.number leanType defaults)
      | some "boolean" =>
          ensureOnlyKeys sourceName path entries <|
            ["type", "default"] ++ schemaMetadataKeys
          if use == .responseHeader then
            failure sourceName path
              "response header schemas must be unconstrained strings"
          pure (.boolean leanType defaults)
      | some "array" =>
          ensureOnlyKeys sourceName path entries <|
            ["type", "items", "minItems", "maxItems", "default"] ++
              schemaMetadataKeys
          let items ←
            match Value.get? schema "items" with
            | some items =>
                parseSchema sourceName (schemaPath path "items") doc items
                  .arrayItem
            | none => failure sourceName path "is an array without `items`"
          let minItems ← optionalNatAt sourceName path schema "minItems"
          let maxItems ← optionalNatAt sourceName path schema "maxItems"
          ensureOrdered sourceName path "minItems" "maxItems"
            minItems maxItems
          match use with
          | .component | .arrayItem =>
              if minItems.isSome || maxItems.isSome then
                failure sourceName path
                  "uses array constraints where the generated codec cannot enforce them; use an object field"
              else
                pure ()
          | .responseHeader =>
              failure sourceName path
                "response header schemas must be unconstrained strings"
          | .field => pure ()
          pure
            (.array items leanType minItems maxItems defaults)
      | some "object" =>
          ensureOnlyKeys sourceName path entries <|
            ["type", "properties", "required", "default", "additionalProperties", "minProperties"] ++
              schemaMetadataKeys
          match use with
          | .component => pure ()
          | .field | .arrayItem =>
              failure sourceName path
                "uses an inline object without a generated schema codec; define a component schema and reference it (x-pdd.leanType alone cannot enforce its fields)"
          | .responseHeader =>
              failure sourceName path
                "response header schemas must be unconstrained strings"
          let properties ←
            optionalMappingAt sourceName path schema "properties"
          match PddCore.duplicateStrings
              (properties.map fun property =>
                sanitizeLeanIdentifier "field" property.fst) with
          | duplicate :: _ =>
              failure sourceName (schemaPath path "properties")
                s!"contains names that collide as Lean field `{duplicate}`"
          | [] => pure ()
          let fields ← properties.mapM fun (name, fieldSchema) => do
            let parsed ←
              parseSchema sourceName (schemaPath path name) doc fieldSchema
                .field
            pure (name, parsed)
          let requiredNodes ←
            optionalSequenceAt sourceName path schema "required"
          let required ← requiredNodes.mapM fun value =>
            match Value.asString? value with
            | some text => pure text
            | none => failure sourceName (schemaPath path "required")
                "contains a non-string field name"
          match PddCore.duplicateStrings required with
          | duplicate :: _ =>
              failure sourceName (schemaPath path "required")
                s!"contains duplicate field `{duplicate}`"
          | [] =>
              for field in required do
                unless properties.any (fun property =>
                    property.fst == field) do
                  failure sourceName (schemaPath path "required")
                    s!"references unknown field `{field}`"
              let extra ← optionalBoolAt sourceName path schema "additionalProperties" true
              let minimum := (← optionalNatAt sourceName path schema "minProperties").getD 0
              if !extra && minimum > fields.length then
                failure sourceName path "minProperties exceeds the number of allowed fields"
              pure (.object fields required ⟨extra, minimum⟩ leanType defaults)
      | some unsupported =>
          failure sourceName path
            s!"has unsupported schema type `{unsupported}`"
      | none =>
          failure sourceName path
            "has no `type` or `$ref`"

private def schemaReference
    (sourceName path : String)
    (doc schema : OpenApiYaml) :
    Except String String := do
  let _ ← parseSchema sourceName path doc schema .field
  match openApiYamlStringAt? schema ["$ref"] with
  | some reference =>
      match extractOpenApiSchemaRef reference with
      | some component => pure component
      | none =>
          failure sourceName path
            s!"has unsupported schema reference `{reference}`"
  | none =>
      failure sourceName path
        "must use a component schema reference"

private inductive ContentRole where
  | request
  | response

private def parseMediaType
    (sourceName path value : String)
    (role : ContentRole) : Except String MediaType :=
  match role, value with
  | _, "application/json" => pure .json
  | .request, "application/x-www-form-urlencoded" =>
      pure .formUrlEncoded
  | .response, "application/x-www-form-urlencoded" =>
      pure (.utf8 value)
  | .response, "application/jwt" => pure (.utf8 value)
  | .response, value =>
      if "text/".isPrefixOf value then
        pure (.utf8 value)
      else
        failure sourceName path s!"uses unsupported response media type `{value}`"
  | .request, value =>
      failure sourceName path s!"uses unsupported request media type `{value}`"

private def parseContentSchema?
    (sourceName path : String)
    (doc value : OpenApiYaml)
    (role : ContentRole) :
    Except String (Option (MediaType × String)) := do
  match Value.get? value "content" with
  | none => pure none
  | some content =>
      let mediaTypes ←
        strictMapping sourceName (schemaPath path "content") content
      unless mediaTypes.length == 1 do
        failure sourceName (schemaPath path "content")
          "must contain exactly one supported media type"
      let (mediaTypeName, media) ←
        match mediaTypes with
        | [entry] => pure entry
        | _ =>
            failure sourceName (schemaPath path "content")
              "must contain exactly one supported media type"
      let mediaType ←
        parseMediaType sourceName (schemaPath path "content")
          mediaTypeName role
      let _ ← strictMapping sourceName
        (schemaPath path ("content." ++ mediaTypeName)) media
      let schema ←
        match Value.get? media "schema" with
        | some schema => pure schema
        | none =>
            failure sourceName
              (schemaPath path ("content." ++ mediaTypeName))
              "is missing `schema`"
      let schemaName ← schemaReference sourceName
        (schemaPath path ("content." ++ mediaTypeName ++ ".schema")) doc schema
      pure (some (mediaType, schemaName))

private def parseContext
    (sourceName path : String)
    (value : OpenApiYaml)
    (bindersKey assumptionsKey : String) :
    Except String OpenApiContext := do
  let binders ← optionalMappingAt sourceName path value bindersKey
  let parsedBinders ← binders.mapM fun (name, binderType) =>
    if name.trimAscii.toString.isEmpty then
      failure sourceName (schemaPath path bindersKey)
        "contains an empty binder name"
    else
      match Value.asString? binderType with
      | some typeExpr =>
          if typeExpr.trimAscii.toString.isEmpty then
            failure sourceName
              (schemaPath path (bindersKey ++ "." ++ name))
              "must not be empty"
          else
            pure { name := name, typeExpr := typeExpr }
      | none =>
          failure sourceName
            (schemaPath path (bindersKey ++ "." ++ name))
            "must be a Lean type string"
  let assumptionNodes ←
    optionalSequenceAt sourceName path value assumptionsKey
  let assumptions ← assumptionNodes.mapM fun assumption =>
    match Value.asString? assumption with
    | some statement =>
        if statement.trimAscii.toString.isEmpty then
          failure sourceName (schemaPath path assumptionsKey)
            "contains an empty statement"
        else
          pure statement
    | none =>
        failure sourceName (schemaPath path assumptionsKey)
          "must contain only Lean statement strings"
  pure { binders := parsedBinders, assumptions := assumptions }

private def parseProperties
    (sourceName path : String)
    (properties : List OpenApiYaml) :
    Except String (List Property) :=
  properties.mapM fun property => do
    let entries ← strictMapping sourceName path property
    ensureExactKeys sourceName path entries
      ["id", "statement", "binders", "assumptions"]
    let id ← requiredStringAt sourceName path property "id"
    let statement ←
      requiredStringAt sourceName path property "statement"
    let context ←
      parseContext sourceName path property "binders" "assumptions"
    pure { id := id, statement := statement, context := context }

private def parseParameter
    (sourceName operationPath : String)
    (doc : OpenApiYaml)
    (referenceNode : OpenApiYaml) :
    Except String Parameter := do
  let _ ← strictMapping sourceName operationPath referenceNode
  let reference ← requiredStringAt sourceName operationPath referenceNode "$ref"
  let componentName ←
    match extractOpenApiParameterRef reference with
    | some name => pure name
    | none =>
        failure sourceName operationPath
          s!"has unsupported parameter reference `{reference}`"
  let parameter ←
    match openApiParameter? doc componentName with
    | some parameter => pure parameter
    | none =>
        failure sourceName operationPath
          s!"references missing parameter `{componentName}`"
  let parameterPath := "components.parameters." ++ componentName
  let _ ← strictMapping sourceName parameterPath parameter
  let sourceNameValue ←
    requiredStringAt sourceName parameterPath parameter "name"
  let locationText ← requiredStringAt sourceName parameterPath parameter "in"
  let location ←
    match locationText with
    | "query" => pure ParameterLocation.query
    | "path" => pure ParameterLocation.path
    | other =>
        failure sourceName parameterPath
          s!"uses unsupported parameter location `{other}`"
  let required ← optionalBoolAt sourceName parameterPath parameter "required"
  if location == .path && !required then
    failure sourceName parameterPath
      "is a path parameter and must set `required: true`"
  match openApiYamlStringAt? parameter ["style"] with
  | some "form" =>
      unless location == .query do
        failure sourceName parameterPath
          "uses query style `form` for a path parameter"
  | some "simple" =>
      unless location == .path do
        failure sourceName parameterPath
          "uses path style `simple` for a query parameter"
  | none => pure ()
  | some style =>
    failure sourceName parameterPath
        s!"uses unsupported parameter style `{style}`"
  let schemaSource ←
    match Value.get? parameter "schema" with
    | some schema => pure schema
    | none => failure sourceName parameterPath "is missing `schema`"
  let schema ← parseSchema sourceName
    (schemaPath parameterPath "schema") doc schemaSource .field
  match openApiYamlStringAt? schemaSource ["type"] with
  | some "string" | some "integer" | some "number" | some "boolean" => pure ()
  | _ =>
      failure sourceName (schemaPath parameterPath "schema")
        "has a type unsupported by the generated query parser"
  pure
    { componentName := componentName
      sourceName := sourceNameValue
      location := location
      required := required
      schema := schema }

private def parseSecurityRequirements
    (sourceName path : String)
    (value : OpenApiYaml) :
    Except String (List SecurityRequirement) := do
  let requirements ← strictSequence sourceName path value
  requirements.mapM fun requirement => do
    let schemes ← strictMapping sourceName path requirement
    let names ← schemes.mapM fun (name, scopes) => do
      let scopeValues ← strictSequence sourceName
        (schemaPath path name) scopes
      unless scopeValues.isEmpty do
        failure sourceName (schemaPath path name)
          "must use an empty scope list for apiKey or HTTP bearer security"
      pure name
    if names.length > 1 then
      failure sourceName path
        "uses an AND security requirement; the generated credential adapter supports OR alternatives of single schemes"
    pure { schemes := names }

private def securityRequirementsAt?
    (sourceName path : String)
    (value : OpenApiYaml)
    (key : String) :
    Except String (Option (List SecurityRequirement)) :=
  match Value.get? value key with
  | none => pure none
  | some security =>
      some <$> parseSecurityRequirements sourceName
        (schemaPath path key) security

private def parseSecuritySchemes
    (sourceName : String)
    (doc : OpenApiYaml) :
    Except String (List (String × SecurityScheme)) := do
  let entries ←
    match Value.getPath? doc ["components", "securitySchemes"] with
    | none => pure []
    | some value =>
        strictMapping sourceName "components.securitySchemes" value
  entries.mapM fun (name, scheme) => do
    let path := "components.securitySchemes." ++ name
    let fields ← strictMapping sourceName path scheme
    match openApiYamlStringAt? scheme ["type"] with
    | some "apiKey" =>
        ensureOnlyKeys sourceName path fields
          ["type", "in", "name", "description"]
        unless openApiYamlStringAt? scheme ["in"] == some "cookie" do
          failure sourceName path
            "supports apiKey security only when `in: cookie`"
        let cookieName ← requiredStringAt sourceName path scheme "name"
        pure (name, .apiKeyCookie cookieName)
    | some "http" =>
        ensureOnlyKeys sourceName path fields
          ["type", "scheme", "bearerFormat", "description"]
        match openApiYamlStringAt? scheme ["scheme"] with
        | some "bearer" =>
            pure
              (name, .httpBearer
                (openApiYamlStringAt? scheme ["bearerFormat"]))
        | some "basic" =>
            if (openApiYamlStringAt? scheme ["bearerFormat"]).isSome then
              failure sourceName path
                "uses bearerFormat with HTTP Basic authentication"
            pure (name, .httpBasic)
        | some unsupported =>
            failure sourceName path
              s!"uses unsupported HTTP authentication scheme `{unsupported}`"
        | none => failure sourceName path "is missing string `scheme`"
    | some unsupported =>
        failure sourceName path
          s!"uses unsupported security scheme type `{unsupported}`"
    | none =>
        failure sourceName path "is missing string `type`"

private def parseResponseHeaders
    (sourceName path : String)
    (doc response : OpenApiYaml) :
    Except String (List ResponseHeader) := do
  let headers ← optionalMappingAt sourceName path response "headers"
  match PddCore.duplicateStrings (headers.map fun (name, _) => name.toLower) with
  | duplicate :: _ => failure sourceName path s!"declares header `{duplicate}` more than once"
  | [] => pure ()
  headers.mapM fun (name, header) => do
    let headerPath := schemaPath path ("headers." ++ name)
    let entries ← strictMapping sourceName headerPath header
    ensureOnlyKeys sourceName headerPath entries
      ["description", "schema", "x-pdd"]
    let (required, credential) ←
      match Value.get? header "x-pdd" with
      | none => pure (false, none)
      | some extension =>
          let extensionPath := schemaPath headerPath "x-pdd"
          let extensionEntries ←
            strictMapping sourceName extensionPath extension
          ensureExactKeys sourceName extensionPath extensionEntries
            ["required", "credential"]
          let required ← optionalBoolAt sourceName extensionPath extension "required"
          let credential ← match Value.get? extension "credential" with
            | none => pure none
            | some _ => do
              match ← requiredStringAt sourceName extensionPath extension "credential" with
              | "issue" => pure (some CredentialHeaderAction.issue)
              | "clear" =>
                unless name.toLower == "set-cookie" do
                  failure sourceName extensionPath "can clear a credential only via Set-Cookie"
                pure (some .clear)
              | _ => failure sourceName extensionPath "credential must be issue or clear"
          pure (required, credential)
    let schemaSource ←
      match Value.get? header "schema" with
      | some schema => pure schema
      | none => failure sourceName headerPath "is missing `schema`"
    let schema ← parseSchema sourceName
      (schemaPath headerPath "schema") doc schemaSource .responseHeader
    pure { name, schema, required, credential }

private def parseResponse
    (sourceName operationPath : String)
    (doc : OpenApiYaml)
    (entry : String × OpenApiYaml) :
    Except String Response := do
  let statusText := entry.fst
  let path := schemaPath operationPath ("responses." ++ statusText)
  unless statusText.length == 3 && stringAllDigits statusText do
    failure sourceName path
      "uses an unsupported response key; an explicit three-digit status is required"
  let statusCode ←
    match statusText.toNat? with
    | some statusCode => pure statusCode
    | none =>
        failure sourceName path
          "uses a response status that is not numeric"
  unless 100 ≤ statusCode && statusCode ≤ 599 do
    failure sourceName path
      s!"uses status {statusText}, which is outside the HTTP status range 100-599"
  let response := entry.snd
  let _ ← strictMapping sourceName path response
  let failureCondition ←
    match Value.getPath? response ["x-pdd", "failure"] with
    | none => pure none
    | some failureExtension =>
        let failurePath := schemaPath path "x-pdd.failure"
        let failureEntries ←
          strictMapping sourceName failurePath failureExtension
        ensureExactKeys sourceName failurePath failureEntries ["when"]
        some <$>
          requiredStringAt sourceName failurePath failureExtension "when"
  if 500 ≤ statusCode && failureCondition.isNone then
    failure sourceName path "must define x-pdd.failure.when"
  match Value.get? response "x-pdd" with
  | some extension =>
      let extensionPath := schemaPath path "x-pdd"
      let extensionEntries ← strictMapping sourceName extensionPath extension
      ensureExactKeys sourceName extensionPath extensionEntries
        ["properties", "failure"]
  | none => pure ()
  let content ← parseContentSchema? sourceName path doc response .response
  let schemaName := content.map fun entry => entry.snd
  let mediaType := content.map fun entry => entry.fst
  if statusCode == 204 && schemaName.isSome then
    failure sourceName path "declares a body for status 204"
  let headers ← parseResponseHeaders sourceName path doc response
  let properties ←
    match Value.get? response "x-pdd" with
    | none => pure []
    | some extension =>
        optionalSequenceAt sourceName (schemaPath path "x-pdd")
          extension "properties"
  let properties ←
    parseProperties sourceName (schemaPath path "x-pdd.properties")
      properties
  if schemaName.isNone &&
      properties.any fun property => property.statement.contains "responseBody" then
    failure sourceName (schemaPath path "x-pdd.properties")
      "uses responseBody although this response has no JSON schema"
  pure
    { statusCode := statusCode
      statusText := statusText
      schemaName := schemaName
      mediaType := mediaType
      headers := headers
      properties := properties
      failureCondition := failureCondition }

private def parseOperation
    (sourceName path methodName : String)
    (pathTemplate : PathTemplate)
    (method : Method)
    (globalSecurity : List SecurityRequirement)
    (doc operation : OpenApiYaml) :
    Except String Operation := do
  let operationPath := s!"paths.{path}.{methodName}"
  let _ ← strictMapping sourceName operationPath operation
  match Value.get? operation "x-pdd" with
  | some extension =>
      let extensionPath := schemaPath operationPath "x-pdd"
      let extensionEntries ← strictMapping sourceName extensionPath extension
      ensureExactKeys sourceName extensionPath extensionEntries
        ["leanStatement", "contextualBinders", "contextualAssumptions"]
      let _ ←
        parseContext sourceName extensionPath extension
          "contextualBinders" "contextualAssumptions"
      match Value.get? extension "leanStatement" with
      | some statement =>
          let statementPath := schemaPath extensionPath "leanStatement"
          let statementEntries ←
            strictMapping sourceName statementPath statement
          ensureExactKeys sourceName statementPath statementEntries
            ["name", "statement", "imports", "properties", "rejections", "contextualBinders",
              "contextualAssumptions"]
          let _ ←
            parseStringSequenceAt sourceName statementPath statement "imports"
          let _ ←
            parseContext sourceName statementPath statement
              "contextualBinders" "contextualAssumptions"
          pure ()
      | none => pure ()
  | none => pure ()
  let operationId ←
    requiredStringAt sourceName operationPath operation "operationId"
  let specName :=
    openApiYamlStringAt? operation ["x-pdd", "leanStatement", "name"]
  let specStatement :=
    openApiYamlStringAt? operation ["x-pdd", "leanStatement", "statement"]
  if specName.isSome != specStatement.isSome then
    failure sourceName
      (schemaPath operationPath "x-pdd.leanStatement")
      "must define `name` and `statement` together"
  let requestContent ←
    match Value.get? operation "requestBody" with
    | none => pure none
    | some requestBody =>
        let requestPath := schemaPath operationPath "requestBody"
        let _ ← strictMapping sourceName requestPath requestBody
        unless ← optionalBoolAt sourceName requestPath requestBody "required" do
          failure sourceName requestPath
            "must set `required: true`; optional request bodies are not generated"
        parseContentSchema? sourceName requestPath doc requestBody .request
  let requestSchemaName := requestContent.map fun entry => entry.snd
  let requestMediaType := requestContent.map fun entry => entry.fst
  let parameterNodes ←
    optionalSequenceAt sourceName operationPath operation "parameters"
  let parameters ← parameterNodes.mapM
    (parseParameter sourceName
      (schemaPath operationPath "parameters") doc)
  match PddCore.duplicateStrings
      (parameters.map fun parameter =>
        sanitizeLeanIdentifier "param" parameter.sourceName) with
  | duplicate :: _ =>
      failure sourceName (schemaPath operationPath "parameters")
        s!"contains names that collide as generated field `{duplicate}`"
  | [] => pure ()
  let templateParameters := pathTemplate.parameterNames
  match PddCore.duplicateStrings templateParameters with
  | duplicate :: _ =>
      failure sourceName operationPath
        s!"contains duplicate path parameter `{duplicate}`"
  | [] => pure ()
  let declaredPathParameters :=
    parameters.filterMap fun parameter =>
      if parameter.location == .path then some parameter.sourceName else none
  for name in templateParameters do
    unless declaredPathParameters.contains name do
      failure sourceName (schemaPath operationPath "parameters")
        s!"does not declare path parameter `{name}`"
  for name in declaredPathParameters do
    unless templateParameters.contains name do
      failure sourceName (schemaPath operationPath "parameters")
        s!"declares path parameter `{name}` that is absent from the path template"
  let responseEntries ←
    requiredMappingAt sourceName operationPath operation "responses"
  if responseEntries.isEmpty then
    failure sourceName (schemaPath operationPath "responses")
      "must not be empty"
  let responses ← responseEntries.mapM
    (parseResponse sourceName operationPath doc)
  let security :=
    (← securityRequirementsAt? sourceName operationPath
      operation "security").getD globalSecurity
  let operationProperties ←
    match Value.getPath? operation ["x-pdd", "leanStatement"] with
    | none => pure []
    | some statement =>
        optionalSequenceAt sourceName
          (schemaPath operationPath "x-pdd.leanStatement") statement "properties"
  let properties ←
    parseProperties sourceName
      (schemaPath operationPath "x-pdd.leanStatement.properties")
      operationProperties
  let rejections ←
    match Value.getPath? operation ["x-pdd", "leanStatement"] with
    | none => pure []
    | some statement => do
        let path := schemaPath operationPath "x-pdd.leanStatement"
        let entries ← optionalSequenceAt sourceName path statement "rejections"
        let path := schemaPath path "rejections"
        entries.mapM fun entry => do
          ensureExactKeys sourceName path (← strictMapping sourceName path entry) ["id", "when"]
          let id ← requiredStringAt sourceName path entry "id"
          let condition ← requiredStringAt sourceName path entry "when"
          pure (id, condition)
  if properties.any fun property => property.statement.contains "responseBody" then
    failure sourceName
      (schemaPath operationPath "x-pdd.leanStatement.properties")
      "uses responseBody at operation scope; put the property under a concrete response"
  let extensionContext ←
    match Value.get? operation "x-pdd" with
    | some extension =>
        parseContext sourceName (schemaPath operationPath "x-pdd")
          extension "contextualBinders" "contextualAssumptions"
    | none => pure emptyOpenApiContext
  let statementContext ←
    match Value.getPath? operation ["x-pdd", "leanStatement"] with
    | some statement =>
        parseContext sourceName
          (schemaPath operationPath "x-pdd.leanStatement")
          statement "contextualBinders" "contextualAssumptions"
    | none => pure emptyOpenApiContext
  let imports ←
    match Value.getPath? operation ["x-pdd", "leanStatement"] with
    | some statement =>
        parseStringSequenceAt sourceName
          (schemaPath operationPath "x-pdd.leanStatement")
          statement "imports"
    | none => pure []
  pure
    { path := path
      pathTemplate
      method := method
      operationId := operationId
      specName := specName
      specStatement := specStatement
      requestSchemaName := requestSchemaName
      requestMediaType := requestMediaType
      parameters := parameters
      responses := responses
      security := security
      imports := imports
      context := mergeOpenApiContext extensionContext statementContext
      rejections
      properties := properties }

private def parseOperations
    (sourceName : String)
    (globalSecurity : List SecurityRequirement)
    (doc : OpenApiYaml) :
    Except String (List Operation) := do
  let paths ← requiredMappingAt sourceName "document" doc "paths"
  let mut operations : List Operation := []
  for (path, pathItem) in paths do
    let pathTemplate ← (PathTemplate.parse path).mapError fun message =>
      s!"policy violation: {sourceName} `paths.{path}` {message}"
    let entries ← strictMapping sourceName ("paths." ++ path) pathItem
    let mut count := 0
    for (key, operation) in entries do
      match method? key with
      | some method =>
          operations := operations ++
            [← parseOperation sourceName path key pathTemplate method
              globalSecurity doc operation]
          count := count + 1
      | none =>
          if ["summary", "description", "servers"].contains key ||
              "x-".isPrefixOf key then
            pure ()
          else
            failure sourceName ("paths." ++ path)
              s!"uses unsupported path-item key `{key}`"
    if count == 0 then
      failure sourceName ("paths." ++ path)
        "contains no supported HTTP operation"
  match PddCore.duplicateStrings (operations.map Operation.operationId) with
  | duplicate :: _ =>
      failure sourceName "paths"
        s!"contains duplicate operationId `{duplicate}`"
  | [] => pure operations

private def parseComponentSchemas
    (sourceName : String)
    (doc : OpenApiYaml) :
    Except String (List (String × Schema)) := do
  let schemasNode :=
    Value.getPath? doc ["components", "schemas"]
  let entries ←
    match schemasNode with
    | none => pure []
    | some schemas =>
        strictMapping sourceName "components.schemas" schemas
  entries.mapM fun (name, schema) => do
    unless sanitizeLeanIdentifier "schema" name == name do
      failure sourceName ("components.schemas." ++ name)
        "does not have a directly usable Lean identifier"
    let parsed ← parseSchema sourceName
      ("components.schemas." ++ name) doc schema .component
    pure (name, parsed)

private def componentSchema?
    (schemas : List (String × Schema))
    (name : String) : Option Schema :=
  (schemas.find? fun entry => entry.fst == name).map Prod.snd

private def resolveSchema
    (schemas : List (String × Schema)) :
    Nat -> Schema -> Option Schema
  | 0, _ => none
  | fuel + 1, .reference component _ _ =>
      match componentSchema? schemas component with
      | some referenced => resolveSchema schemas fuel referenced
      | none => none
  | _, schema => some schema

private def formScalarKind?
    (schemas : List (String × Schema))
    (schema : Schema) : Option PddHttpProfile.Form.ScalarKind := do
  match ← resolveSchema schemas (schemas.length + 1) schema with
  | .string .. => some .string
  | .integer .. => some .integer
  | .number .. => some .number
  | .boolean .. => some .boolean
  | _ => none

private def validateOperationMediaTypes
    (sourceName : String)
    (schemas : List (String × Schema))
    (operation : Operation) : Except String Unit := do
  match operation.requestMediaType, operation.requestSchemaName with
  | some .formUrlEncoded, some schemaName =>
      let schema ←
        match componentSchema? schemas schemaName with
        | some schema => pure schema
        | none => failure sourceName schemaName "references a missing form schema"
      match resolveSchema schemas (schemas.length + 1) schema with
      | some (.object fields _ checks _ _) =>
          unless checks.additionalProperties && checks.minProperties == 0 do
            throw "object property restrictions are unsupported in form data"
          for (fieldName, fieldSchema) in fields do
            if (formScalarKind? schemas fieldSchema).isNone then
              failure sourceName
                s!"paths.{operation.path}.{operation.operationId}.requestBody"
                s!"uses form field `{fieldName}` with a non-scalar schema"
      | _ =>
          failure sourceName
            s!"paths.{operation.path}.{operation.operationId}.requestBody"
            "uses application/x-www-form-urlencoded with a non-object schema"
  | _, _ => pure ()
  for response in operation.responses do
    match response.mediaType, response.schemaName with
    | some (.utf8 _), some schemaName =>
        let schema ←
          match componentSchema? schemas schemaName with
          | some schema => pure schema
          | none => failure sourceName schemaName "references a missing response schema"
        match resolveSchema schemas (schemas.length + 1) schema with
        | some (.string ..) => pure ()
        | _ =>
            failure sourceName
              s!"paths.{operation.path}.{operation.operationId}.responses.{response.statusText}"
              "uses a textual media type with a non-string schema"
    | _, _ => pure ()

def parse
    (sourceName : String)
    (doc : OpenApiYaml) :
    Except String Document := do
  let _ ← strictMapping sourceName "document" doc
  let version ← requiredStringAt sourceName "document" doc "openapi"
  unless "3.0.".isPrefixOf version || "3.1.".isPrefixOf version do
    failure sourceName "openapi"
      s!"uses unsupported OpenAPI version `{version}`"
  match Value.get? doc "x-pdd" with
  | some extension =>
      let extensionEntries ← strictMapping sourceName "x-pdd" extension
      ensureExactKeys sourceName "x-pdd" extensionEntries
        ["theoremGeneration", "defaultLeanImports"]
      let _ ←
        parseStringSequenceAt sourceName "x-pdd" extension
          "defaultLeanImports"
      match Value.get? extension "theoremGeneration" with
      | some theoremGeneration =>
          let entries ←
            strictMapping sourceName "x-pdd.theoremGeneration"
              theoremGeneration
          ensureExactKeys sourceName "x-pdd.theoremGeneration" entries
            ["contextualBinders", "contextualAssumptions"]
          let _ ←
            parseContext sourceName "x-pdd.theoremGeneration"
              theoremGeneration
              "contextualBinders" "contextualAssumptions"
          pure ()
      | none => pure ()
  | none => pure ()
  let defaultImports ←
    match Value.get? doc "x-pdd" with
    | some extension =>
        parseStringSequenceAt sourceName "x-pdd" extension
          "defaultLeanImports"
    | none => pure []
  let globalContext ←
    match Value.getPath? doc ["x-pdd", "theoremGeneration"] with
    | some theoremGeneration =>
        parseContext sourceName "x-pdd.theoremGeneration"
          theoremGeneration "contextualBinders" "contextualAssumptions"
    | none => pure emptyOpenApiContext
  let securitySchemes ← parseSecuritySchemes sourceName doc
  let cookieNames :=
    List.eraseDups <| securitySchemes.filterMap fun entry =>
      match entry.snd with
      | .apiKeyCookie cookieName => some cookieName
      | .httpBearer _ | .httpBasic => none
  if cookieNames.length > 1 then
    failure sourceName "components.securitySchemes"
      "declares more than one credential cookie name; the generated adapter exposes one reviewed credential cookie"
  let globalSecurity :=
    (← securityRequirementsAt? sourceName "document" doc "security").getD []
  let schemas ← parseComponentSchemas sourceName doc
  let operations ← parseOperations sourceName globalSecurity doc
  for operation in operations do
    validateOperationMediaTypes sourceName schemas operation
  let knownSecuritySchemes := securitySchemes.map Prod.fst
  for operation in operations do
    for requirement in operation.security do
      for scheme in requirement.schemes do
        unless knownSecuritySchemes.contains scheme do
          failure sourceName
            s!"paths.{operation.path}.{operation.operationId}.security"
            s!"references unknown security scheme `{scheme}`"
  match PddCore.duplicateStrings
      (operations.map fun operation =>
        leanEndpointConstructorName operation.operationId) with
  | duplicate :: _ =>
      failure sourceName "paths"
        s!"generates duplicate EndpointId constructor `{duplicate}`"
  | [] => pure ()
  let uniquePaths :=
    operations.foldl
      (fun paths operation =>
        if paths.any (fun path => path.source == operation.path) then paths
        else paths ++ [operation.pathTemplate])
      []
  match PddCore.duplicateStrings
      (uniquePaths.map leanHttpPathConstructorName) with
  | duplicate :: _ =>
      failure sourceName "paths"
        s!"generates duplicate HttpPath constructor `{duplicate}`"
  | [] => pure ()
  pure
    ⟨schemas, operations, securitySchemes, globalSecurity,
      defaultImports, globalContext⟩

def read (sourceName yaml : String) : IO Document := do
  let raw ← readOpenApiYamlDocument yaml
  match parse sourceName raw with
  | .ok document => pure document
  | .error message => throw <| IO.userError message

structure OperationContractRenderConfig where
  imports : List String
  openNamespaces : List String := []
  /-- State and output binders following the operation's typed request payload. -/
  binders : List OpenApiBinder
  /-- Bind the selected presentation in operations that accept credentials. -/
  credentialLocals : Operation → String → String := fun _ _ => ""
  /-- The namespace providing the wire body types for typed HTTP requests. -/
  httpBodyNamespace : Option String := none
  /-- In an included application, check properties inside the certified
      transition, with the actual operation/status payload in scope. -/
  replyConstructor? : Option (String → Nat → String) := none

private def indentLeanText (indent text : String) : String :=
  String.intercalate "\n" <|
    text.splitOn "\n" |>.map fun line => indent ++ line

private def Schema.defaults : Schema -> SchemaDefaults
  | .reference _ _ value
  | .string _ _ _ _ value
  | .integer _ _ _ value
  | .number _ value
  | .boolean _ value
  | .array _ _ _ _ value
  | .object _ _ _ _ value => value

private def Document.componentSchema?
    (document : Document)
    (name : String) :
    Option Schema :=
  (document.schemas.find? fun entry => entry.fst == name).map Prod.snd

private partial def Document.schemaLeanType
    (document : Document) :
    Schema -> String
  | .reference _ (some leanType) _ => leanType
  | .reference component none _ =>
      match document.componentSchema? component with
      | some schema =>
          match schema with
          | .reference _ (some leanType) _
          | .string _ (some leanType) _ _ _
          | .number (some leanType) _
          | .boolean (some leanType) _
          | .array _ (some leanType) _ _ _
          | .object _ _ _ (some leanType) _ => leanType
          | .integer leanType _ _ _ => leanType
          | _ => schemaBodyTypeName component
      | none => schemaBodyTypeName component
  | .string _ (some leanType) _ _ _ => leanType
  | .string _ none _ _ _ => "String"
  | .integer leanType _ _ _ => leanType
  | .number (some leanType) _ => leanType
  | .number none _ => "Float"
  | .boolean (some leanType) _ => leanType
  | .boolean none _ => "Bool"
  | .array _ (some leanType) _ _ _ => leanType
  | .array items none _ _ _ =>
      "List (" ++ document.schemaLeanType items ++ ")"
  | .object _ _ _ (some leanType) _ => leanType
  | .object _ _ _ none _ => "Lean.Json"

private def Method.httpName : Method -> String
  | .get => "get"
  | .post => "post"
  | .put => "put"
  | .patch => "patch"
  | .delete => "delete"
  | .options => "options"
  | .head => "head"

private def Document.endpointOperations
    (document : Document) :
    List OpenApiEndpointOperation :=
  document.operations.map fun operation =>
    { path := operation.pathTemplate
      methodName := operation.method.httpName
      operationId := operation.operationId }

private def Schema.leanTypeOverride? : Schema -> Option String
  | .reference _ value _
  | .string _ value _ _ _
  | .number value _
  | .boolean value _
  | .array _ value _ _ _
  | .object _ _ _ value _ => value
  | .integer _ _ _ _ => none

private partial def Schema.references : Schema -> List String
  | .reference component _ _ => [component]
  | .array items _ _ _ _ => items.references
  | .object fields _ _ _ _ =>
      List.eraseDups <| fields.flatMap fun field => field.snd.references
  | _ => []

private def Schema.constraints : Schema -> OpenApiFieldConstraints
  | .string values leanType minLength maxLength _ =>
      { kind := .string
        enumValues := values
        leanTypeOverridden := leanType.isSome
        minLength := minLength
        maxLength := maxLength }
  | .integer _ minimum maximum _ =>
      { kind := .integer
        minimum := minimum
        maximum := maximum }
  | .array _ leanType minItems maxItems _ =>
      { kind := .array
        leanTypeOverridden := leanType.isSome
        minItems := minItems
        maxItems := maxItems }
  | schema =>
      { leanTypeOverridden := schema.leanTypeOverride?.isSome }

private def Document.generatedField
    (document : Document)
    (fallback sourceName : String)
    (schema : Schema)
    (required : Bool) :
    OpenApiGeneratedField :=
  let defaultExpr := schema.defaults.wireExpr
  let baseType := document.schemaLeanType schema
  let typeExpr :=
    if required || defaultExpr.isSome then
      baseType
    else
      "Option (" ++ baseType ++ ")"
  { sourceName := sourceName
    leanName := sanitizeLeanIdentifier fallback sourceName
    baseType := baseType
    typeExpr := typeExpr
    defaultExpr :=
      match defaultExpr with
      | some expr => some expr
      | none => if required then none else some "none"
    presence :=
      if required then .required
      else match defaultExpr with
        | some expression => .defaulted expression
        | none => .optional
    constraints := schema.constraints }

private def Document.objectFields
    (document : Document) :
    Schema -> List OpenApiGeneratedField
  | .object fields required _ _ _ =>
      fields.map fun field =>
        document.generatedField "field" field.fst field.snd
          (required.contains field.fst)
  | _ => []

private partial def orderSchemas
    (allNames : List String)
    (remaining emitted : List (String × Schema)) :
    List (String × Schema) :=
  match remaining with
  | [] => emitted
  | _ =>
      let emittedNames := emitted.map Prod.fst
      let ready := remaining.filter fun entry =>
        entry.snd.references.all fun dependency =>
          !allNames.contains dependency || emittedNames.contains dependency
      if ready.isEmpty then
        emitted ++ remaining
      else
        let readyNames := ready.map Prod.fst
        orderSchemas allNames
          (remaining.filter fun entry =>
            !readyNames.contains entry.fst)
          (emitted ++ ready)

private def Document.schemasInDependencyOrder
    (document : Document) :
    List (String × Schema) :=
  orderSchemas (document.schemas.map Prod.fst) document.schemas []

private def Schema.needsSchemaLocalCodec : Schema -> Bool
  | .object _ _ _ (some _) _ => true
  | .string values (some _) _ _ _ => !values.isEmpty
  | _ => false

private def Document.schemaNeedsSchemaLocalCodec
    (document : Document)
    (schemaName : String) : Bool :=
  match document.componentSchema? schemaName with
  | some schema => schema.needsSchemaLocalCodec
  | none => false

private def Document.localCodecSchemas
    (document : Document)
    (schema : Schema) : List String :=
  List.eraseDups <| schema.references.filter fun schemaName =>
    document.schemaNeedsSchemaLocalCodec schemaName

private def Document.componentSchemaLean
    (document : Document)
    (entry : String × Schema) :
    String :=
  let schemaName := entry.fst
  let schema := entry.snd
  let typeName := schemaBodyTypeName schemaName
  let toJsonName := schemaBodyToJsonName schemaName
  let fromJsonName := schemaBodyFromJsonName schemaName
  match schema with
  | .object _ _ checks leanType _ =>
      let fields := document.objectFields schema
      let codecs :=
        openApiObjectNamedJsonCodecsLean typeName toJsonName fromJsonName
          fields (document.localCodecSchemas schema) checks
      match leanType with
      | some override =>
          "abbrev " ++ typeName ++ " := " ++ override ++ "\n\n" ++
            codecs
      | none =>
          "structure " ++ typeName ++ " where\n" ++
            String.join (fields.map openApiFieldDefinition) ++
            openApiObjectDerivingClause ++
            codecs ++
            openApiJsonInstancesFromNamedCodecsLean
              typeName toJsonName fromJsonName
  | .string values leanType _ _ _ =>
      let entries :=
        values.map fun value =>
          (value, sanitizeLeanIdentifier "case" value)
      match leanType with
      | some override =>
          let alias :=
            "abbrev " ++ typeName ++ " := " ++ override ++ "\n\n"
          if entries.isEmpty then alias
          else
            alias ++ openApiEnumNamedJsonCodecsLean
              typeName toJsonName fromJsonName entries
      | none =>
          if entries.isEmpty then
            "abbrev " ++ typeName ++ " := String\n\n"
          else
            "inductive " ++ typeName ++ " where\n" ++
              String.join (entries.map fun enumEntry =>
                "  | " ++ enumEntry.snd ++ "\n") ++
              openApiEnumDerivingClause ++
              openApiEnumNamedJsonCodecsLean
                typeName toJsonName fromJsonName entries ++
              openApiJsonInstancesFromNamedCodecsLean
                typeName toJsonName fromJsonName
  | _ =>
      "abbrev " ++ typeName ++ " := " ++
        document.schemaLeanType schema ++ "\n\n"

private def Document.schemaTypeDefinitionsLean
    (document : Document) :
    String :=
  String.join <|
    document.schemasInDependencyOrder.map
      document.componentSchemaLean

private def Document.schemaBindingLean
    (document : Document)
    (schemaName bindingName sourceArg sourceType sourceExpr bodyArg :
      String) :
    String :=
  match document.componentSchema? schemaName with
  | none => ""
  | some schema =>
      let bodyType := schemaBodyTypeName schemaName
      let bodyExpr :=
        match schema with
        | .object _ _ _ none _ =>
            openApiBindingLiteral sourceExpr
              (document.objectFields schema)
        | _ => sourceExpr
      "def " ++ bindingName ++ " (" ++ sourceArg ++ " : " ++
        sourceType ++ ") (" ++ bodyArg ++ " : " ++ bodyType ++
        ") : Prop :=\n  " ++ bodyArg ++ " = " ++ bodyExpr ++ "\n\n"

private def Document.operationSchemas
    (document : Document) :
    List OpenApiOperationSchemas :=
  document.operations.map fun operation =>
    { operationId := operation.operationId
      requestSchema := operation.requestSchemaName
      responseSchemas :=
        operation.responses.filterMap fun response =>
          response.schemaName.map fun schemaName =>
            { statusCode := response.statusText
              schemaName := schemaName }
      parameterRefs :=
        operation.parameters.map Parameter.componentName }

private def Document.parameterFields
    (document : Document)
    (operation : Operation) :
    List OpenApiGeneratedField :=
  operation.parameters.map fun parameter =>
    document.generatedField "param" parameter.sourceName
      parameter.schema parameter.required

private def Document.schemaBindingsLean
    (document : Document)
    (config : OperationBodyRenderConfig)
    (schemas : List OpenApiOperationSchemas) :
    String :=
  let requestBindings :=
    match config.requestPayloadExpr? with
    | some _ => []
    | none =>
        collectRequestSchemaNames schemas |>.map fun schemaName =>
          document.schemaBindingLean schemaName
            (bindSchemaRequestBodyName schemaName)
            "httpReq" config.httpRequestType config.requestSourceExpr
            "requestBody"
  let responseBindings :=
    match config.responsePayloadExpr? with
    | some _ => []
    | none =>
        collectResponseSchemaNames schemas |>.map fun schemaName =>
          document.schemaBindingLean schemaName
            (bindSchemaResponseBodyName schemaName)
            "response" config.responseType config.responseSourceExpr
            "responseBody"
  String.join (requestBindings ++ responseBindings)

/-- Reconstruct exactly the fields declared for the HTTP object. This also
works for schema-local Lean type overrides with additional defaulted fields. -/
def Document.wireRequestBodyLiteral (document : Document) (schemaName source : String) : String :=
  match document.componentSchema? schemaName with
  | some schema@(.object ..) => openApiBindingLiteral source (document.objectFields schema)
  | _ => source

private def Document.requestUsesRecordOverride (document : Document) (schemaName : String) : Bool :=
  match document.componentSchema? schemaName with
  | some (.object _ _ _ (some _) _) => true
  | _ => false

private def Document.schemaBindingPredicate
    (document : Document)
    (schemaName payloadExpr bodyArg : String) (wireRequest : Bool := false) : String :=
  match document.componentSchema? schemaName with
  | none => "False"
  | some schema =>
      let bodyExpr :=
        if wireRequest then document.wireRequestBodyLiteral schemaName "payload" else match schema with
        | .object _ _ _ none _ =>
            openApiBindingLiteral "payload" (document.objectFields schema)
        | _ => "payload"
      "match (" ++ payloadExpr ++ ") with\n" ++
        "  | some payload => " ++ bodyArg ++ " = " ++ bodyExpr ++ "\n" ++
        "  | none => False"

private def Document.operationParametersLean
    (document : Document)
    (config : OperationBodyRenderConfig)
    (operation : Operation) :
    String :=
  let fields := document.parameterFields operation
  if fields.isEmpty then
    ""
  else
    let typeName :=
      operationRequestParamsTypeName operation.operationId
    let binding :=
      match config.requestPayloadExpr? with
      | none =>
          "requestParams = " ++
            openApiBindingLiteral config.parameterSourceExpr fields
      | some payloadExpr =>
          "match (" ++ payloadExpr operation.operationId
              config.parameterSourceExpr ++ ") with\n" ++
            "  | some payload => requestParams = " ++
              openApiBindingLiteral "payload" fields ++ "\n" ++
            "  | none => False"
    "def " ++
        operationRequestParamsBindingName operation.operationId ++
        " (httpReq : " ++ config.httpRequestType ++
        ") (requestParams : " ++ typeName ++ ") : Prop :=\n  " ++
      binding ++ "\n\n"

private def Document.operationBodyLean
    (document : Document)
    (config : OperationBodyRenderConfig)
    (operation : Operation)
    (wire? : Option WirePropertyConfig) :
    String :=
  let request :=
    match operation.requestSchemaName with
    | none => ""
    | some schema =>
        let binding :=
          match config.requestPayloadExpr? with
          | none => bindSchemaRequestBodyName schema ++ " httpReq requestBody"
          | some payloadExpr =>
              if wire?.any (fun w => w.nullaryOperations.contains operation.operationId) then
                "match " ++ config.requestSourceExpr ++ " with\n  | ." ++
                  leanEndpointConstructorName operation.operationId ++ " => requestBody = " ++
                  document.wireRequestBodyLiteral schema "payload" ++
                  (if document.operations.length > 1 then "\n  | _ => False" else "")
              else
                document.schemaBindingPredicate schema
                  (payloadExpr operation.operationId config.requestSourceExpr)
                  "requestBody" wire?.isSome
        "def " ++
          operationRequestBodyBindingName operation.operationId ++
          " (httpReq : " ++ config.httpRequestType ++
          ") (requestBody : " ++
          operationRequestBodyTypeName operation.operationId ++
          ") : Prop :=\n  " ++ binding ++ "\n\n"
  let responses :=
    String.join <| operation.responses.filterMap fun response =>
      response.schemaName.map fun schema =>
        let binding :=
          match config.responsePayloadExpr? with
          | none => bindSchemaResponseBodyName schema ++ " response responseBody"
          | some payloadExpr =>
              document.schemaBindingPredicate schema
                (payloadExpr operation.operationId response.statusCode
                  config.responseSourceExpr)
                "responseBody"
        "def " ++
          operationResponseStatusBodyBindingName operation.operationId
            response.statusText ++
          " (response : " ++ config.responseType ++
          ") (responseBody : " ++
          operationResponseStatusBodyTypeName operation.operationId
            response.statusText ++
          ") : Prop :=\n  " ++ binding ++ "\n\n"
  request ++ responses ++
    document.operationParametersLean config operation

private def Document.wireTypesLean (document : Document) : String :=
  document.schemaTypeDefinitionsLean ++ String.join (document.operations.map fun operation =>
    let alias := fun name schema => "abbrev " ++ name ++ " := " ++ schemaBodyTypeName schema ++ "\n\n"
    let request := operation.requestSchemaName.map
      (alias (operationRequestBodyTypeName operation.operationId))
    let responses := operation.responses.filterMap fun response =>
      response.schemaName.map (alias (operationResponseStatusBodyTypeName operation.operationId response.statusText))
    let fields := document.parameterFields operation
    let parameters := if fields.isEmpty then "" else
      let typeName := operationRequestParamsTypeName operation.operationId
      "structure " ++ typeName ++ " where\n" ++ String.join (fields.map openApiFieldDefinition) ++
        openApiObjectDerivingClause ++ openApiObjectJsonInstancesLean typeName fields
    request.getD "" ++ String.join responses ++ parameters)

private def Document.generatedBodySupportLean
    (document : Document)
    (config : OperationBodyRenderConfig)
    (wire? : Option WirePropertyConfig := none) :
    String :=
  let schemas := document.operationSchemas
  document.schemaBindingsLean config schemas ++
    String.join
      (document.operations.map
        (fun operation => document.operationBodyLean config operation wire?))

/-- Scope author-written formulas over standard HTTP values carrying the schema
selected by this operation and, for a response property, by its status. Keeping
the original request/response records preserves their heads and extensions. -/
private def withHttpBodies (wire : WirePropertyConfig) (operation : Operation)
    (response? : Option Response) (rawReq rawResp domainResponse formula : String) : String :=
  let op := operation.operationId
  let (requestType, requestValue) := if operation.requestSchemaName.isSome then
    (operationRequestBodyTypeName op, "requestBody") else ("Unit", "()")
  let prefixName := wire.codecNamespace ++ "." ++ sanitizeOpenApiName op
  let (responseType, responseValue) := match response? with
    | some response => if response.schemaName.isSome then
        (operationResponseStatusBodyTypeName op response.statusText, "responseBody") else ("Unit", "()")
    | none => (prefixName ++ "ResponseBody", prefixName ++ "ResponseBodyOf (" ++ domainResponse ++ ") " ++ rawResp)
  "(let httpReq : Std.Http.Request " ++ requestType ++ " := { " ++ rawReq ++ " with body := " ++ requestValue ++ " }\n" ++
    "  let httpResp : Std.Http.Response " ++ responseType ++ " := { " ++ rawResp ++ " with body := " ++ responseValue ++ " }\n" ++
    "  " ++ formula ++ ")"

private def Document.openApiProperties
    (document : Document)
    (config : OpenApiPropertyObligationsRenderConfig) :
    List OpenApiProperty :=
  let schemas := document.operationSchemas
  document.operations.flatMap fun operation =>
    let specName := operation.specName.getD ""
    let inHttpContext (response? : Option Response) (statement : String) :=
      match config.wire? with
      | none => statement
      | some wire =>
        let formula := String.join ((document.parameterFields operation).map fun field =>
          "let " ++ field.leanName ++ " := requestParams." ++ field.leanName ++ "\n  ") ++ statement
        withHttpBodies wire operation response? "httpReq" "httpResp" config.operationBindingConfig.responseExpr formula
    let customContext (response? : Option Response) (ctx : OpenApiContext) : OpenApiContext :=
      { ctx with assumptions := ctx.assumptions.map (inHttpContext response?) }
    let propertyContext (response? : Option Response) (ctx : OpenApiContext) : OpenApiContext :=
      { customContext response? ctx with
        binders := ctx.binders.map fun b => { b with typeExpr := inHttpContext response? b.typeExpr } }
    let operationContext :=
      openApiOperationContext config.operationBindingConfig schemas
        operation.operationId
    let requestEndpointContext : OpenApiContext :=
      match config.requestEndpointProjectionExpr with
      | none => emptyOpenApiContext
      | some projection =>
          { binders := []
            assumptions := [
              "(" ++ projection ++ ") (" ++
                (if config.wire?.isSome then config.operationBindingConfig.httpRequestExpr
                 else config.bodyRenderConfig.requestSourceExpr) ++ ") = ." ++
                leanEndpointConstructorName operation.operationId
            ] }
    let buildContext (response? : Option Response) (propertyContext : OpenApiContext) :=
      mergeOpenApiContext
        (mergeOpenApiContext requestEndpointContext
          (mergeOpenApiContext
          (mergeOpenApiContext
            (mergeOpenApiContext (customContext response? document.globalContext)
              config.domainContext)
            (customContext response? operation.context))
          operationContext))
        propertyContext
    let operationProperties :=
      operation.properties.map fun property =>
        { operationId := operation.operationId
          specName := specName
          propertyId := property.id
          statement := inHttpContext none property.statement
          context := buildContext none (propertyContext none property.context) }
    let responseProperties :=
      operation.responses.flatMap fun response =>
        let responseContext :=
          mergeOpenApiContext
            { binders := []
              assumptions :=
                [openApiResponseStatusAssumption
                  config.responseStatusToNatExpr response.statusText] }
            (openApiResponseBodyContext config.operationBindingConfig
              operation.operationId response.statusText
              response.schemaName)
        response.properties.map fun property =>
          { operationId := operation.operationId
            specName := specName
            propertyId :=
              openApiResponseNestedPropertyId response.statusText
                property.id
            statement := inHttpContext (some response) property.statement
            context :=
              buildContext (some response)
                (mergeOpenApiContext responseContext (propertyContext (some response) property.context)) }
    operationProperties ++ responseProperties

private def indentFailureText (text : String) : String :=
  String.intercalate "\n" <|
    text.splitOn "\n" |>.map fun line => "          " ++ line

private def failureClause
    (statusCode condition : String) :
    String :=
  "(status.toCode.toNat = " ++ statusCode ++ " ∧\n" ++
    "        (\n" ++ indentFailureText condition ++ "\n" ++
    "        ))"

private def Document.failureResponsePolicyLean
    (document : Document)
    (config : OpenApiPropertyObligationsRenderConfig) :
    String :=
  match config.runtimeFailureType with
  | none => ""
  | some failureType =>
      let endpointCases :=
        document.operations.map fun operation =>
          let clauses :=
            operation.responses.filterMap fun response =>
              response.failureCondition.map fun condition =>
                failureClause response.statusText condition
          let body :=
            match clauses with
            | [] => "False"
            | first :: rest =>
                first ++ String.join (rest.map fun clause =>
                  " ∨\n      " ++ clause)
          "  | ." ++
            leanEndpointConstructorName operation.operationId ++
            " =>\n      " ++ body ++ "\n"
      "def " ++ config.failureAllowedDefinitionName ++ "\n" ++
        "    (endpoint : " ++ config.endpointIdType ++ ")\n" ++
        "    (failure : " ++ failureType ++ ")\n" ++
        "    (status : Std.Http.Status)\n" ++
        "    : Prop :=\n" ++
        "  match endpoint with\n" ++ String.join endpointCases ++
        "\n" ++
        "def " ++ config.failurePolicyDefinitionName ++ "\n" ++
        "    (selectStatus : " ++ config.endpointIdType ++ " -> " ++
          failureType ++ " -> Std.Http.Status)\n" ++
        "    : Prop :=\n" ++
        "  ∀ endpoint failure,\n" ++
        "    " ++ config.failureAllowedDefinitionName ++
          " endpoint failure (selectStatus endpoint failure)\n\n"

private def Document.requestBodyApplyLean
    (document : Document)
    (config : OpenApiHttpServerRenderConfig)
    (operation : Operation)
    (schemaName : String) :
    String :=
  let bodyType :=
    openApiServerBodyType config
      (operationRequestBodyTypeName operation.operationId)
  let fromJsonExpr :=
    if document.schemaNeedsSchemaLocalCodec schemaName then
      qualifyOpenApiName config.openApiPropertiesNamespace
        (schemaBodyFromJsonName schemaName)
    else
      "Lean.fromJson?"
  let decodeExpr :=
    match operation.requestMediaType with
    | some .formUrlEncoded =>
        let fields :=
          match document.componentSchema? schemaName >>= fun schema =>
              resolveSchema document.schemas (document.schemas.length + 1) schema with
          | some (.object fields _ _ _ _) =>
              fields.filterMap fun (name, schema) =>
                (formScalarKind? document.schemas schema).map fun kind =>
                  let kindName :=
                    match kind with
                    | .string => "string"
                    | .integer => "integer"
                    | .number => "number"
                    | .boolean => "boolean"
                  "{ name := " ++ leanStringLiteral name ++
                    ", kind := PddHttpProfile.Form.ScalarKind." ++ kindName ++ " }"
          | _ => []
        "do\n  let json ← PddHttpProfile.Form.objectJson source [" ++
          String.intercalate ", " fields ++ "]\n  " ++ fromJsonExpr ++ " json"
    | _ =>
        if document.schemaNeedsSchemaLocalCodec schemaName then
          "do\n  let json ← PddHttpProfile.Json.objectOrEmpty source\n  " ++
            fromJsonExpr ++ " json"
        else
          "PddHttpProfile.Json.objectAs source"
  let decoder := openApiHttpServerRequestBodyDecodeName operation.operationId
  let signature := " (source : String) : Except String " ++ bodyType ++ " :=\n  "
  if document.requestUsesRecordOverride schemaName then
    -- Only fields in the schema can come from the request. Give extra fields
    -- of an application-supplied record their defaults at the decoding boundary.
    let fields := document.wireRequestBodyLiteral schemaName
    "private def " ++ decoder ++ "Fields" ++ signature ++ decodeExpr ++ "\n\n" ++
      "def " ++ decoder ++ signature ++ "(" ++ decoder ++ "Fields source).map (fun value => " ++
      fields "value" ++ ")\n\n" ++
      "private theorem " ++ decoder ++ "_fields {source : String} {body : " ++ bodyType ++ "}\n" ++
      "    (h : " ++ decoder ++ " source = .ok body) : body = " ++ fields "body" ++ " := by\n" ++
      "  cases fields : " ++ decoder ++ "Fields source with\n" ++
      "  | error msg => simp [" ++ decoder ++ ", fields, Except.map] at h\n" ++
      "  | ok value =>\n    simp [" ++ decoder ++ ", fields, Except.map] at h\n    cases h\n    rfl\n\n"
  else
    "def " ++ decoder ++ signature ++ decodeExpr ++ "\n\n"

private def Document.requestParamsLean
    (document : Document)
    (config : OpenApiHttpServerRenderConfig)
    (operation : Operation) :
    String :=
  let fields := document.parameterFields operation
  if fields.isEmpty then
    ""
  else
    let paramsType :=
      openApiServerBodyType config
        (operationRequestParamsTypeName operation.operationId)
    let parserLines :=
      (operation.parameters.zip fields).map fun entry =>
        match entry.fst.location with
        | .query => openApiQueryParserLine entry.snd
        | .path =>
            match operation.pathTemplate.parameterIndex? entry.fst.sourceName with
            | some index => openApiPathParserLine entry.snd index
            | none => ""
    let queryBinding :=
      if operation.parameters.any fun parameter => parameter.location == .query then
        "  let query := target.query\n"
      else
        ""
    "def " ++
      openApiHttpServerRequestParamsParseName operation.operationId ++
      " (target : Std.Http.RequestTarget) : Except String " ++
      paramsType ++ " := do\n" ++
      queryBinding ++
      String.join parserLines ++
      String.join (fields.map openApiQueryValidateFieldLean) ++
      "  pure { " ++
        String.intercalate ", " (fields.map fun field =>
          field.leanName ++ " := " ++ field.leanName) ++ " }\n\n"

private def Document.operationRequestHelpersLean
    (document : Document)
    (config : OpenApiHttpServerRenderConfig)
    (operation : Operation) :
    String :=
  let bodyHelper :=
    match operation.requestSchemaName with
    | none => ""
    | some schemaName =>
        document.requestBodyApplyLean config operation schemaName
  bodyHelper ++ document.requestParamsLean config operation

private def Document.operationApplicationRequestArguments
    (document : Document)
    (config : OpenApiHttpServerRenderConfig)
    (operation : Operation) : List String :=
  let bodyArguments :=
    match operation.requestSchemaName with
    | none => []
    | some schemaName =>
        match document.componentSchema? schemaName with
        | some schema =>
            document.objectFields schema |>.map fun field =>
              "requestBody." ++ field.leanName
        | none => []
  let parameterArguments :=
    document.parameterFields operation |>.map fun field =>
      "requestParams." ++ field.leanName
  let derivedArguments :=
    config.requestBodyDerivedAssignments.filterMap fun assignment =>
      if assignment.operationId == operation.operationId then
        some ("(" ++ assignment.targetFieldName ++ " := " ++
          assignment.valueExpr ++ ")")
      else
        none
  bodyArguments ++ parameterArguments ++ derivedArguments

private def Document.operationRequestCaseLean
    (document : Document)
    (config : OpenApiHttpServerRenderConfig)
    (operation : Operation) (wire : Bool) : String :=
  let bodyStep :=
    match operation.requestSchemaName with
    | none => ""
    | some _ =>
        let requireBody :=
          match operation.requestMediaType with
          | some .formUrlEncoded =>
              "PddHttpProfile.Form.requireRequestBody"
          | _ => "PddHttpProfile.Json.requireJsonRequestBody"
        "      " ++ requireBody ++ " request.line.headers bodyText\n" ++
        "      let requestBody ← " ++
          openApiHttpServerRequestBodyDecodeName operation.operationId ++
          " bodyText\n"
  let paramsStep :=
    if operation.parameters.isEmpty then
      ""
    else
      "      let requestParams ← " ++
        openApiHttpServerRequestParamsParseName operation.operationId ++
        " request.line.uri\n"
  let arguments := document.operationApplicationRequestArguments config operation
  let applicationRequest :=
    config.applicationRequestType ++ "." ++
      applicationRequestBuilderName operation.operationId ++
      (if arguments.isEmpty then "" else
        "\n" ++ String.join (arguments.map fun argument =>
          "        " ++ argument ++ "\n"))
  "  | " ++ openApiServerOperationPattern operation.operationId ++ " =>\n" ++
    bodyStep ++ paramsStep ++
    "      let applicationRequest : " ++ config.applicationRequestType ++ " :=\n" ++
    "        " ++ applicationRequest ++ "\n" ++
    (if wire then "      pure { line := request.line, body := some applicationRequest }\n"
     else "      let applicationRequest :=\n" ++
       "        enrichApplicationRequest operation request applicationRequest\n" ++
       "      pure (operation, { line := request.line, body := (" ++
         config.applicationRequestToHttpRequestBodyExpr ++ ") applicationRequest })\n")

private def Document.responseBodyJsonExpr
    (document : Document)
    (schemaName responseExpr : String) :
    String :=
  match document.componentSchema? schemaName with
  | some schema@(.object _ _ _ none _) =>
      openApiBindingLiteral responseExpr
        (document.objectFields schema)
  | _ => responseExpr

private def Document.securityScheme?
    (document : Document)
    (name : String) :
    Option SecurityScheme :=
  (document.securitySchemes.find? fun entry => entry.fst == name).map Prod.snd

private def Document.operationAcceptsBearer
    (document : Document)
    (operation : Operation) :
    Bool :=
  operation.security.any fun requirement =>
    requirement.schemes.any fun name =>
      match document.securityScheme? name with
      | some (.httpBearer _) => true
      | _ => false

private def Document.operationAcceptsCookie
    (document : Document)
    (operation : Operation) :
    Bool :=
  operation.security.any fun requirement =>
    requirement.schemes.any fun name =>
      match document.securityScheme? name with
      | some (.apiKeyCookie _) => true
      | _ => false

private def Document.operationAcceptsBasic
    (document : Document)
    (operation : Operation) : Bool :=
  operation.security.any fun requirement =>
    requirement.schemes.any fun name =>
      match document.securityScheme? name with
      | some .httpBasic => true
      | _ => false

private def Document.operationCredentialSchemesExpr
    (document : Document)
    (operation : Operation) : String :=
  let schemes := operation.security.flatMap fun requirement =>
    requirement.schemes.filterMap fun name =>
      match document.securityScheme? name with
      | some (.httpBearer _) =>
          some (".bearer " ++ leanStringLiteral name)
      | some (.apiKeyCookie cookieName) =>
          some (".cookie " ++ leanStringLiteral name ++ " " ++
            leanStringLiteral cookieName)
      | some .httpBasic =>
          some (".basic " ++ leanStringLiteral name)
      | none => none
  "[" ++ String.intercalate ", " schemes ++ "]"

private def Document.operationCredentialPresentationExpr
    (document : Document)
    (operation : Operation) : String :=
  "PddHttpProfile.Credential.fromSchemes " ++
    document.operationCredentialSchemesExpr operation ++ " headers"

private def Document.responseBodyHelperLean
    (document : Document)
    (config : OpenApiHttpServerRenderConfig)
    (operation : Operation)
    (response : Response)
    (schemaName : String) :
    String :=
  let bodyType :=
    openApiServerBodyType config
      (operationResponseStatusBodyTypeName operation.operationId
        response.statusText)
  let prefixName := sanitizeOpenApiName operation.operationId ++ "Response" ++ response.statusText
  let toJsonExpr :=
    if document.schemaNeedsSchemaLocalCodec schemaName then
      qualifyOpenApiName config.openApiPropertiesNamespace
        (schemaBodyToJsonName schemaName)
    else
      "Lean.toJson"
  let fromJsonExpr :=
    if document.schemaNeedsSchemaLocalCodec schemaName then
      qualifyOpenApiName config.openApiPropertiesNamespace
        (schemaBodyFromJsonName schemaName)
    else
      "Lean.fromJson?"
  let payloadExpr? :=
    config.responsePayloadExpr?.map fun render =>
      render operation.operationId response.statusCode "response"
  let payloadStep :=
    match payloadExpr? with
    | none => ""
    | some payloadExpr =>
        "  let payload ← match (" ++ payloadExpr ++ ") with\n" ++
        "    | some payload => pure payload\n" ++
        "    | none => throw " ++ leanStringLiteral
          ("response constructor does not match " ++ operation.operationId ++
            " status " ++ response.statusText) ++ "\n"
  let responseSource := if payloadExpr?.isSome then "payload" else "response"
  let entity := match response.mediaType with
    | some (.utf8 mediaType) =>
      "  match json with\n" ++
      "  | .str body => pure (.text " ++ leanStringLiteral mediaType ++ " body)\n" ++
      "  | _ => throw \"textual OpenAPI response did not encode as a JSON string\"\n\n"
    | _ => "  pure (.json json)\n\n"
  "def " ++ prefixName ++ "Project (response : " ++ config.domainResponseType ++
    ") : Except String " ++ bodyType ++ " := do\n" ++ payloadStep ++
    "  pure (" ++ document.responseBodyJsonExpr schemaName responseSource ++
    " : " ++ bodyType ++ ")\n\n" ++
    "def " ++ prefixName ++ "Serialize (body : " ++ bodyType ++
    ") : Except String PddHttpProfile.Json.ResponseBody := do\n" ++
    "  let json := " ++ toJsonExpr ++ " body\n" ++
    "  let _ : " ++ bodyType ++ " ← " ++ fromJsonExpr ++ " json\n" ++ entity ++
    "def " ++ prefixName ++ "Json (response : " ++ config.domainResponseType ++
    ") : Except String PddHttpProfile.Json.ResponseBody := do\n" ++
    "  " ++ prefixName ++ "Serialize (← " ++ prefixName ++ "Project response)\n\n"

/-- One property and the response branch (if any) that owns it. Keeping the
response model here avoids recovering a status or schema from theorem names. -/
private def wireProperties (operation : Operation) : List (Option Response × Property × String) :=
  operation.properties.map (fun p => (none, p, p.id)) ++
    operation.responses.flatMap fun response => response.properties.map fun p =>
      (some response, p, openApiResponseNestedPropertyId response.statusText p.id)

private def Document.wirePropertyLean
    (document : Document) (config : OpenApiPropertyObligationsRenderConfig)
    (wire : WirePropertyConfig) (operation : Operation) (response? : Option Response)
    (property : Property) (id : String) : String × String := Id.run do
  let op := operation.operationId
  let constructor := leanEndpointConstructorName op
  let prefixName := wire.codecNamespace ++ "." ++ sanitizeOpenApiName op
  let theoremName := sanitizeOpenApiName (op ++ "_" ++ id)
  let hasPayload := !wire.nullaryOperations.contains op
  let invocation := wire.invocationType ++ "." ++ constructor ++ (if hasPayload then " payload" else "")
  let bodyDecl := operation.requestSchemaName.map fun schemaName =>
    let value := document.wireRequestBodyLiteral schemaName "payload"
    ("requestBody : " ++ operationRequestBodyTypeName op, value)
  let paramFields := document.parameterFields operation
  let paramDecl := if paramFields.isEmpty then [] else
    [("requestParams : " ++ operationRequestParamsTypeName op, openApiBindingLiteral "payload" paramFields)]
  let locals := [("decodedReq", invocation)] ++ wire.executionLocals ++ bodyDecl.toList ++ paramDecl ++
    paramFields.map (fun field => (field.leanName, "payload." ++ field.leanName))
  let custom := mergeOpenApiContext (mergeOpenApiContext document.globalContext operation.context) property.context
  let publicBinders : List OpenApiBinder := [
    { name := "wireReq", typeExpr := "Std.Http.Request String" },
    { name := "wireResp", typeExpr := "Std.Http.Response ByteArray" }] ++
    (if hasPayload then [{ name := "payload", typeExpr := wire.payloadType op }] else []) ++
    wire.executionBinders ++ document.globalContext.binders ++ operation.context.binders
  let premiseCount := custom.assumptions.length
  let customNames := (List.range premiseCount).map fun i => "hyp" ++ toString i
  let status := response?.map (fun response => response.statusText)
  let bodyStatus := response?.bind fun response => response.schemaName.map fun _ => response.statusText
  let customAssumptions := renderOpenApiAssumptions (operation.specName.getD "") custom.assumptions
  let propertyArgs := property.context.binders.map (·.name)
  let propertyBinders := if propertyArgs.isEmpty then "" else
    "∀ " ++ renderOpenApiBinders property.context.binders ++ ",\n  "
  let claim := withHttpBodies wire operation response? "wireReq" "wireResp" "result.response"
    (propertyBinders ++ customAssumptions ++ "(" ++ property.statement ++ ")")
  let inputObservers :=
    (operation.requestSchemaName.map (fun _ =>
      prefixName ++ "DecodeRequestBody wireReq.body = .ok requestBody")).toList ++
    (paramDecl.map fun _ => prefixName ++ "ParseRequestParams wireReq.line.uri = .ok requestParams")
  let encodedClaim := match response?, bodyStatus with
    | none, _ =>
        prefixName ++ "ResponseBodyBytes (" ++ prefixName ++ "ResponseBodyOf result.response wireResp) = .ok wireResp.body ∧\n  " ++ claim
    | some _, none => "wireResp.body = ByteArray.empty ∧\n  " ++ claim
    | _, some code =>
        let fn := prefixName ++ "Response" ++ code
        "∃ (responseBody : " ++ operationResponseStatusBodyTypeName op code ++
          ") (entity : PddHttpProfile.Json.ResponseBody),\n  " ++
          fn ++ "Project result.response = .ok responseBody ∧\n  " ++
          fn ++ "Serialize responseBody = .ok entity ∧\n  " ++
          "wireResp.body = entity.toBytes ∧\n  " ++ claim
  let letLines := String.join <| locals.map fun (name, value) => "  let " ++ name ++ " := " ++ value ++ "\n"
  let statement := "def " ++ theoremName ++ " : Prop :=\n  ∀ " ++ renderOpenApiBinders publicBinders ++ ",\n" ++
    letLines ++
    "  DecodedAt ." ++ constructor ++ " wireReq decodedReq →\n  " ++ wire.step ++ " →\n  " ++
    wire.codecNamespace ++ ".encodeHttpResponse (some ." ++ constructor ++ ") result = .ok wireResp →\n  " ++
    (status.map (fun code => "wireResp.line.status.toCode.toNat = " ++ code ++ " →\n  ")).getD "" ++
    (if inputObservers.isEmpty then encodedClaim else
      "(" ++ String.intercalate " ∧ " inputObservers ++ ") ∧\n  (" ++ encodedClaim ++ ")") ++ "\n\n"
  let domainArgs := config.domainContext.binders.map fun binder => match binder.name with
    | "httpReq" => "wireReq"
    | "httpResp" => "wireResp"
    | name => name
  let args := document.globalContext.binders.map (·.name) ++ domainArgs ++ operation.context.binders.map (·.name)
  let requestArgs := bodyDecl.toList.map (fun _ => "requestBody") ++
    paramDecl.map (fun _ => "requestParams")
  let bodyArgs := bodyStatus.toList.map fun _ => "responseBody"
  let extraProofs := (bodyDecl.toList ++ paramDecl).map fun _ => "rfl"
  let customPrefix := customNames.take (document.globalContext.assumptions.length + operation.context.assumptions.length)
  let customSuffix := customNames.drop customPrefix.length
  let proofs := config.requestEndpointProjectionExpr.toList.map (fun _ => "rfl") ++ customPrefix.take document.globalContext.assumptions.length ++
    wire.contextProofs ++ customPrefix.drop document.globalContext.assumptions.length ++ extraProofs ++
    status.toList.map (fun _ => "hStatus") ++ bodyStatus.toList.map (fun _ => "hBinding") ++ customSuffix
  let proof := "theorem " ++ theoremName ++ "_ofDecoded (refines : " ++ wire.refinementType ++ ")\n" ++
    "    (cert : " ++ config.namespaceName ++ "." ++ config.theoremStructureName ++ ") : " ++ theoremName ++ " := by\n" ++
    "  intro " ++ String.intercalate " " (publicBinders.map (·.name)) ++ "\n" ++
    letLines ++ "  dsimp only\n" ++
    "  intro hDecoded hStep hEncoded" ++ (if status.isSome then " hStatus" else "") ++ "\n" ++
    "  have hEndpoint := " ++ wire.refinementApplication ++ "\n" ++
    "  have hStatusEq := " ++ wire.codecNamespace ++ ".encodeHttpResponse_status hEncoded\n" ++
    (if inputObservers.isEmpty then "" else
      "  refine ⟨" ++ prefixName ++ "DecodedFields hDecoded, ?_⟩\n") ++
    (match response?, bodyStatus with
    | none, _ =>
        let hasSchema := operation.responses.any (·.schemaName.isSome)
        "  refine ⟨" ++ prefixName ++ "ResponseBodyWire hEncoded" ++
          (if hasSchema then " rfl" else "") ++ ", ?_⟩\n"
    | some response, none =>
        "  refine ⟨" ++ prefixName ++ "Response" ++ response.statusText ++ "Wire hEncoded hStatus, ?_⟩\n"
    | _, some code =>
        let fn := prefixName ++ "Response" ++ code
        let binding := operationResponseStatusBodyBindingName op code
        "  obtain ⟨responseBody, entity, hProject, hSerialize, hBytes⟩ :=\n" ++
        "    " ++ fn ++ "Wire hEncoded hStatus rfl\n" ++
        "  refine ⟨responseBody, entity, hProject, hSerialize, hBytes, ?_⟩\n" ++
        "  have hBinding := " ++ binding ++ "_ofProject hProject\n") ++
    (if (propertyArgs ++ customNames).isEmpty then "" else
      "  dsimp (config := { failIfUnchanged := false }) only\n  intro " ++
        String.intercalate " " (propertyArgs ++ customNames) ++ "\n") ++
    "  exact cert." ++ openApiOperationPropertyTheoremFieldName op ++ "." ++ theoremName ++ "\n    " ++
    String.intercalate " " (args ++ requestArgs ++ bodyArgs ++ propertyArgs ++ proofs) ++ "\n\n"
  return (statement, proof)

private def Document.boundaryObligations
    (document : Document) (config : OpenApiPropertyObligationsRenderConfig)
    (wire : WirePropertyConfig) : List (String × String) :=
  let endpoint := match config.requestEndpointProjectionExpr with
    | some projection => ("", "", "(" ++ projection ++ " decodedReq)")
    | none =>
      ("(wireReq : Std.Http.Request String) (endpoint : " ++ config.endpointIdType ++ ") ",
       "DecodedAt endpoint wireReq decodedReq →\n  ", "endpoint")
  let encodable :=
    "∀ " ++ endpoint.1 ++ "(decodedReq : " ++ wire.invocationType ++ ") " ++
    renderOpenApiBinders wire.executionBinders ++ ",\n  " ++ endpoint.2.1 ++
    "(" ++ wire.executionInput ++ ") →\n  " ++ wire.step ++ " →\n  " ++
    "∃ reply, " ++ wire.codecNamespace ++ ".encodeHttpResponse (some " ++ endpoint.2.2 ++ ") result = .ok reply"
  ("responseEncodable", encodable) :: document.operations.flatMap fun operation =>
    operation.rejections.map fun (id, condition) =>
      let name := sanitizeOpenApiName (operation.operationId ++ "_reject_" ++ id)
      (name, "∀ (raw : Std.Http.Request String),\n  " ++ wire.codecNamespace ++
        ".operationOf raw.line.method raw.line.uri = some ." ++ leanEndpointConstructorName operation.operationId ++
        " →\n  (" ++ condition ++ ") →\n  PddHttpProfile.Server.RejectsBadRequest " ++
        wire.codecNamespace ++ ".httpRequestFromStd raw")

private def boundaryFields (entries : List (String × String)) : String :=
  String.join <| entries.map fun (name, _) => "  " ++ name ++ " : " ++ name ++ "Obligation\n"

private def Document.wirePropertyCertificateLean
    (document : Document) (config : OpenApiPropertyObligationsRenderConfig)
    (wire : WirePropertyConfig) (properties : List OpenApiProperty) : String :=
  let groups := document.operations.map fun operation =>
    let fields := wireProperties operation
    (operation.operationId, fields.map fun (response, property, id) =>
      (sanitizeOpenApiName (operation.operationId ++ "_" ++ id),
        document.wirePropertyLean config wire operation response property id))
  let groups := groups.filter (fun (_, fields) => !fields.isEmpty)
  let declarations := groups.flatMap fun (_, fields) => fields.map (fun (_, s, _) => s)
  let proofs := groups.flatMap fun (_, fields) => fields.map (fun (_, _, p) => p)
  let obligations := document.boundaryObligations config wire
  let boundaryProofs := String.join <| obligations.map fun (name, _) =>
    "    " ++ name ++ " := cert." ++ name ++ "\n"
  let parts := groups.map fun (op, fields) =>
    "    " ++ openApiOperationPropertyTheoremFieldName op ++ " := {\n" ++
      String.join (fields.map fun (name, _, _) => "      " ++ name ++ " := " ++ name ++ "_ofDecoded refines cert\n") ++ "    }\n"
  let bindingProofs := document.operations.flatMap fun operation => operation.responses.filterMap fun response => do
    let _ ← response.schemaName
    guard (!response.properties.isEmpty)
    let code := response.statusText
    let binding := operationResponseStatusBodyBindingName operation.operationId code
    let project := wire.codecNamespace ++ "." ++ sanitizeOpenApiName operation.operationId ++ "Response" ++ code ++ "Project"
    return "theorem " ++ binding ++ "_ofProject {domainResponse : " ++ config.bodyRenderConfig.responseType ++
      "} {body : " ++ operationResponseStatusBodyTypeName operation.operationId code ++ "}\n" ++
      "    (project : " ++ project ++ " domainResponse = .ok body) : " ++ binding ++ " domainResponse body := by\n" ++
      "  cases domainResponse <;> cases project <;> rfl\n\n"
  "namespace Http\n\n" ++
    "-- Each property can use any field of the generated operation context.\n" ++
    "set_option linter.unusedVariables false\n\n" ++ String.join bindingProofs ++ String.join declarations ++
    renderOpenApiPropertyTheoremStructure config.theoremStructureName config.holdDefinitionName properties
      (boundaryFields obligations) ++ "\n" ++
    String.join proofs ++
    "def ofDecoded (refines : " ++ wire.refinementType ++ ") (cert : " ++ config.namespaceName ++ "." ++
    config.theoremStructureName ++ ") : " ++ config.theoremStructureName ++ " :=\n  {\n" ++ boundaryProofs ++ String.join parts ++ "  }\n\n" ++
    "theorem holdOfDecoded (refines : " ++ wire.refinementType ++ ") (h : " ++ config.namespaceName ++ "." ++
    config.holdDefinitionName ++ ") : " ++ config.holdDefinitionName ++ " :=\n" ++
    "  h.elim fun cert => ⟨ofDecoded refines cert⟩\n\nend Http\n\n"

def openApiPropertyObligationsLean
    (_sourceName : String)
    (config : OpenApiPropertyObligationsRenderConfig)
    (document : Document) (wireModule : Option String := none)
    (inContracts : Bool := false) :
    Except String String := do
  let config := if config.wire?.isNone then config else
    let rawBinders : List OpenApiBinder := [
      { name := "httpReq", typeExpr := "Std.Http.Request String" },
      { name := "httpResp", typeExpr := "Std.Http.Response ByteArray" }]
    let domain := config.domainContext
    let missing := rawBinders.filter fun b => !domain.binders.any (·.name == b.name)
    { config with domainContext := { domain with binders := domain.binders ++ missing } }
  if let some wire := config.wire? then
    unless wire.contextProofs.length == config.domainContext.assumptions.length do
      throw s!"{_sourceName}: wire property context must supply a proof of every domain assumption"
    for operation in document.operations do
      let aliases := (document.parameterFields operation).map (·.leanName)
      for (_, property, _) in wireProperties operation do
        let customNames := (document.globalContext.binders ++ operation.context.binders ++ property.context.binders).map (·.name)
        let reserved := ["httpReq", "httpResp", "wireReq", "wireResp", "payload", "decodedReq", "result", "requestBody", "requestParams", "responseBody"] ++
          wire.executionBinders.map (·.name) ++ wire.executionLocals.map (·.1) ++ config.domainContext.binders.map (·.name)
        if let name :: _ := PddCore.duplicateStrings ((reserved.eraseDups) ++ aliases ++ customNames) then
          throw s!"{_sourceName}: {operation.operationId}.{property.id}: ambiguous OpenAPI theorem binder `{name}`"
  let properties := if inContracts then [] else document.openApiProperties config
  if config.wire?.isNone && document.operations.any (fun op => !op.rejections.isEmpty) then
    throw s!"{_sourceName}: raw request rejections require the HTTP wire codec"
  let obligations := (config.wire?.map (document.boundaryObligations config)).getD []
  if let name :: _ := PddCore.duplicateStrings (obligations.map Prod.fst) then
    throw s!"{_sourceName}: ambiguous HTTP boundary property {name}"
  let imports := List.eraseDups
    ("Lean.Data.Json.FromToJson" :: "PddHttpProfile.Proof" ::
      wireModule.toList ++ config.imports ++ document.defaultImports ++
      document.operations.flatMap Operation.imports)
  pure <|
    renderLeanImports imports ++ "\n" ++
    "namespace " ++ config.namespaceName ++ "\n\n" ++
    renderLeanOpenNamespaces config.openNamespaces ++
    (if wireModule.isNone then document.wireTypesLean else "") ++
    config.replyDeclarations ++
    document.generatedBodySupportLean config.bodyRenderConfig config.wire? ++
    (config.wire?.map (fun w =>
      "def DecodedAt (endpoint : " ++ config.endpointIdType ++ ") (httpReq : Std.Http.Request String)\n" ++
      "    (invocation : " ++ w.invocationType ++ ") : Prop :=\n" ++
      "  (" ++ w.codecNamespace ++ ".httpRequestFromStd httpReq).map (fun (op, req) => (op, req.body)) =\n" ++
      "    .ok (some endpoint, some invocation)\n\n")).getD "" ++
    String.join (properties.map fun property =>
      -- Every contract of an operation has access to the decoded parameters,
      -- including variants such as a 401 that only mention authentication.
      (if config.wire?.isSome then "set_option linter.unusedVariables false in\n" else "") ++
        openApiPropertyDefinition property) ++ "\n" ++
    document.failureResponsePolicyLean config ++
    String.join (obligations.map fun (name, statement) =>
      "def " ++ name ++ "Obligation : Prop :=\n  " ++ statement ++ "\n\n") ++
    renderOpenApiPropertyTheoremStructure
      config.theoremStructureName config.holdDefinitionName
      properties (boundaryFields obligations) ++ "\n" ++
    (config.wire?.map (fun w => document.wirePropertyCertificateLean config w properties)).getD "" ++
    "end " ++ config.namespaceName ++ "\n"

inductive HttpServerPart where
  | complete
  | wire
  | runtime
deriving BEq

/-- A property on the operation as a whole can see several response schemas.
Give it a sum of their typed bodies and use the same projection and encoder as
the status-specific properties. A successful encode determines the branch. -/
private def operationResponseViewLean (config : OpenApiHttpServerRenderConfig)
    (operation : Operation) : String := Id.run do
  if operation.properties.isEmpty then return ""
  let op := sanitizeOpenApiName operation.operationId
  let typeName := op ++ "ResponseBody"
  let project := typeName ++ "Of"
  let serialize := typeName ++ "Bytes"
  let codes := operation.responses.filterMap fun response => response.schemaName.map fun _ => response.statusText
  let statusPrefix := fun code => op ++ "Response" ++ code
  let checkStatus := fun code => "raw.line.status.toCode.toNat = " ++ code
  let resultType := "PddCore.ApplicationResult " ++ config.domainResponseType ++ " " ++ config.releaseType
  let opCtor := "(some ." ++ leanEndpointConstructorName operation.operationId ++ ")"
  let types := if codes.isEmpty then "abbrev " ++ typeName ++ " := Unit\n\n" else
    "inductive " ++ typeName ++ " where\n" ++ String.join (codes.map fun code =>
      "  | status" ++ code ++ " (body : " ++ openApiServerBodyType config
        (operationResponseStatusBodyTypeName operation.operationId code) ++ ")\n") ++ "  | empty\n\n"
  let view := if codes.isEmpty then
      "def " ++ project ++ " (_ : " ++ config.domainResponseType ++ ") (_ : Std.Http.Response ByteArray) : Unit := ()\n\n"
    else
      "def " ++ project ++ " (response : " ++ config.domainResponseType ++ ") (raw : Std.Http.Response ByteArray) : " ++
        typeName ++ " :=\n  " ++ String.intercalate "\n  else " (codes.map fun code =>
          "if " ++ checkStatus code ++ " then\n    match " ++ statusPrefix code ++ "Project response with\n" ++
          "    | .ok body => .status" ++ code ++ " body\n    | .error _ => .empty") ++ "\n  else .empty\n\n"
  let bytes := "def " ++ serialize ++ " : " ++ typeName ++ " → Except String ByteArray\n" ++
    String.join (codes.map fun code => "  | .status" ++ code ++ " body => PddHttpProfile.Json.ResponseBody.toBytes <$> " ++
      statusPrefix code ++ "Serialize body\n") ++
    (if codes.isEmpty then "  | ()" else "  | .empty") ++ " => .ok ByteArray.empty\n\n"
  let mut proof := ""
  let mut negatives := []
  for code in codes do
    let hyp := "h" ++ code
    proof := proof ++ "  by_cases " ++ hyp ++ " : " ++ checkStatus code ++ "\n" ++
      "  · obtain ⟨body, entity, hp, hs, hw⟩ := " ++ statusPrefix code ++ "Wire hEncoded " ++ hyp ++ " hb\n" ++
      "    simp [" ++ String.intercalate ", " [project, serialize, hyp, "hp", "hs", "hw", "Functor.map", "Except.map"] ++ "]\n"
    negatives := negatives ++ [hyp]
  let bodyPlan := String.intercalate ", " (["responseBodyPlan", "Pure.pure", "Except.pure"] ++ negatives)
  let simplifyView := (if codes.isEmpty then [] else [project]) ++ [serialize, "empty"] ++ negatives
  proof := proof ++ "  have empty := encodeHttpResponse_empty hEncoded (by intro body; simp [" ++ bodyPlan ++ "])\n" ++
    "  simp [" ++ String.intercalate ", " simplifyView ++ "]\n\n"
  let theoremText := "theorem " ++ typeName ++ "Wire {result : " ++ resultType ++ "} {raw : Std.Http.Response ByteArray}\n" ++
    "    (hEncoded : encodeHttpResponse " ++ opCtor ++ " result = .ok raw)" ++
    (if codes.isEmpty then "" else "\n    (hb : (" ++ config.encodeResponseExpr ++
      " result.response).body = some result.response)") ++ " :\n" ++
    "    " ++ serialize ++ " (" ++ project ++ " result.response raw) = .ok raw.body := by\n" ++ proof
  return types ++ view ++ bytes ++ theoremText

private def responseObservationLean (config : OpenApiHttpServerRenderConfig) (document : Document) : String :=
  let encoded := "(" ++ config.encodeResponseExpr ++ " result.response)"
  let resultType := "PddCore.ApplicationResult " ++ config.domainResponseType ++ " " ++ config.releaseType
  let binders := "{result : " ++ resultType ++ "} {raw : Std.Http.Response ByteArray}"
  let parts := String.intercalate "\n" [
    "private theorem encodeHttpResponse_parts {op : Operation} " ++ binders,
    "    (h : encodeHttpResponse op result = .ok raw) :",
    "    ∃ envelope plan, envelope.response = " ++ encoded ++ " ∧",
    "      toResponsePlan op envelope = .ok plan ∧ plan.toHttpResponse = .ok raw := by",
    "  cases he : runtimeResultOfApplicationResult result with",
    "  | error msg => simp [encodeHttpResponse, he, Bind.bind, Except.bind] at h",
    "  | ok envelope =>",
    "    cases hp : toResponsePlan op envelope with",
    "    | error msg => simp [encodeHttpResponse, he, hp, Bind.bind, Except.bind] at h",
    "    | ok plan =>",
    "      exact ⟨envelope, plan, PddHttpProfile.Server.ResponseEnvelope.ofApplicationResult_response he,",
    "        hp, by simpa [encodeHttpResponse, he, hp, Bind.bind, Except.bind] using h⟩",
    "",
    "theorem encodeHttpResponse_status {op : Operation} " ++ binders,
    "    (h : encodeHttpResponse op result = .ok raw) : raw.line.status = " ++ encoded ++ ".line.status := by",
    "  obtain ⟨env, plan, he, hp, hw⟩ := encodeHttpResponse_parts h",
    "  have hs := (PddHttpProfile.Json.ResponsePlan.checked_fields hp).1",
    "  exact (PddHttpProfile.Json.ResponsePlan.toHttpResponse_status hw).trans (hs.trans (congrArg (·.line.status) he))",
    "",
    "theorem encodeHttpResponse_empty {op : Operation} " ++ binders,
    "    (h : encodeHttpResponse op result = .ok raw)",
    "    (emptyPlan : ∀ body, responseBodyPlan op raw.line.status body = .ok none) : raw.body = ByteArray.empty := by",
    "  obtain ⟨env, plan, he, hp, hw⟩ := encodeHttpResponse_parts h",
    "  have status : raw.line.status = env.response.line.status :=",
    "    (encodeHttpResponse_status h).trans (congrArg (·.line.status) he).symm",
    "  have bodyOk := (PddHttpProfile.Json.ResponsePlan.checked_fields hp).2",
    "  have noBody : (none : Option PddHttpProfile.Json.ResponseBody) = plan.body := by",
    "    cases hv : env.response.body with",
    "    | none => simpa [hv, Pure.pure, Except.pure] using bodyOk",
    "    | some value =>",
    "      have e := emptyPlan value",
    "      rw [status] at e",
    "      by_cases is204 : env.response.line.status.toCode.toNat = 204 <;>",
    "        simpa [hv, is204, e, Pure.pure, Except.pure] using bodyOk",
    "  rw [PddHttpProfile.Json.ResponsePlan.toHttpResponse_body hw, ← noBody]",
    "  rfl",
    "", ""]
  let entities := String.join <| document.operations.flatMap fun operation =>
    operation.responses.filterMap fun response => response.schemaName.map fun _ =>
      let name := sanitizeOpenApiName operation.operationId ++ "Response" ++ response.statusText
      let op := "(some ." ++ leanEndpointConstructorName operation.operationId ++ ")"
      let simpCodec := "[" ++ name ++ "Json, proj, Bind.bind, Except.bind, Functor.map, Except.map]"
      String.intercalate "\n" [
        "theorem " ++ name ++ "Wire " ++ binders,
        "    (h : encodeHttpResponse " ++ op ++ " result = .ok raw)",
        "    (hs : raw.line.status.toCode.toNat = " ++ response.statusText ++ ")",
        "    (hb : " ++ encoded ++ ".body = some result.response) :",
        "    ∃ body entity, " ++ name ++ "Project result.response = .ok body ∧",
        "      " ++ name ++ "Serialize body = .ok entity ∧ raw.body = entity.toBytes := by",
        "  obtain ⟨env, plan, he, hp, hw⟩ := encodeHttpResponse_parts h",
        "  have code := (congrArg (fun s : Std.Http.Status => s.toCode.toNat) (encodeHttpResponse_status h)).symm.trans hs",
        "  have bodyOk := (PddHttpProfile.Json.ResponsePlan.checked_fields hp).2",
        "  have encodedBody : (some <$> " ++ name ++ "Json result.response) = .ok plan.body := by",
        "    simpa [he, hb, responseBodyPlan, code] using bodyOk",
        "  cases proj : " ++ name ++ "Project result.response with",
        "  | error msg => simp " ++ simpCodec ++ " at encodedBody",
        "  | ok body =>",
        "    cases ser : " ++ name ++ "Serialize body with",
        "    | error msg => simp [" ++ name ++ "Json, proj, ser, Bind.bind, Except.bind, Functor.map, Except.map] at encodedBody",
        "    | ok entity =>",
        "      have eqBody : some entity = plan.body := by",
        "        simpa [" ++ name ++ "Json, proj, ser, Bind.bind, Except.bind, Functor.map, Except.map] using encodedBody",
        "      exact ⟨body, entity, rfl, ser, by rw [PddHttpProfile.Json.ResponsePlan.toHttpResponse_body hw, ← eqBody]; rfl⟩",
        "", ""]
  let emptyResponses := String.join <| document.operations.flatMap fun operation =>
    operation.responses.filterMap fun response => do
      guard (response.schemaName.isNone && !response.properties.isEmpty)
      let name := sanitizeOpenApiName operation.operationId ++ "Response" ++ response.statusText
      let op := "(some ." ++ leanEndpointConstructorName operation.operationId ++ ")"
      let hasSchemas := operation.responses.any fun branch => branch.schemaName.isSome
      return String.intercalate "\n" [
        "theorem " ++ name ++ "Wire " ++ binders,
        "    (h : encodeHttpResponse " ++ op ++ " result = .ok raw)",
        "    (" ++ (if hasSchemas then "hs" else "_hs") ++ " : raw.line.status.toCode.toNat = " ++
          response.statusText ++ ") : raw.body = ByteArray.empty := by",
        "  apply encodeHttpResponse_empty h",
        (if hasSchemas then "  intro body\n  simp [responseBodyPlan, hs, Pure.pure, Except.pure]"
          else "  exact fun _ => rfl"),
        "", ""]
  parts ++ entities ++ emptyResponses

private def Document.requestObservationLean (document : Document) (config : OpenApiHttpServerRenderConfig) : String :=
  let introProof := String.intercalate "\n" [
    "private theorem routedDecode {raw : Std.Http.Request String} {endpoint : " ++ config.endpointIdType ++ "}",
    "    {invocation : " ++ config.applicationRequestType ++ "}",
    "    (h : (httpRequestFromStd raw).map (fun (op, req) => (op, req.body)) = .ok (some endpoint, some invocation)) :",
    "    ∃ decoded, decodeOperation (some endpoint) raw = .ok decoded ∧ decoded.body = some invocation := by",
    "  cases hd : decodeOperation (operationOf raw.line.method raw.line.uri) raw with",
    "  | error msg => simp [httpRequestFromStd, hd, Bind.bind, Except.bind, Except.map] at h",
    "  | ok decoded =>",
    "    have both : (operationOf raw.line.method raw.line.uri, decoded.body) = (some endpoint, some invocation) := by",
    "      simpa [httpRequestFromStd, hd, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map] using h",
    "    exact ⟨decoded, (congrArg (fun op => decodeOperation op raw) (congrArg Prod.fst both)).symm.trans hd,",
    "      congrArg Prod.snd both⟩", "", ""]
  introProof ++ String.join (document.operations.filterMap fun operation => Id.run do
    let op := operation.operationId
    let params := document.parameterFields operation
    if operation.requestSchemaName.isNone && params.isEmpty then return none
    let nullary := config.nullaryOperations.contains op
    let ctor := leanEndpointConstructorName op
    let name := sanitizeOpenApiName op
    let invocation := "." ++ ctor ++ (if nullary then "" else " payload")
    let mut claims := []
    let mut reads : List (String × String × String) := []
    if let some schema := operation.requestSchemaName then
      let requireBody := if operation.requestMediaType == some .formUrlEncoded then
          "PddHttpProfile.Form.requireRequestBody" else "PddHttpProfile.Json.requireJsonRequestBody"
      let read := openApiHttpServerRequestBodyDecodeName op ++ " httpReq.body"
      let expected := document.wireRequestBodyLiteral schema "payload"
      claims := [read ++ " = .ok (" ++ expected ++ " : " ++
        openApiServerBodyType config (operationRequestBodyTypeName op) ++ ")"]
      reads := [(requireBody ++ " httpReq.line.headers httpReq.body", "hContent", "checked"),
        (read, "hBody", "parsedBody")]
    if !params.isEmpty then
      let read := openApiHttpServerRequestParamsParseName op ++ " httpReq.line.uri"
      claims := claims ++ [read ++ " = .ok (" ++ openApiBindingLiteral "payload" params ++
        " : " ++ openApiServerBodyType config (operationRequestParamsTypeName op) ++ ")"]
      reads := reads ++ [(read, "hParams", "parsedParams")]
    let mut lines := [
      "theorem " ++ name ++ "DecodedFields {httpReq : Std.Http.Request String}" ++ (if nullary then "" else " {payload}"),
      "    (h : (httpRequestFromStd httpReq).map (fun (op, req) => (op, req.body)) = .ok (some ." ++ ctor ++ ", some (" ++ invocation ++ "))) :",
      "    " ++ String.intercalate " ∧\n    " claims ++ " := by",
      "  obtain ⟨decoded, hd, same⟩ := routedDecode h"]
    let mut indent := "  "
    let mut eqs := ["decodeOperation", "Bind.bind", "Except.bind"]
    for (read, fact, value) in reads do
      eqs := eqs ++ [fact]
      lines := lines ++ [indent ++ "cases " ++ fact ++ " : " ++ read ++ " with",
        indent ++ "| error msg => simp [" ++ String.intercalate ", " eqs ++ "] at hd",
        indent ++ "| ok " ++ value ++ " =>"]
      indent := indent ++ "  "
    lines := lines ++ [indent ++ "simp [" ++ String.intercalate ", " (eqs ++ ["Pure.pure", "Except.pure"]) ++ "] at hd",
      indent ++ "subst decoded"]
    if !nullary then
      lines := lines ++ [indent ++ "simp [" ++ config.applicationRequestType ++ "." ++
        applicationRequestBuilderName op ++ "] at same", indent ++ "subst payload"]
    if operation.requestSchemaName.isSome then lines := lines ++ [indent ++ "cases parsedBody"]
    if !params.isEmpty then lines := lines ++ [indent ++ "cases parsedParams"]
    let bodyProof := if operation.requestSchemaName.any document.requestUsesRecordOverride then
        "congrArg Except.ok (" ++ openApiHttpServerRequestBodyDecodeName op ++ "_fields hBody)"
      else "rfl"
    let finish := if claims.length == 1 then "exact " ++ bodyProof else "exact ⟨" ++ bodyProof ++ ", rfl⟩"
    return some (String.intercalate "\n" (lines ++ [indent ++ finish, "", ""])))

def openApiHttpServerLean
    (_sourceName : String)
    (config : OpenApiHttpServerRenderConfig)
    (document : Document) (part : HttpServerPart := .complete)
    (schemaOpenNamespaces : List String := []) :
    Except String String := do
  let routeDefinitions ←
    openApiHttpPathDefinitionsLeanFromEndpoints _sourceName
      { endpointIdType := config.endpointIdType }
      document.endpointOperations
  let schemas := document.operationSchemas
  let operationIds := document.operations.map Operation.operationId
  if config.requireTransportBadRequestResponse then
    for operation in document.operations do
      unless operation.responses.any fun response => response.statusCode == 400 do
        failure _sourceName
          s!"paths.{operation.path}.{operation.operationId}.responses"
          "must declare response 400 because the raw HTTP boundary can reject body reading or decoding"
  let cookieResponses := document.operations.flatMap fun operation =>
    operation.responses.filterMap fun response => do
      let header ← response.headers.find? fun header => header.name.toLower == "set-cookie"
      let action ← header.credential
      pure (operation.operationId, response.statusCode, action)
  let mut issuedHeaders : List (String × Nat × String) := []
  for operation in document.operations do
    for response in operation.responses do
      let issued := response.headers.filter fun header =>
        header.name.toLower != "set-cookie" && header.credential == some .issue
      match issued with
      | [] => pure ()
      | [header] => issuedHeaders := issuedHeaders ++ [(operation.operationId, response.statusCode, header.name)]
      | _ =>
        failure _sourceName operation.operationId
          s!"response {response.statusCode} declares multiple credential headers for a single released value"
  for operationId in config.requestBodyDerivedAssignments.map (·.operationId) do
    unless operationIds.contains operationId do
      failure _sourceName "server"
        s!"references unknown configured operationId `{operationId}`"
  let operationUsesSecurity := document.operations.any fun operation =>
    document.operationAcceptsBearer operation ||
      document.operationAcceptsCookie operation ||
      document.operationAcceptsBasic operation
  match config.security? with
  | none =>
      if operationUsesSecurity || !cookieResponses.isEmpty || !issuedHeaders.isEmpty then
        failure _sourceName "server.security"
          "is required because at least one operation declares OpenAPI security or a credential response header"
  | some security =>
      if part != .complete && security.requestBodyWithPresentationExpr.isSome then
        failure _sourceName "server.security.requestBodyWithPresentationExpr"
          "cannot rewrite decoded operation fields in HTTP properties; configure fromHttpCredential on the additional request field"
      for operation in document.operations do
        if operation.security.any (fun requirement => !requirement.schemes.isEmpty) &&
            security.requestBodyWithPresentationExpr.isNone &&
            !config.requestBodyDerivedAssignments.any (fun a => a.operationId == operation.operationId && a.fromCredential) then
          failure _sourceName operation.operationId "must connect HTTP security to an additional request field using fromHttpCredential"
      if !issuedHeaders.isEmpty && security.credentialHeaderValueFromReleaseExpr.isNone then
        failure _sourceName "server.security.credentialHeaderValueFromReleaseExpr"
          "is required when a response issues a credential in a non-cookie header"
      if (cookieResponses.any fun (_, _, action) => action == .issue) &&
          security.credentialCookieValueFromReleaseExpr.isNone then
        failure _sourceName "server.security.credentialCookieValueFromReleaseExpr"
          "is required when a response issues a credential cookie"
  let assignmentKeys :=
    config.requestBodyDerivedAssignments.map fun assignment =>
      assignment.operationId ++ "::" ++ assignment.targetFieldName
  match PddCore.duplicateStrings assignmentKeys with
  | _ :: _ =>
      failure _sourceName "server.requestBodyDerivedAssignments"
        "contains duplicate operation and target-field assignments"
  | [] => pure ()
  for assignment in config.requestBodyDerivedAssignments do
    unless sanitizeLeanIdentifier "field" assignment.targetFieldName ==
        assignment.targetFieldName do
      failure _sourceName "server.requestBodyDerivedAssignments"
        s!"uses invalid Lean target field `{assignment.targetFieldName}`"
    match document.operations.find? fun operation =>
        operation.operationId == assignment.operationId with
    | some operation =>
        if operation.requestSchemaName.isNone && !assignment.fromCredential &&
            !assignment.fromRequestHead then
          failure _sourceName "server.requestBodyDerivedAssignments"
            s!"targets bodyless operation `{assignment.operationId}`"
    | none => pure ()
  let declaredCookieName :=
    document.securitySchemes.findSome? fun entry =>
      match entry.snd with
      | .apiKeyCookie name => some name
      | _ => none
  let cookieName? ←
    match config.security? with
    | none => pure none
    | some security =>
        let cookieName ←
          match security.credentialCookieName, declaredCookieName with
          | some configured, some declared =>
              if configured == declared then
                pure configured
              else
                failure _sourceName "server.security.credentialCookieName"
                  s!"configures `{configured}`, but OpenAPI declares `{declared}`"
          | some configured, none => pure configured
          | none, some declared => pure declared
          | none, none => pure "pdd_session"
        unless (Std.Http.Header.Name.ofString? cookieName).isSome do
          failure _sourceName "server.security.credentialCookieName"
            s!"uses invalid cookie name `{cookieName}`"
        pure (some cookieName)
  let imports := List.eraseDups <|
    ["PddCore.Application", "PddCore.Runtime",
      "PddHttpProfile.Form", "PddHttpProfile.JsonServer"] ++ config.wireImports ++
      (if part == .wire then [] else config.imports)
  let requestHelpers :=
    String.join <| document.operations.map fun operation =>
      document.operationRequestHelpersLean config operation
  let requestCases :=
    String.join <| document.operations.map fun operation =>
      document.operationRequestCaseLean config operation (part != .complete)
  let responseHelpers :=
    String.join <| document.operations.flatMap fun operation =>
      operation.responses.filterMap fun response =>
        response.schemaName.map fun schemaName =>
          document.responseBodyHelperLean config operation response
            schemaName
  let responseCases :=
    String.join <| schemas.map openApiHttpServerResponseJsonCaseLean
  let credentialPresentationCases :=
    String.join <| document.operations.map fun operation =>
      if document.operationAcceptsBearer operation ||
          document.operationAcceptsCookie operation ||
          document.operationAcceptsBasic operation then
        "  | " ++ openApiServerOperationPattern operation.operationId ++
          ", headers => " ++
          document.operationCredentialPresentationExpr operation ++ "\n"
      else
        "  | " ++ openApiServerOperationPattern operation.operationId ++
          ", _ => .absent\n"
  let requiredHeaders :=
    document.operations.flatMap fun operation =>
      operation.responses.flatMap fun response =>
        response.headers.filterMap fun header =>
          if header.required then
            some (operation.operationId, response.statusText, header.name)
          else
            none
  let requiredHeaderKeys :=
    requiredHeaders.foldl
      (fun keys header =>
        let key := (header.1, header.2.1)
        if keys.contains key then keys else keys ++ [key])
      []
  let requiredHeaderCases :=
    String.join <| requiredHeaderKeys.map fun key =>
      let names :=
        requiredHeaders.filterMap fun header =>
          if header.1 == key.fst && header.2.1 == key.snd then
            some (leanStringLiteral header.2.2)
          else
            none
      "  | " ++ openApiServerOperationPattern key.fst ++
        ", " ++ key.snd ++ " => [" ++
          String.intercalate ", " names ++ "]\n"
  let declaredHeaderKeys :=
    document.operations.flatMap fun operation =>
      operation.responses.filterMap fun response =>
        if response.headers.isEmpty then
          none
        else
          some (operation.operationId, response.statusText, response.headers)
  let declaredHeaderCases :=
    String.join <| declaredHeaderKeys.map fun entry =>
      let rules := entry.2.2.map fun header =>
        "(.mk " ++ leanStringLiteral header.name.toLower ++ ", " ++
          (if header.required then "true" else "false") ++ ")"
      "  | " ++ openApiServerOperationPattern entry.1 ++
        ", " ++ entry.2.1 ++ " => [" ++
          String.intercalate ", " rules ++ "]\n"
  let requiredBodyCases :=
    String.join <| document.operations.flatMap fun operation =>
      operation.responses.filterMap fun response =>
        response.schemaName.map fun _ =>
          "  | " ++ openApiServerOperationPattern operation.operationId ++
            ", " ++ response.statusText ++ " => true\n"
  let allowedStatusCases :=
    String.join <| document.operations.flatMap fun operation =>
      operation.responses.map fun response =>
        "  | " ++ openApiServerOperationPattern operation.operationId ++
          ", " ++ response.statusText ++ " => true\n"
  let securitySupport :=
    match config.security?, cookieName? with
    | some security, some cookieName =>
        let common :=
          "def credentialCookieName : String := " ++
          leanStringLiteral cookieName ++ "\n\n" ++
          "def credentialCookieOptions : PddHttpProfile.Cookie.SetCookieOptions :=\n" ++
          "  " ++ security.credentialCookieOptionsExpr ++ "\n\n"
        common ++
          "def credentialPresentationFromHeaders :\n" ++
          "    Operation -> Std.Http.Headers -> PddHttpProfile.Credential.Presentation\n" ++
          credentialPresentationCases ++
          "  | _, _ => .absent\n\n"
    | _, _ => ""
  let requestEnrichmentSupport :=
    "def enrichApplicationRequest\n" ++
    "    (operation : Operation)\n" ++
    "    (request : Std.Http.Request String)\n" ++
    "    (applicationRequest : " ++ config.applicationRequestType ++ ") : " ++
      config.applicationRequestType ++ " :=\n" ++
    match config.security?.bind (·.requestBodyWithPresentationExpr) with
    | none =>
        "  applicationRequest\n\n"
    | some enrich =>
        "  (" ++ enrich ++ ")\n" ++
        "    applicationRequest\n" ++
        "    (credentialPresentationFromHeaders operation request.line.headers)\n\n"
  let credentialCookieValueFromReleaseExpr :=
    match config.security? with
    | some security =>
        security.credentialCookieValueFromReleaseExpr.getD "fun _ => none"
    | none => "fun _ => none"
  let credentialCookieSupport :=
    if cookieResponses.isEmpty then "" else
      "def credentialCookieHeaders : Operation -> Nat -> Option String ->\n" ++
      "    Except String (List (Std.Http.Header.Name × Std.Http.Header.Value))\n" ++
      String.join (cookieResponses.map fun (operationId, status, action) =>
        "  | " ++ openApiServerOperationPattern operationId ++ ", " ++ toString status ++
        match action with
        | .issue => ", some value => do\n" ++
            "    return [← PddHttpProfile.Cookie.setCookieHeader credentialCookieName value credentialCookieOptions]\n"
        | .clear => ", _ => do\n" ++
            "    return [← PddHttpProfile.Cookie.clearCookieHeader credentialCookieName credentialCookieOptions]\n") ++
      "  | _, _, _ => pure []\n\n"
  let credentialCookieHeadersBinding :=
    if cookieResponses.isEmpty then "  let headers := result.headers\n" else
      "  let cookieHeaders ← credentialCookieHeaders operation statusCode result.credentialCookieValue\n" ++
      "  let headers := result.headers ++ cookieHeaders\n"
  let issuedHeaderBinding := if issuedHeaders.isEmpty then "" else
    "  let headers ← match operation, statusCode, result.credentialHeaderValue with\n" ++
    String.join (issuedHeaders.map fun (operationId, status, name) =>
      "    | " ++ openApiServerOperationPattern operationId ++ ", " ++ toString status ++
        ", some value => do\n      pure (headers ++ [← PddHttpProfile.Json.namedHeader (.mk " ++
        leanStringLiteral name.toLower ++ ") value])\n") ++
    "    | _, _, _ => pure headers\n"
  let common :=
    routeDefinitions ++
    "abbrev Operation := Option " ++ config.endpointIdType ++ "\n\n" ++
    securitySupport ++
    "abbrev RuntimeResult :=\n" ++
    "  PddHttpProfile.Server.ResponseEnvelope " ++
      config.httpResponseType ++ "\n\n"
  let runtimeTypes :=
    "abbrev RuntimeProgram (Effect : Type → Type := " ++ config.effectType ++ ") :=\n" ++
    "  " ++ config.applicationRequestType ++
      " -> PddCore.EffectProgram Effect\n" ++
    "    (Except String (PddCore.ApplicationResult " ++
      config.domainResponseType ++ " " ++ config.releaseType ++
      "))\n\n" ++
    "structure Runtime where\n" ++
    "  handle : Operation -> " ++ config.httpRequestType ++
      " -> IO (Except " ++ config.runtimeFailureType ++
      " RuntimeResult)\n" ++
    "  failureStatus : " ++ config.endpointIdType ++ " -> " ++
      config.runtimeFailureType ++
      " -> Std.Http.Status\n" ++
    "  failureStatusAllowed : RuntimeFailureResponsePolicy failureStatus\n" ++
    "  unexpectedFailure : String -> " ++
      config.runtimeFailureType ++ "\n" ++
    "  failureMessage : " ++ config.runtimeFailureType ++
      " -> String\n" ++
    "  reportError : String -> IO Unit := IO.eprintln\n\n"
  let resultCodec :=
    "def runtimeResultOfApplicationResult\n" ++
    "    (result : PddCore.ApplicationResult " ++
      config.domainResponseType ++ " " ++ config.releaseType ++ ")\n" ++
    "    : Except String RuntimeResult :=\n" ++
    "  PddHttpProfile.Server.ResponseEnvelope.ofApplicationResult\n" ++
    "    (" ++ config.encodeResponseExpr ++ ")\n" ++
    "    (" ++ credentialCookieValueFromReleaseExpr ++ ")\n" ++
    "    (" ++ config.headersFromReleaseExpr ++ ")\n" ++
    "    result" ++
    ((config.security?.bind (·.credentialHeaderValueFromReleaseExpr)).map
      (fun expr => "\n    (" ++ expr ++ ")") |>.getD "") ++ "\n\n" ++
    "def runtimeResultOfFailureStatus (status : Std.Http.Status) : RuntimeResult :=\n" ++
    "  { response := (" ++ config.failureResponseFromStatusExpr ++
      ") status }\n\n"
  let runtimeConstruction :=
    "def Runtime.ofEffectProgram {Effect : Type → Type}\n" ++
    "    (handler : PddCore.FallibleEffectHandler Effect " ++
      config.runtimeFailureType ++ ")\n" ++
    "    (program : RuntimeProgram Effect)\n" ++
    "    (failureStatus : " ++ config.endpointIdType ++ " -> " ++
      config.runtimeFailureType ++ " -> Std.Http.Status)\n" ++
    "    (failureStatusAllowed : RuntimeFailureResponsePolicy failureStatus)\n" ++
    "    : Runtime :=\n" ++
    "  { failureStatus := failureStatus\n" ++
    "    failureStatusAllowed := failureStatusAllowed\n" ++
    "    unexpectedFailure := " ++
      config.unexpectedFailureFromMessageExpr ++ "\n" ++
    "    failureMessage := " ++ config.runtimeFailureMessageExpr ++ "\n" ++
    "    handle := PddHttpProfile.Server.effectProgramHandler\n" ++
    "      handler program\n" ++
    "      (" ++ (if part == .complete then config.applicationRequestFromHttpRequestExpr
       else "fun _ request => match request.body with | some body => .ok body | none => .error \"routed HTTP request has no application request\"") ++ ")\n" ++
    "      { response := " ++ config.routeNotFoundResponseExpr ++ " }\n" ++
    "      (" ++ config.applicationFailureFromMessageExpr ++ ")\n" ++
    "      runtimeResultOfApplicationResult }\n\n" ++
    "def Runtime.requestRuntime\n" ++
    "    (runtime : Runtime) :\n" ++
    "    PddHttpProfile.Server.RequestRuntime Operation " ++
      config.httpRequestType ++ " " ++ config.runtimeFailureType ++
      " RuntimeResult :=\n" ++
    "  { handle := runtime.handle\n" ++
    "    unexpectedFailure := runtime.unexpectedFailure\n" ++
    "    failureMessage := runtime.failureMessage\n" ++
    "    reportError := runtime.reportError }\n\n"
  let codecs :=
    "def operationOf (method : Std.Http.Method) (target : Std.Http.RequestTarget) : Operation :=\n" ++
    "  match decodeHttpPath target with\n" ++
    "  | none => none\n" ++
    "  | some path => route method path\n\n" ++
    (if part == .complete then requestEnrichmentSupport else "") ++
    requestHelpers ++
    (if part != .complete then
      "def decodeOperation (operation : Operation) (request : Std.Http.Request String) : Except String " ++
      config.httpRequestType ++ " := do\n" ++
      "  let bodyText := request.body\n  match operation with\n" ++ requestCases ++
      "  | none => pure { line := request.line, body := none }\n\n" ++
      "def httpRequestFromStd (request : Std.Http.Request String) : Except String (Operation × " ++
      config.httpRequestType ++ ") := do\n  let op := operationOf request.line.method request.line.uri\n" ++
      "  return (op, ← decodeOperation op request)\n\n"
    else "def httpRequestFromStd\n" ++
    "    (request : Std.Http.Request String)\n" ++
    "    : Except String (Operation × " ++
      config.httpRequestType ++ ") := do\n" ++
    "  let operation := operationOf request.line.method request.line.uri\n" ++
    "  let bodyText := request.body\n" ++
    "  match operation with\n" ++
    requestCases ++
    "  | none =>\n" ++
    "      pure (operation, { line := request.line, body := " ++
      config.unroutedHttpRequestBodyExpr ++ " })\n\n") ++
    responseHelpers ++
    "def responseBodyPlan\n" ++
    "    (operation : Operation)\n" ++
    "    (status : Std.Http.Status)\n" ++
    "    (response : " ++ config.domainResponseType ++ ")\n" ++
    "    : Except String (Option PddHttpProfile.Json.ResponseBody) :=\n" ++
    "  match operation with\n" ++
    responseCases ++
    "  | _ => pure none\n\n" ++
    credentialCookieSupport ++
    "def requiredResponseHeaderNames : Operation -> Nat -> List String\n" ++
    requiredHeaderCases ++
    "  | _, _ => []\n\n" ++
    "def declaredResponseHeaderRules : Operation -> Nat -> List (Std.Http.Header.Name × Bool)\n" ++
    declaredHeaderCases ++
    "  | _, _ => []\n\n" ++
    "def responseBodyRequired : Operation -> Nat -> Bool\n" ++
    requiredBodyCases ++
    "  | _, _ => false\n\n" ++
    "def responseStatusAllowed : Operation -> Nat -> Bool\n" ++
    allowedStatusCases ++
    "  | _, _ => false\n\n" ++
    "def responseHeadersValid\n" ++
    "    (operation : Operation)\n" ++
    "    (statusCode : Nat)\n" ++
    "    (headers : List (Std.Http.Header.Name × Std.Http.Header.Value)) : Bool :=\n" ++
    "  (declaredResponseHeaderRules operation statusCode).all fun rule =>\n" ++
    "    let count := (headers.filter fun header => header.fst == rule.fst).length\n" ++
    "    if rule.snd then count == 1 else count <= 1\n\n" ++
    "def responseHeaders\n" ++
    "    (operation : Operation)\n" ++
    "    (result : RuntimeResult)\n" ++
    "    : Except String (List (Std.Http.Header.Name × Std.Http.Header.Value)) := do\n" ++
    "  let statusCode := result.response.line.status.toCode.toNat\n" ++
    credentialCookieHeadersBinding ++ issuedHeaderBinding ++
    "  match operation with\n" ++
    "  | some _ =>\n" ++
    "      unless responseStatusAllowed operation statusCode do\n" ++
    "        throw \"runtime response status is not declared by OpenAPI\"\n" ++
    "  | none => pure ()\n" ++
    "  unless responseHeadersValid operation statusCode headers do\n" ++
    "    throw \"runtime response is missing an OpenAPI-required header\"\n" ++
    "  pure headers\n\n" ++
    "def toResponsePlan (operation : Operation) (result : RuntimeResult)\n" ++
    "    : Except String PddHttpProfile.Json.ResponsePlan :=\n" ++
    "  let response := result.response\n" ++
    "  let status := response.line.status\n" ++
    "  let statusCode := status.toCode.toNat\n" ++
    "  let bodyPlan :=\n" ++
    "    match response.body with\n" ++
    "    | none => pure none\n" ++
    "    | some body =>\n" ++
    "        if statusCode = 204 then pure none\n" ++
    "        else responseBodyPlan operation status body\n" ++
    "  PddHttpProfile.Json.ResponsePlan.checked status (responseHeaders operation result) bodyPlan\n" ++
    "    (responseBodyRequired operation statusCode)\n\n" ++
    "def encodeHttpResponse (operation : Operation) (result : PddCore.ApplicationResult " ++
      config.domainResponseType ++ " " ++ config.releaseType ++ ")\n" ++
    "    : Except String (Std.Http.Response ByteArray) := do\n" ++
    "  let envelope ← runtimeResultOfApplicationResult result\n" ++
    "  let plan ← toResponsePlan operation envelope\n" ++
    "  plan.toHttpResponse\n\n"
  let handler :=
    "def respondToFailure\n" ++
    "    (runtime : Runtime)\n" ++
    "    (operation : Operation)\n" ++
    "    (failure : " ++ config.runtimeFailureType ++ ")\n" ++
    "    : Except String PddHttpProfile.Json.ResponsePlan :=\n" ++
    "  match operation with\n" ++
    "  | some endpoint =>\n" ++
    "      toResponsePlan operation <|\n" ++
    "        runtimeResultOfFailureStatus (runtime.failureStatus endpoint failure)\n" ++
    "  | none =>\n" ++
    "      pure <| PddHttpProfile.Json.errorResponsePlan\n" ++
    "        Std.Http.Status.internalServerError \"internal server error\"\n\n" ++
    "def requestBoundary\n" ++
    "    (runtime : Runtime) :\n" ++
    "    PddHttpProfile.Server.RequestBoundary Operation " ++
      config.httpRequestType ++ " " ++ config.runtimeFailureType ++
      " RuntimeResult :=\n" ++
    "  { decode := httpRequestFromStd\n" ++
    "    respond := toResponsePlan\n" ++
    "    respondFailure := respondToFailure runtime }\n\n" ++
    "theorem rejectionOwned (runtime : Runtime) (raw : Std.Http.Request String)\n" ++
    "    (rejected : PddHttpProfile.Server.RejectsBadRequest httpRequestFromStd raw) :\n" ++
    "    ∃ plan reply, PddHttpProfile.Server.classifyRequest (requestBoundary runtime).decode\n" ++
    "        (requestBoundary runtime).respondBadRequest raw = .error plan ∧\n" ++
    "      plan.toHttpResponse = .ok reply ∧ reply.line.status = .badRequest := rejected\n\n" ++
    "def handleRequest (runtime : Runtime)\n" ++
    "    (request : Std.Http.Request Std.Http.Body.Stream)\n" ++
    "    : ContextAsync (Std.Http.Response Std.Http.Body.Any) :=\n" ++
    "  PddHttpProfile.Server.handleRequest\n" ++
    "    runtime.requestRuntime (requestBoundary runtime) request\n\n" ++
    "abbrev TransportCertificate (runtime : Runtime) :=\n" ++
    "  PddHttpProfile.Server.RawServerCertificate\n" ++
    "    runtime.requestRuntime (requestBoundary runtime)\n" ++
    "    httpRequestFromStd toResponsePlan (respondToFailure runtime)\n" ++
    "    (handleRequest runtime)\n\n" ++
    "def transportCertificate (runtime : Runtime) :\n" ++
    "    TransportCertificate runtime :=\n" ++
    "  { decodeOwned := rfl\n" ++
    "    respondOwned := rfl\n" ++
    "    failureResponseOwned := rfl\n" ++
    "    badRequestStatus := by intro message; rfl\n" ++
    "    internalErrorStatus := rfl\n" ++
    "    handlerOwned := rfl }\n\n" ++
    "structure RawHttpAcceptance\n" ++
    "    (programContract : RuntimeProgram -> Prop)\n" ++
    "    (handler : PddCore.FallibleEffectHandler " ++ config.effectType ++
      " " ++ config.runtimeFailureType ++ ")\n" ++
    "    (program : RuntimeProgram)\n" ++
    "    (failureStatus : " ++ config.endpointIdType ++ " -> " ++
      config.runtimeFailureType ++ " -> Std.Http.Status)\n" ++
    "    (failureStatusAllowed : RuntimeFailureResponsePolicy failureStatus) : Prop where\n" ++
    "  transport : TransportCertificate\n" ++
    "    (Runtime.ofEffectProgram handler program failureStatus failureStatusAllowed)\n" ++
    "  programAccepted : programContract program\n" ++
    "  runtimeRefinesProperties : " ++
      config.runtimePropertiesRefinementType ++ "\n" ++
    "  properties : " ++ config.propertiesHoldType.getD
      (config.openApiPropertiesNamespace ++ ".OpenApiPropertiesHold") ++ "\n\n" ++
    "def runServe (runtime : Runtime) (args : List String) : IO UInt32 := do\n" ++
    "  PddHttpProfile.Server.runOnLoopback (handleRequest runtime) args\n\n"
  let schemaTypes := if part == .wire then
      "namespace " ++ config.openApiPropertiesNamespace ++ "\n\n" ++
        renderLeanOpenNamespaces schemaOpenNamespaces ++
        document.wireTypesLean ++ "end " ++ config.openApiPropertiesNamespace ++ "\n\n"
    else ""
  pure <| renderLeanImports imports ++ "\n" ++ schemaTypes ++
    "namespace " ++ config.namespaceName ++ "\n\n" ++
    renderLeanOpenNamespaces config.openNamespaces ++
    "open Lean\nopen Std\nopen Std.Async\nopen Std.Http\n\n" ++
    (if part == .runtime then "" else common ++ resultCodec ++ codecs) ++
    (if part == .wire then document.requestObservationLean config ++ responseObservationLean config document ++
      String.join (document.operations.map (operationResponseViewLean config)) else "") ++
    (if part == .wire then "" else runtimeTypes ++ runtimeConstruction ++ handler) ++
    "end " ++ config.namespaceName ++ "\n"

structure ApplicationRequestExtraField where
  name : String
  typeExpr : String
  defaultExpr : Option String := none
  /-- Empty means every operation. -/
  operationIds : List String := []
  /-- Empty means every response status of the selected operations. -/
  statusCodes : List Nat := []

/-- Reviewed normalization applied after OpenAPI fields have been collected. -/
structure ApplicationRequestFieldOverride where
  name : String
  included : Bool := true
  typeExpr : Option String := none
  defaultExpr : Option String := none
  /-- Use the operation's OpenAPI default when present. Fields with the same
      name in a schema without a default retain their optionality. -/
  useSchemaDefault : Bool := false
  /-- Expose the codec's constraints on a supplied scalar, even if normalization
  removes the field from the domain request. Supports strings and integers
  with their standard Lean representations. -/
  emitValueValidator : Bool := false

/-- A derived payload field can be selected by facts already declared in OpenAPI. -/
inductive RequestFieldCondition where
  | always
  | acceptsCredential
  | hasBodyField (name : String)

structure ApplicationRequestField extends ApplicationRequestExtraField where
  condition : RequestFieldCondition := .always
  /-- Generate a total field projection, using the default on operations without it. -/
  getterName : Option String := none
  /-- Generate a field update that preserves operations without this field. -/
  mapperName : Option String := none
  /-- Initialize this derived field from the decoded HTTP body. The callback
  receives the schema's field names and can reference the generated requestBody. -/
  fromHttpBody : Option (List String -> String) := none
  /-- Initialize only this additional field from the operation's HTTP credential.
      The callback has type `Credential.Presentation → FieldType`. -/
  fromHttpCredential : Option String := none
  fromRequestHead : Bool := false

structure ApplicationRequestRenderConfig where
  imports : List String
  namespaceName : String
  requestTypeName : String := "InvocationRequest"
  extraFields : List ApplicationRequestField := []
  fieldOverrides : List ApplicationRequestFieldOverride := []
  endpointIdType : Option String := none
  endpointProjectionName : String := "endpoint"
  requestDeriving : String := "deriving Repr"
  declarations : List String := []
  authenticationPredicate : Option String := none

/-- Project between two payload types generated from the same OpenAPI operations.
    Same-name fields pass through unless an explicit conversion is supplied. -/
structure ApplicationRequestProjection where
  name : String
  target : ApplicationRequestRenderConfig
  fieldExpr : (bodyFields : List String) -> (targetField : String) -> Option String := fun _ _ => none

private def mergeGeneratedField
    (sourceName : String)
    (area : String)
    (fields : List OpenApiGeneratedField)
    (field : OpenApiGeneratedField)
    (emitValidator : Bool) :
    Except String (List OpenApiGeneratedField) :=
  match fields.find? fun existing => existing.leanName == field.leanName with
  | none => pure (fields ++ [field])
  | some existing =>
      if existing.sourceName == field.sourceName &&
          existing.typeExpr == field.typeExpr &&
          existing.defaultExpr == field.defaultExpr &&
          existing.domainDefault == field.domainDefault &&
          (!emitValidator || existing.constraints == field.constraints) then
        pure fields
      else
        failure sourceName area
          s!"maps incompatible OpenAPI fields to `{field.leanName}`"

private structure ApplicationPayloadField where
  name : String
  typeExpr : String
  defaultExpr : Option String
  unwrapped : Bool := false

private structure ApplicationOperationPayload where
  operation : Operation
  fields : List ApplicationPayloadField
  wireFields : List OpenApiGeneratedField

private def applicationPayloadTypeName
    (rootType operationId : String) : String :=
  capitalizeAscii (sanitizeOpenApiName operationId) ++ rootType ++ "Payload"

private def ApplicationRequestExtraField.appliesToOperation
    (field : ApplicationRequestExtraField)
    (operationId : String) : Bool :=
  field.operationIds.isEmpty || field.operationIds.contains operationId

private def Document.bodyFieldNames (document : Document) (operation : Operation) : List String :=
  (operation.requestSchemaName.bind document.componentSchema?).map
    (fun schema => (document.objectFields schema).map (·.leanName)) |>.getD []

private def ApplicationRequestField.selected (field : ApplicationRequestField)
    (operation : Operation) (bodyFields : List String) : Bool :=
  field.appliesToOperation operation.operationId &&
    match field.condition with
    | .always => true
    | .acceptsCredential => operation.security.any fun requirement => !requirement.schemes.isEmpty
    | .hasBodyField name => bodyFields.contains name

def ApplicationRequestRenderConfig.bodyAssignments (config : ApplicationRequestRenderConfig)
    (document : Document) : List OpenApiRequestBodyDerivedAssignment :=
  document.operations.flatMap fun operation =>
    let bodyFields := document.bodyFieldNames operation
    config.extraFields.flatMap fun field =>
      if !field.selected operation bodyFields then [] else
        (field.fromHttpBody.map fun render =>
          { operationId := operation.operationId, targetFieldName := field.name, valueExpr := render bodyFields }).toList ++
        (field.fromHttpCredential.map fun render =>
          { operationId := operation.operationId, targetFieldName := field.name, fromCredential := true,
            valueExpr := "(" ++ render ++ ") (credentialPresentationFromHeaders operation request.line.headers)" }).toList ++
        (if field.fromRequestHead then
          [{ operationId := operation.operationId, targetFieldName := field.name,
             fromRequestHead := true, valueExpr := "request.line" }]
         else [])

private def applicationGeneratedPayloadField?
    (config : ApplicationRequestRenderConfig)
    (operation : Operation)
    (field : OpenApiGeneratedField) : Option ApplicationPayloadField :=
  match config.fieldOverrides.find? fun entry => entry.name == field.leanName with
  | some override =>
      if override.included then
        let unwrapped := field.domainDefault.isSome
        let declaredDefault := field.domainDefault.map fun _ =>
          config.namespaceName ++ "." ++ applicationPayloadTypeName config.requestTypeName operation.operationId ++
            "." ++ field.leanName ++ "Default"
        some
          { name := field.leanName
            typeExpr := override.typeExpr.getD (if unwrapped then field.baseType else field.typeExpr)
            unwrapped
            defaultExpr := declaredDefault.orElse fun _ => override.defaultExpr.orElse fun _ => field.defaultExpr }
      else
        none
  | none =>
      some
        { name := field.leanName
          typeExpr := field.typeExpr
          defaultExpr := field.defaultExpr }

private def applicationExtraPayloadField
    (field : ApplicationRequestExtraField) : ApplicationPayloadField :=
  { name := field.name
    typeExpr := field.typeExpr
    defaultExpr := field.defaultExpr }

private def yamlScalar? (value : OpenApiYaml) : Option L4YAML.Schema.YamlType := do
  let .scalar scalar := value | none
  if scalar.tag.isNone && scalar.style != .plain then return .str scalar.content
  return L4YAML.Schema.resolveScalar scalar.content scalar.tag

/-- Only convert actual wire literals whose Lean representation the profile knows. -/
private partial def Document.domainDefaultExpr? (document : Document)
    (schema : Schema) (value : OpenApiYaml) : Option String := do
  match schema with
  | .string values none lo hi _ =>
    let .str s ← yamlScalar? value | none
    guard ((values.isEmpty || values.contains s) &&
      lo.all (fun n => n ≤ s.length) && hi.all (fun n => s.length ≤ n))
    return leanStringLiteral s
  | .boolean none _ =>
    let .bool b ← yamlScalar? value | none
    return toString b
  | .integer ty lo hi _ =>
    let .int n ← yamlScalar? value | none
    guard ((ty == "Int" || (ty == "Nat" && n ≥ 0)) && lo.all (· ≤ n) && hi.all (n ≤ ·))
    return toString n
  | .array items none lo hi _ =>
    let xs ← L4YAML.YamlValue.asArray? value
    guard (lo.all (· ≤ xs.size) && hi.all (xs.size ≤ ·))
    let values ← xs.toList.mapM (document.domainDefaultExpr? items)
    return "[" ++ String.intercalate ", " values ++ "]"
  | .reference component none _ =>
    let some (.string enumValues _ _ _ _) := document.componentSchema? component | none
    let .str name ← yamlScalar? value | none
    guard (enumValues.contains name)
    return "." ++ sanitizeLeanIdentifier "case" name
  | _ => none

private def collectOperationRequestFields
    (sourceName : String)
    (config : ApplicationRequestRenderConfig)
    (document : Document)
    (operation : Operation) :
    Except String (List OpenApiGeneratedField) := do
  let merge := fun fields fieldName fieldSchema required => do
    let field := document.generatedField "field" fieldName fieldSchema required
    let emit := config.fieldOverrides.any fun entry =>
      entry.name == field.leanName && entry.emitValueValidator
    if emit then
      match fieldSchema with
      | .string _ none .. | .integer "Int" .. | .integer "Nat" .. => pure ()
      | _ =>
          failure sourceName operation.operationId
            s!"value validator for `{fieldName}` requires a standard string or integer field"
    let mut domainDefault := none
    if config.fieldOverrides.any (fun o => o.name == field.leanName && o.useSchemaDefault) then
      if fieldSchema.defaults.wireExpr.isSome then
        failure sourceName operation.operationId s!"field '{fieldName}' cannot combine domain normalization with x-pdd.defaultExpr"
      if field.presence == .optional then
        if let some literal := fieldSchema.defaults.annotation then
          let some expr := document.domainDefaultExpr? fieldSchema literal
            | failure sourceName operation.operationId s!"field '{fieldName}' has an invalid or unsupported domain default"
          domainDefault := some expr
    mergeGeneratedField sourceName operation.operationId fields { field with domainDefault } emit
  let mut fields := []
  match operation.requestSchemaName with
  | none => pure ()
  | some schemaName =>
      let schema ←
        match document.componentSchema? schemaName with
        | some schema => pure schema
        | none =>
            failure sourceName ("components.schemas." ++ schemaName) "is missing"
      match schema with
      | .object objectFields required _ _ _ =>
          for (fieldName, fieldSchema) in objectFields do
            fields ← merge fields fieldName fieldSchema (required.contains fieldName)
      | _ =>
          failure sourceName ("components.schemas." ++ schemaName)
            "must be a generated object to populate an operation request"
  for parameter in operation.parameters do
    fields ← merge fields parameter.sourceName parameter.schema parameter.required
  pure fields

private def applicationOperationPayloads
    (sourceName : String)
    (config : ApplicationRequestRenderConfig)
    (document : Document) :
    Except String (List ApplicationOperationPayload) := do
  document.operations.mapM fun operation => do
    let generated ← collectOperationRequestFields sourceName config document operation
    let automatic := generated.filterMap <| applicationGeneratedPayloadField? config operation
    let bodyFields := document.bodyFieldNames operation
    let extras := config.extraFields.filterMap fun field =>
      if field.selected operation bodyFields then
        some (applicationExtraPayloadField field.toApplicationRequestExtraField)
      else
        none
    match PddCore.duplicateStrings ((automatic ++ extras).map (·.name)) with
    | duplicate :: _ =>
        failure sourceName operation.operationId
          s!"contains duplicate application request field `{duplicate}`"
    | [] => pure { operation := operation, fields := automatic ++ extras, wireFields := generated }

/-- Operations whose generated request constructor takes no payload argument. -/
def ApplicationRequestRenderConfig.nullaryOperations
    (config : ApplicationRequestRenderConfig) (sourceName : String) (document : Document) :
    Except String (List String) := do
  let payloads ← applicationOperationPayloads sourceName config document
  return payloads.filterMap fun payload =>
    if payload.fields.isEmpty then some payload.operation.operationId else none

def OperationContractRenderConfig.propertyNames (config : OperationContractRenderConfig)
    (op : Operation) : List String :=
  if config.replyConstructor?.isNone then [] else
    (wireProperties op).map fun (_, _, id) => op.specName.getD "" ++ "." ++ sanitizeOpenApiName id

/-- A response property sees the same response head as the operation and
    the schema selected by its status. The branch test uses the constructor,
    whose endpoint and status are checked before invoking the operation. -/
private def Document.replyPropertyLean (doc : Document) (op : Operation) (ns : String)
    (reserved : List String) (ctor : String → Nat → String) (response? : Option Response) (property : Property) :
    Except String String := do
  let ctx := mergeOpenApiContext (mergeOpenApiContext doc.globalContext op.context) property.context
  let aliases := ["httpReq", "httpResp", "requestBody", "requestParams", "response", "responseBody"]
  let params := (doc.parameterFields op).map (·.leanName)
  if let duplicate :: _ := PddCore.duplicateStrings
      (reserved.eraseDups ++ aliases ++ params ++ ctx.binders.map (·.name)) then
    throw s!"{op.operationId}.{property.id}: ambiguous OpenAPI theorem binder {duplicate}"
  let locals := "let httpReq := req\nlet requestBody := req.body\nlet response := res.body\n" ++
    (if op.parameters.isEmpty then "" else
      "let requestParams : " ++ ns ++ "." ++ operationRequestParamsTypeName op.operationId ++ " := " ++
        openApiBindingLiteral "payload" (doc.parameterFields op) ++ "\n")
  let claim := "let httpResp := res\n" ++
    (if ctx.binders.isEmpty then "" else "∀ " ++ renderOpenApiBinders ctx.binders ++ ",\n") ++
    renderOpenApiAssumptions (op.specName.getD "") ctx.assumptions ++ "(" ++ property.statement ++ ")"
  let some r := response? | return locals ++ claim
  if r.failureCondition.isSome then
    throw s!"{op.operationId}.{property.id}: transport failures have no application reply"
  let (arg, body) := if r.schemaName.isSome then (" responseBody", "responseBody") else ("", "()")
  let branch := "let res := { res with body := " ++ body ++ " }\n" ++ claim
  return locals ++ "match res.body with\n| ." ++ ctor op.operationId r.statusCode ++ arg ++ " =>\n" ++
    indentLeanText "  " branch ++
    (if doc.operations.any fun other => other.responses.any fun status =>
      status.failureCondition.isNone && (other.operationId != op.operationId || status.statusCode != r.statusCode)
     then "\n| _ => True" else "")

def operationContractsLean
    (sourceName : String)
    (config : OperationContractRenderConfig)
    (request : ApplicationRequestRenderConfig)
    (document : Document) :
    Except String String := do
  let requestType := request.namespaceName ++ "." ++ request.requestTypeName
  let unmatched := if document.operations.length > 1 then "\n  | _ => False" else ""
  let payloads ← applicationOperationPayloads sourceName request document
  let definitions ← payloads.mapM fun shape => do
    let operation := shape.operation
    match operation.specName, operation.specStatement with
    | some name, some statement =>
        let constructor := leanEndpointConstructorName operation.operationId
        let payload := request.namespaceName ++ "." ++
          applicationPayloadTypeName request.requestTypeName operation.operationId
        let signature := fun arg type =>
          renderOpenApiBinders ({ name := arg, typeExpr := type } :: config.binders)
        let localName := if config.httpBodyNamespace.isSome then "payload" else "req"
        let payloadSignature := if shape.fields.isEmpty then renderOpenApiBinders config.binders
          else signature localName payload
        let payloadArg := if shape.fields.isEmpty then "" else " payload"
        let reqArg := if shape.fields.isEmpty then "" else " " ++ localName
        let arguments := String.join (config.binders.map fun binder => " " ++ binder.name)
        let reserved := ["req", "request", localName] ++ config.binders.map (·.name) ++
          (if (config.credentialLocals operation localName).isEmpty then [] else ["credential"]) ++
          (if config.httpBodyNamespace.isSome then ["out"] else [])
        let httpLocals := match config.httpBodyNamespace with
          | none => ""
          | some ns =>
            let (bodyType, body) := match operation.requestSchemaName with
              | none => ("Unit", "()")
              | some schema =>
                (ns ++ "." ++ operationRequestBodyTypeName operation.operationId,
                  document.wireRequestBodyLiteral schema localName)
            "  let req : Std.Http.Request " ++ bodyType ++
              " := { line := payload.pddRequestHead, body := " ++ body ++ " }\n" ++
              "  let out := res.line.status\n"
        let parameters := operation.parameters.filterMap fun parameter => do
          let field := document.generatedField "field" parameter.sourceName
            parameter.schema parameter.required
          guard (!reserved.contains field.leanName && shape.fields.any (·.name == field.leanName))
          return "  let " ++ field.leanName ++ " := " ++ localName ++ "." ++ field.leanName ++ "\n"
        let locals :=
          "  let request := " ++ requestType ++ "." ++ constructor ++ reqArg ++ "\n" ++ String.join parameters ++
          httpLocals ++ config.credentialLocals operation localName
        let define := fun id claim =>
          "def " ++ id ++ "\n  " ++ payloadSignature ++ " : Prop :=\n" ++ locals ++
            indentLeanText "  " claim ++ "\n\n"
        let properties ← match config.replyConstructor? with
          | none => pure []
          | some ctor => do
            let some ns := config.httpBodyNamespace | throw "typed properties require the HTTP body namespace"
            ((config.propertyNames operation).zip (wireProperties operation)).mapM fun (id, r, p, _) => do
              pure (define id (← document.replyPropertyLean operation ns reserved ctor r p))
        pure <|
          define name statement ++ String.join properties ++
          "def " ++ name ++ ".onRequest\n  " ++ signature "req" requestType ++ " : Prop :=\n" ++
          "  match req with\n  | ." ++ constructor ++ payloadArg ++ " => " ++ name ++
          payloadArg ++ arguments ++ unmatched ++ "\n\n"
    | none, none => pure ""
    | _, _ =>
        failure sourceName operation.operationId
          "has an incomplete operation contract"
  pure <| renderLeanImports config.imports.eraseDups ++ "\n" ++
    renderLeanOpenNamespaces config.openNamespaces ++ "\n" ++ String.join definitions

private def renderFieldValidators
    (config : ApplicationRequestRenderConfig)
    (payload : ApplicationOperationPayload) : String :=
  String.join <| payload.wireFields.filterMap fun field => do
    let override ← config.fieldOverrides.find? (·.name == field.leanName)
    guard override.emitValueValidator
    let name := applicationPayloadTypeName config.requestTypeName payload.operation.operationId ++
      "." ++ field.leanName ++ "Valid"
    let checks := openApiConstraintChecks field "value"
    let (binder, predicate) := match checks with
      | [] => ("_", "true")
      | _ => ("value", String.intercalate " && " (checks.map fun (bad, _) => "!(" ++ bad ++ ")"))
    pure ("def " ++ name ++ " (" ++ binder ++ " : " ++ field.baseType ++ ") : Bool :=\n  " ++
      predicate ++ "\n\n")

private def renderApplicationPayloadField
    (field : ApplicationPayloadField) : String :=
  let defaultText :=
    field.defaultExpr.map (" := " ++ ·) |>.getD ""
  "  " ++ field.name ++ " : " ++ field.typeExpr ++ defaultText ++ "\n"

private def renderApplicationPayload
    (config : ApplicationRequestRenderConfig)
    (payload : ApplicationOperationPayload) : String :=
  if payload.fields.isEmpty then
    ""
  else
    let payloadName := applicationPayloadTypeName config.requestTypeName payload.operation.operationId
    let defaults := payload.wireFields.filterMap fun field => do
      let value ← field.domainDefault
      return "abbrev " ++ payloadName ++ "." ++ field.leanName ++ "Default : " ++
        field.baseType ++ " := " ++ value ++ "\n\n"
    String.join defaults ++ "structure " ++ payloadName ++ " where\n" ++
      String.join (payload.fields.map renderApplicationPayloadField) ++
      config.requestDeriving ++ "\n\n"

private def renderApplicationRequestConstructor
    (config : ApplicationRequestRenderConfig)
    (payload : ApplicationOperationPayload) : String :=
  let constructor := leanEndpointConstructorName payload.operation.operationId
  if payload.fields.isEmpty then
    "  | " ++ constructor ++ "\n"
  else
    "  | " ++ constructor ++ " (payload : " ++
      applicationPayloadTypeName config.requestTypeName
        payload.operation.operationId ++ ")\n"

private def renderApplicationRequestBuilder
    (config : ApplicationRequestRenderConfig)
    (payload : ApplicationOperationPayload) : String :=
  let constructor := leanEndpointConstructorName payload.operation.operationId
  let arguments := String.join <| payload.fields.map fun field =>
    let defaultText :=
      field.defaultExpr.map (" := " ++ ·) |>.getD ""
    "\n    (" ++ field.name ++ " : " ++ field.typeExpr ++ defaultText ++ ")"
  let value :=
    if payload.fields.isEmpty then
      "." ++ constructor
    else
      "." ++ constructor ++ " { " ++
        String.intercalate ", " (payload.fields.map fun field =>
          field.name ++ " := " ++ field.name) ++ " }"
  "def " ++ config.requestTypeName ++ "." ++
    applicationRequestBuilderName payload.operation.operationId ++ arguments ++
    " : " ++ config.requestTypeName ++ " :=\n  " ++ value ++ "\n\n"

private def applicationPayloadIgnoredPattern
    (payload : ApplicationOperationPayload) : String :=
  "." ++ leanEndpointConstructorName payload.operation.operationId ++
    (if payload.fields.isEmpty then "" else " _")

private def renderApplicationEndpointProjection
    (config : ApplicationRequestRenderConfig)
    (payloads : List ApplicationOperationPayload)
    (endpointType : String) : String :=
  "def " ++ config.requestTypeName ++ "." ++ config.endpointProjectionName ++
    " : " ++ config.requestTypeName ++ " -> " ++ endpointType ++ "\n" ++
    String.join (payloads.map fun payload =>
      "  | " ++ applicationPayloadIgnoredPattern payload ++ " => ." ++
        leanEndpointConstructorName payload.operation.operationId ++ "\n") ++ "\n"

private def renderFieldAccessors
    (sourceName : String) (config : ApplicationRequestRenderConfig)
    (payloads : List ApplicationOperationPayload) : Except String String := do
  let mut declarations := ""
  for field in config.extraFields do
    if let some name := field.getterName then
      let some fallback := field.defaultExpr
        | failure sourceName field.name "requires a default value for its total getter"
      declarations := declarations ++
        "def " ++ name ++ " : " ++ config.requestTypeName ++ " -> " ++ field.typeExpr ++ "\n" ++
        String.join (payloads.map fun p =>
          if p.fields.any (·.name == field.name) then
            "  | ." ++ leanEndpointConstructorName p.operation.operationId ++
              " payload => payload." ++ field.name ++ "\n"
          else
            "  | " ++ applicationPayloadIgnoredPattern p ++ " => " ++ fallback ++ "\n") ++ "\n"
    if let some name := field.mapperName then
      declarations := declarations ++ "@[simp] def " ++ name ++
        " (f : (" ++ field.typeExpr ++ ") -> (" ++ field.typeExpr ++ ")) : " ++
        config.requestTypeName ++ " -> " ++ config.requestTypeName ++ "\n" ++
        String.join (payloads.map fun p =>
          let constructor := "." ++ leanEndpointConstructorName p.operation.operationId
          if p.fields.any (·.name == field.name) then
            "  | " ++ constructor ++ " payload => " ++ constructor ++
              " { payload with " ++ field.name ++ " := f payload." ++ field.name ++ " }\n"
          else
            let pattern := constructor ++ (if p.fields.isEmpty then "" else " payload")
            "  | " ++ pattern ++ " => " ++ pattern ++ "\n") ++ "\n"
  return declarations

private def renderRequestProjection
    (sourceName : String) (source : ApplicationRequestRenderConfig)
    (payloads : List ApplicationOperationPayload) (document : Document)
    (projection : ApplicationRequestProjection) : Except String String := do
  let targets ← applicationOperationPayloads sourceName projection.target document
  let mut branches := ""
  for payload in payloads, target in targets do
    let op := payload.operation.operationId
    let constructor := "." ++ leanEndpointConstructorName op
    let fields := payload.fields.map (·.name)
    let bodyFields := document.bodyFieldNames payload.operation
    let assignments ← target.fields.mapM fun field => do
      let value ← match projection.fieldExpr bodyFields field.name with
        | some expr => pure expr
        | none => do
          let some input := payload.fields.find? (·.name == field.name)
            | failure sourceName op s!"request projection needs a source for field '{field.name}'"
          if field.unwrapped && !input.unwrapped then
            let some fallback := field.defaultExpr
              | failure sourceName op s!"request projection needs a default for '{field.name}'"
            pure ("payload." ++ field.name ++ ".getD (" ++ fallback ++ ")")
          else
            pure ("payload." ++ field.name)
      return field.name ++ " := " ++ value
    let result := if assignments.isEmpty then constructor else
      constructor ++ " { " ++ String.intercalate ", " assignments ++ " }"
    branches := branches ++ "  | " ++ constructor ++
      (if fields.isEmpty then "" else " payload") ++ " => " ++ result ++ "\n"
  return "def " ++ projection.name ++ " : " ++ source.requestTypeName ++ " -> " ++
    projection.target.namespaceName ++ "." ++ projection.target.requestTypeName ++ "\n" ++
    branches ++ "\n"

def applicationRequestLean
    (sourceName : String)
    (config : ApplicationRequestRenderConfig)
    (document : Document)
    (projection : Option ApplicationRequestProjection := none) :
    Except String String := do
  let payloads ← applicationOperationPayloads sourceName config document
  let automaticNames := payloads.flatMap fun payload => payload.wireFields.map (·.leanName)
  let overrideNames :=
    config.fieldOverrides.map ApplicationRequestFieldOverride.name
  match PddCore.duplicateStrings overrideNames with
  | duplicate :: _ =>
      failure sourceName "application request overrides"
        s!"contains duplicate field `{duplicate}`"
  | [] => pure ()
  for override in config.fieldOverrides do
    unless automaticNames.contains override.name do
      failure sourceName "application request overrides"
        s!"references unknown generated field `{override.name}`"
    if override.useSchemaDefault && override.defaultExpr.isSome then
      failure sourceName override.name "configures both an OpenAPI schema default and a Lean override"
  let operationIds := document.operations.map Operation.operationId
  for field in config.extraFields do
    for operationId in field.operationIds do
      unless operationIds.contains operationId do
        failure sourceName "application request extra fields"
          s!"references unknown operation `{operationId}`"
    unless field.statusCodes.isEmpty do
      failure sourceName "application request extra fields"
        s!"field `{field.name}` uses response-only statusCodes"
  let endpointProjection :=
    config.endpointIdType.map
      (renderApplicationEndpointProjection config payloads) |>.getD ""
  let accessors ← renderFieldAccessors sourceName config payloads
  let auth := config.authenticationPredicate.map (fun name =>
    "def " ++ name ++ " : " ++ config.requestTypeName ++ " -> Prop\n" ++
      String.join (payloads.map fun p =>
        let required := !p.operation.security.isEmpty && p.operation.security.all fun r => !r.schemes.isEmpty
        "  | " ++ applicationPayloadIgnoredPattern p ++ " => " ++
          (if required then "True\n" else "False\n")) ++ "\n") |>.getD ""
  let projected ← match projection with
    | some value => renderRequestProjection sourceName config payloads document value
    | none => pure ""
  pure <|
    renderLeanImports (List.eraseDups config.imports) ++ "\n" ++
    "namespace " ++ config.namespaceName ++ "\n\n" ++
    String.join (payloads.map (renderApplicationPayload config)) ++
    String.join (payloads.map (renderFieldValidators config)) ++
    "inductive " ++ config.requestTypeName ++ " where\n" ++
    String.join (payloads.map (renderApplicationRequestConstructor config)) ++
    config.requestDeriving ++ "\n\n" ++
    String.join (payloads.map (renderApplicationRequestBuilder config)) ++
    endpointProjection ++ accessors ++ auth ++ projected ++
    String.join (config.declarations.map fun declaration =>
      declaration ++ "\n\n") ++
    "end " ++ config.namespaceName ++ "\n"

structure ApplicationResponseStatusCase where
  statusCode : Nat
  constructorName : String
  httpStatusExpr : String

structure ApplicationResponseRenderConfig where
  imports : List String
  namespaceName : String
  responseTypeName : String := "Response"
  responseStatusTypeName : String := "ResponseStatus"
  responseStatusToHttpStatusName : String := "responseStatusToHttpStatus"
  /-- Emit the endpoint predicate used before an operation to prepare a credential for issuance. -/
  issuesCredentialName? : Option String := none
  /-- Optional naming overrides. Every omitted status is derived from OpenAPI. -/
  statusCases : List ApplicationResponseStatusCase := []
  extraFields : List ApplicationRequestExtraField := []
  endpointIdType : Option String := none
  endpointProjectionName : String := "endpoint"
  responseDeriving : String := "deriving Repr"
  responseStatusDeriving : String := "deriving DecidableEq, Repr, BEq"

private def standardApplicationResponseStatusCase? :
    Nat -> Option (String × String)
  | 100 => some ("continueStatus", ".«continue»")
  | 101 => some ("switchingProtocols", ".switchingProtocols")
  | 102 => some ("processing", ".processing")
  | 103 => some ("earlyHints", ".earlyHints")
  | 200 => some ("ok", ".ok")
  | 201 => some ("created", ".created")
  | 202 => some ("accepted", ".accepted")
  | 203 => some ("nonAuthoritativeInformation", ".nonAuthoritativeInformation")
  | 204 => some ("noContent", ".noContent")
  | 205 => some ("resetContent", ".resetContent")
  | 206 => some ("partialContent", ".partialContent")
  | 207 => some ("multiStatus", ".multiStatus")
  | 208 => some ("alreadyReported", ".alreadyReported")
  | 226 => some ("imUsed", ".imUsed")
  | 300 => some ("multipleChoices", ".multipleChoices")
  | 301 => some ("movedPermanently", ".movedPermanently")
  | 302 => some ("found", ".found")
  | 303 => some ("seeOther", ".seeOther")
  | 304 => some ("notModified", ".notModified")
  | 305 => some ("useProxy", ".useProxy")
  | 306 => some ("unused", ".unused")
  | 307 => some ("temporaryRedirect", ".temporaryRedirect")
  | 308 => some ("permanentRedirect", ".permanentRedirect")
  | 400 => some ("badRequest", ".badRequest")
  | 401 => some ("unauthorized", ".unauthorized")
  | 402 => some ("paymentRequired", ".paymentRequired")
  | 403 => some ("forbidden", ".forbidden")
  | 404 => some ("notFound", ".notFound")
  | 405 => some ("methodNotAllowed", ".methodNotAllowed")
  | 406 => some ("notAcceptable", ".notAcceptable")
  | 407 => some ("proxyAuthenticationRequired", ".proxyAuthenticationRequired")
  | 408 => some ("requestTimeout", ".requestTimeout")
  | 409 => some ("conflict", ".conflict")
  | 410 => some ("gone", ".gone")
  | 411 => some ("lengthRequired", ".lengthRequired")
  | 412 => some ("preconditionFailed", ".preconditionFailed")
  | 413 => some ("payloadTooLarge", ".payloadTooLarge")
  | 414 => some ("uriTooLong", ".uriTooLong")
  | 415 => some ("unsupportedMediaType", ".unsupportedMediaType")
  | 416 => some ("rangeNotSatisfiable", ".rangeNotSatisfiable")
  | 417 => some ("expectationFailed", ".expectationFailed")
  | 418 => some ("imATeapot", ".imATeapot")
  | 421 => some ("misdirectedRequest", ".misdirectedRequest")
  | 422 => some ("unprocessableEntity", ".unprocessableEntity")
  | 423 => some ("locked", ".locked")
  | 424 => some ("failedDependency", ".failedDependency")
  | 425 => some ("tooEarly", ".tooEarly")
  | 426 => some ("upgradeRequired", ".upgradeRequired")
  | 428 => some ("preconditionRequired", ".preconditionRequired")
  | 429 => some ("tooManyRequests", ".tooManyRequests")
  | 431 => some ("requestHeaderFieldsTooLarge", ".requestHeaderFieldsTooLarge")
  | 451 => some ("unavailableForLegalReasons", ".unavailableForLegalReasons")
  | 500 => some ("internalServerError", ".internalServerError")
  | 501 => some ("notImplemented", ".notImplemented")
  | 502 => some ("badGateway", ".badGateway")
  | 503 => some ("serviceUnavailable", ".serviceUnavailable")
  | 504 => some ("gatewayTimeout", ".gatewayTimeout")
  | 505 => some ("httpVersionNotSupported", ".httpVersionNotSupported")
  | 506 => some ("variantAlsoNegotiates", ".variantAlsoNegotiates")
  | 507 => some ("insufficientStorage", ".insufficientStorage")
  | 508 => some ("loopDetected", ".loopDetected")
  | 510 => some ("notExtended", ".notExtended")
  | 511 => some ("networkAuthenticationRequired", ".networkAuthenticationRequired")
  | _ => none

private def automaticApplicationResponseStatusCase
    (statusCode : Nat) : ApplicationResponseStatusCase :=
  match standardApplicationResponseStatusCase? statusCode with
  | some (constructorName, httpStatusExpr) =>
      { statusCode := statusCode
        constructorName := constructorName
        httpStatusExpr := httpStatusExpr }
  | none =>
      { statusCode := statusCode
        constructorName := "status" ++ toString statusCode
        httpStatusExpr :=
          "(Std.Http.Status.ofCode none (UInt16.ofNat " ++
            toString statusCode ++ ")).getD .internalServerError" }

def automaticApplicationResponseConstructorName
    (operationId : String)
    (statusCode : Nat) : String :=
  leanEndpointConstructorName operationId ++
    capitalizeAscii (automaticApplicationResponseStatusCase statusCode).constructorName

private def renderResponseStatusCase
    (status : ApplicationResponseStatusCase) : String :=
  "  | ." ++ status.constructorName ++ " => " ++ status.httpStatusExpr ++ "\n"

private structure ApplicationResponsePayload where
  operation : Operation
  response : Response
  statusCase : ApplicationResponseStatusCase
  fields : List ApplicationPayloadField

private def applicationResponseConstructorName
    (payload : ApplicationResponsePayload) : String :=
  leanEndpointConstructorName payload.operation.operationId ++
    capitalizeAscii payload.statusCase.constructorName

private def applicationResponsePayloadTypeName
    (config : ApplicationResponseRenderConfig)
    (payload : ApplicationResponsePayload) : String :=
  capitalizeAscii (applicationResponseConstructorName payload) ++
    config.responseTypeName ++ "Payload"

private def ApplicationRequestExtraField.appliesToResponse
    (field : ApplicationRequestExtraField)
    (operationId : String)
    (statusCode : Nat) : Bool :=
  field.appliesToOperation operationId &&
    (field.statusCodes.isEmpty || field.statusCodes.contains statusCode)

private def applicationResponsePayloads
    (sourceName : String)
    (config : ApplicationResponseRenderConfig)
    (document : Document) :
    Except String (List ApplicationResponsePayload) := do
  let mut payloads : List ApplicationResponsePayload := []
  for operation in document.operations do
    for response in operation.responses do
      if response.failureCondition.isSome then
        pure ()
      else
        let statusCase ←
          match config.statusCases.find? fun entry =>
              entry.statusCode == response.statusCode with
          | some entry => pure entry
          | none =>
              failure sourceName "application response statuses"
                s!"does not map OpenAPI status `{response.statusCode}`"
        let mut fields : List ApplicationPayloadField := []
        match response.schemaName with
        | none => pure ()
        | some schemaName =>
            let schema ←
              match document.componentSchema? schemaName with
              | some schema => pure schema
              | none =>
                  failure sourceName
                    ("components.schemas." ++ schemaName) "is missing"
            match schema with
            | .object objectFields required _ _ _ =>
                fields := objectFields.map fun (fieldName, fieldSchema) =>
                  let field := document.generatedField "field" fieldName fieldSchema
                    (required.contains fieldName)
                  { name := field.leanName
                    typeExpr := field.typeExpr
                    defaultExpr := field.defaultExpr }
            | _ =>
                failure sourceName ("components.schemas." ++ schemaName)
                  "must be a generated object to populate an operation response"
        let extras := config.extraFields.filterMap fun field =>
          if field.appliesToResponse operation.operationId response.statusCode then
            some (applicationExtraPayloadField field)
          else
            none
        match PddCore.duplicateStrings ((fields ++ extras).map (·.name)) with
        | duplicate :: _ =>
            failure sourceName
              (operation.operationId ++ ".responses." ++ response.statusText)
              s!"contains duplicate application response field `{duplicate}`"
        | [] =>
            payloads := payloads ++
              [{ operation := operation
                 response := response
                 statusCase := statusCase
                 fields := fields ++ extras }]
  pure payloads

private def renderApplicationResponsePayloadField
    (field : ApplicationPayloadField) : String :=
  let defaultText :=
    field.defaultExpr.map (" := " ++ ·) |>.getD ""
  "  " ++ field.name ++ " : " ++ field.typeExpr ++ defaultText ++ "\n"

private def renderApplicationResponsePayload
    (config : ApplicationResponseRenderConfig)
    (payload : ApplicationResponsePayload) : String :=
  if payload.fields.isEmpty then
    ""
  else
    "structure " ++ applicationResponsePayloadTypeName config payload ++
      " where\n" ++
      String.join (payload.fields.map renderApplicationResponsePayloadField) ++
      config.responseDeriving ++ "\n\n"

private def renderApplicationResponseConstructor
    (config : ApplicationResponseRenderConfig)
    (payload : ApplicationResponsePayload) : String :=
  let constructor := applicationResponseConstructorName payload
  if payload.fields.isEmpty then
    "  | " ++ constructor ++ "\n"
  else
    "  | " ++ constructor ++ " (payload : " ++
      applicationResponsePayloadTypeName config payload ++ ")\n"

private def applicationResponsePayloadPattern
    (payload : ApplicationResponsePayload) : String :=
  "." ++ applicationResponseConstructorName payload ++
    (if payload.fields.isEmpty then "" else " payload")

private def applicationResponsePayloadIgnoredPattern
    (payload : ApplicationResponsePayload) : String :=
  "." ++ applicationResponseConstructorName payload ++
    (if payload.fields.isEmpty then "" else " _")

private def renderApplicationResponseProjectionEquation
    (config : ApplicationResponseRenderConfig)
    (payload : ApplicationResponsePayload)
    (projectionName resultExpr : String) : String :=
  let constructor := applicationResponseConstructorName payload
  let binder :=
    if payload.fields.isEmpty then
      " :\n"
    else
      "\n    (payload : " ++
        applicationResponsePayloadTypeName config payload ++ ") :\n"
  let argument := "(" ++ applicationResponsePayloadPattern payload ++ ")"
  "@[simp] theorem " ++ config.responseTypeName ++ "." ++
    projectionName ++ "_" ++ constructor ++ binder ++
    "    " ++ config.responseTypeName ++ "." ++ projectionName ++ " " ++
      argument ++ " = " ++ resultExpr ++ " := rfl\n\n"

private def renderApplicationResponseStatusProjection
    (config : ApplicationResponseRenderConfig)
    (payloads : List ApplicationResponsePayload) : String :=
  let definition :=
    "def " ++ config.responseTypeName ++ ".status : " ++
    config.responseTypeName ++ " -> " ++ config.responseStatusTypeName ++ "\n" ++
    String.join (payloads.map fun payload =>
      "  | " ++ applicationResponsePayloadIgnoredPattern payload ++ " => ." ++
        payload.statusCase.constructorName ++ "\n") ++ "\n"
  definition ++ String.join (payloads.map fun payload =>
    renderApplicationResponseProjectionEquation config payload "status"
      ("." ++ payload.statusCase.constructorName))

private def renderApplicationResponseEndpointProjection
    (config : ApplicationResponseRenderConfig)
    (payloads : List ApplicationResponsePayload)
    (endpointType : String) : String :=
  let definition :=
    "def " ++ config.responseTypeName ++ "." ++ config.endpointProjectionName ++
    " : " ++ config.responseTypeName ++ " -> " ++ endpointType ++ "\n" ++
    String.join (payloads.map fun payload =>
      "  | " ++ applicationResponsePayloadIgnoredPattern payload ++ " => ." ++
        leanEndpointConstructorName payload.operation.operationId ++ "\n") ++ "\n"
  definition ++ String.join (payloads.map fun payload =>
    renderApplicationResponseProjectionEquation config payload
      config.endpointProjectionName
      ("." ++ leanEndpointConstructorName payload.operation.operationId))

private def renderApplicationStatusOnlyConstructor
    (sourceName : String)
    (config : ApplicationResponseRenderConfig)
    (payloads : List ApplicationResponsePayload)
    (endpointType : String) : Except String String := do
  let operationIds := List.eraseDups <| payloads.map fun payload =>
    payload.operation.operationId
  let mut exactCases : List String := []
  let mut exactLemmas : List String := []
  let mut fallbackCases : List String := []
  for operationId in operationIds do
    let statusOnly := payloads.filter fun payload =>
      payload.operation.operationId == operationId && payload.fields.isEmpty
    let fallback ←
      match statusOnly.head? with
      | some payload => pure payload
      | none =>
          failure sourceName "application response"
            s!"operation `{operationId}` has no status-only response"
    exactCases := exactCases ++ statusOnly.map fun payload =>
      "  | ." ++ leanEndpointConstructorName operationId ++ ", ." ++
        payload.statusCase.constructorName ++ " => ." ++
        applicationResponseConstructorName payload ++ "\n"
    exactLemmas := exactLemmas ++ statusOnly.map fun payload =>
      let endpoint := leanEndpointConstructorName operationId
      let status := payload.statusCase.constructorName
      "@[simp] theorem " ++ config.responseTypeName ++ ".statusOnly_" ++
          endpoint ++ "_" ++ status ++ " :\n" ++
        "    " ++ config.responseTypeName ++ ".statusOnly ." ++ endpoint ++
          " ." ++ status ++ " = ." ++
          applicationResponseConstructorName payload ++ " := rfl\n\n"
    fallbackCases := fallbackCases ++
      ["  | ." ++ leanEndpointConstructorName operationId ++ ", _ => ." ++
        applicationResponseConstructorName fallback ++ "\n"]
  pure <|
    "def " ++ config.responseTypeName ++ ".statusOnly\n" ++
      "    : " ++ endpointType ++ " -> " ++ config.responseStatusTypeName ++
      " -> " ++ config.responseTypeName ++ "\n" ++
      String.join exactCases ++ String.join fallbackCases ++ "\n" ++
      String.join exactLemmas

def applicationResponseLean
    (sourceName : String)
    (config : ApplicationResponseRenderConfig)
    (document : Document) :
    Except String String := do
  let expectedStatusCodes := List.eraseDups <|
    document.operations.flatMap fun operation =>
      operation.responses.filterMap fun response =>
        if response.failureCondition.isSome then none else some response.statusCode
  for statusCode in expectedStatusCodes do
    unless 100 <= statusCode && statusCode <= 599 do
      failure sourceName "application response statuses"
        s!"contains invalid HTTP status `{statusCode}`"
  let configuredStatusCodes :=
    config.statusCases.map ApplicationResponseStatusCase.statusCode
  match PddCore.duplicateStrings (configuredStatusCodes.map toString) with
  | duplicate :: _ =>
      failure sourceName "application response statuses"
        s!"contains duplicate status `{duplicate}`"
  | [] => pure ()
  for statusCode in configuredStatusCodes do
    unless expectedStatusCodes.contains statusCode do
      failure sourceName "application response statuses"
        s!"maps status `{statusCode}` that is not a non-failure OpenAPI response"
  let statusCases := expectedStatusCodes.map fun statusCode =>
    (config.statusCases.find? fun configured =>
      configured.statusCode == statusCode).getD
        (automaticApplicationResponseStatusCase statusCode)
  match PddCore.duplicateStrings
      (statusCases.map ApplicationResponseStatusCase.constructorName) with
  | duplicate :: _ =>
      failure sourceName "application response statuses"
        s!"contains duplicate constructor `{duplicate}`"
  | [] => pure ()
  let config := { config with statusCases := statusCases }
  let payloads ← applicationResponsePayloads sourceName config document
  let operationIds := document.operations.map Operation.operationId
  for field in config.extraFields do
    for operationId in field.operationIds do
      unless operationIds.contains operationId do
        failure sourceName "application response extra fields"
          s!"references unknown operation `{operationId}`"
  let endpointProjection :=
    config.endpointIdType.map
      (renderApplicationResponseEndpointProjection config payloads) |>.getD ""
  let statusOnlyConstructor ←
    match config.endpointIdType with
    | some endpointType =>
        renderApplicationStatusOnlyConstructor sourceName config payloads endpointType
    | none => pure ""
  let issuesCredential ← match config.issuesCredentialName? with
    | none => pure ""
    | some name => do
      let some endpointType := config.endpointIdType
        | failure sourceName "application response" "credential issuance needs an endpoint ID type"
      let cases := document.operations.map fun operation =>
        "  | ." ++ leanEndpointConstructorName operation.operationId ++ " => " ++
          toString (operation.responses.any Response.issuesCredential) ++ "\n"
      pure ("def " ++ name ++ " : " ++ endpointType ++ " -> Bool\n" ++ String.join cases ++ "\n")
  pure <|
    renderLeanImports (List.eraseDups config.imports) ++ "\n" ++
    "namespace " ++ config.namespaceName ++ "\n\n" ++
    "inductive " ++ config.responseStatusTypeName ++ " where\n" ++
    String.join (config.statusCases.map fun status =>
      "  | " ++ status.constructorName ++ "\n") ++
    config.responseStatusDeriving ++ "\n\n" ++
    "def " ++ config.responseStatusToHttpStatusName ++ " :\n" ++
    "    " ++ config.responseStatusTypeName ++ " -> Std.Http.Status\n" ++
    String.join (config.statusCases.map
      renderResponseStatusCase) ++ "\n" ++
    String.join (payloads.map (renderApplicationResponsePayload config)) ++
    "inductive " ++ config.responseTypeName ++ " where\n" ++
    String.join (payloads.map (renderApplicationResponseConstructor config)) ++
    config.responseDeriving ++ "\n\n" ++
    renderApplicationResponseStatusProjection config payloads ++
    endpointProjection ++ statusOnlyConstructor ++ issuesCredential ++
    "end " ++ config.namespaceName ++ "\n"

/-- A result carries the operation, status and exactly the payload of that
    response. Transport failures are handled by the separate failure policy. -/
def Document.typedReplies (doc : Document) : List (Operation × Response × String) :=
  doc.operations.flatMap fun op => op.responses.filterMap fun r => do
    guard r.failureCondition.isNone
    return (op, r, automaticApplicationResponseConstructorName op.operationId r.statusCode)

def Document.replyLean (doc : Document) : String :=
  let entries := doc.typedReplies
  let project := fun (name type : String) (value : Operation → Response → String) =>
    "def Reply." ++ name ++ " : Reply → " ++ type ++ "\n" ++
    String.join (entries.map fun (op, r, ctor) =>
      "  | ." ++ ctor ++ (if r.schemaName.isSome then " _" else "") ++ " => " ++ value op r ++ "\n") ++ "\n"
  "inductive Reply where\n" ++
    String.join (entries.map fun (op, r, ctor) =>
      "  | " ++ ctor ++ (if r.schemaName.isSome then " (body : " ++
        operationResponseStatusBodyTypeName op.operationId r.statusText ++ ")" else "") ++ "\n") ++ "\n" ++
    project "status" "Std.Http.Status" (fun _ r => (automaticApplicationResponseStatusCase r.statusCode).httpStatusExpr) ++
    project "endpoint" "EndpointId" (fun op _ => "." ++ leanEndpointConstructorName op.operationId) ++
    "instance : PddHttp.HasStatus Reply := ⟨Reply.status⟩\n\n" ++
    "def encodeReply (r : Reply) : Std.Http.Response (Option Reply) :=\n" ++
    "  { line := { status := r.status }, body := some r }\n\n" ++
    "def emptyReply (s : Std.Http.Status) : Std.Http.Response (Option Reply) :=\n" ++
    "  { line := { status := s }, body := none }\n\n"

/-- Require the actual bytes to encode the exact value seen by the contract.
    Call the generated serializer directly, independently of runtime routing. -/
def Document.replyWireLean (doc : Document) (ns : String) : String :=
  "namespace " ++ ns ++ "\n" ++
    "def replyBytes : Properties.Reply → Except String ByteArray\n" ++
    String.join (doc.typedReplies.map fun (op, r, ctor) =>
      "  | ." ++ ctor ++ (if r.schemaName.isSome then
        " body => PddHttpProfile.Json.ResponseBody.toBytes <$> HttpServer." ++
        sanitizeOpenApiName op.operationId ++ "Response" ++ r.statusText ++ "Serialize body"
        else " => .ok ByteArray.empty") ++ "\n") ++
    "instance : PddHttp.ResponseView Properties.Reply Properties.Reply where\n" ++
    "  expose := id\n  wire reply bytes := replyBytes reply = .ok bytes\nend " ++ ns ++ "\n"

end PddHttpProfile.OpenApi.Model
