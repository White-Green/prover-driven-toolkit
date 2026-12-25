import Lean.Parser.Command

namespace PddHttp

/-- The optional claims become required fields of the application certificate. -/
syntax (name := includeOpenApiSpec) "PddHttp.include_openapi_spec " ident term:max
  (" where" (ppLine "theorem " ident declSig)+)? : command

/-- A reviewed application with intermediate domain types may elaborate
    the same OpenAPI document in dependency order across several modules. -/
syntax (name := includeOpenApiStage) "PddHttp.include_openapi_spec " ident
  " using " ident " [" ident,+ "]" : command

end PddHttp
