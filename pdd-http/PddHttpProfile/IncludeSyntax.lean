import Lean.Parser.Command

namespace PddHttp

/-- The optional claims become required fields of the application certificate. -/
syntax (name := includeOpenApiSpec) "PddHttp.include_openapi_spec " ident term:max
  (" where" (ppLine "theorem " ident declSig)+)? : command

end PddHttp
