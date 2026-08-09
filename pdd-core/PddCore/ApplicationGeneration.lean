import PddCore.Basic

namespace PddCore

def generatedSourceNotice : String :=
  "/- This file is deterministically generated. -/\n"

def renderImports (imports : List String) : String :=
  String.join (imports.map fun moduleName => "import " ++ moduleName ++ "\n")

def indentSource (source : String) (indent : String := "  ") : String :=
  String.intercalate "\n" <| source.splitOn "\n" |>.map fun line =>
    if line.isEmpty then line else indent ++ line

structure GeneratedImportRootConfig where
  path : System.FilePath
  imports : List String

def GeneratedImportRootConfig.source
    (config : GeneratedImportRootConfig) : String :=
  generatedSourceNotice ++ renderImports config.imports

def GeneratedImportRootConfig.file
    (config : GeneratedImportRootConfig) : GeneratedFile :=
  (config.path, config.source)

structure ApplicationImplementationField where
  name : String
  typeExpr : String

structure ApplicationPredicate where
  name : String
  bodyExpr : String
  obligationField : String

/-- A reviewed specification applied to one generated implementation field. -/
structure ApplicationOperationPredicate where
  name : String
  obligationField : String
  specification : String

/--
One operation exposed by the generated application interface. The proposition
it must satisfy remains a typed, reviewed definition outside Generated/.
-/
structure ApplicationOperationContract where
  field : ApplicationImplementationField
  predicates : List ApplicationOperationPredicate

def ApplicationOperationPredicate.toApplicationPredicate
    (fieldName : String)
    (predicate : ApplicationOperationPredicate) : ApplicationPredicate :=
  { name := predicate.name
    obligationField := predicate.obligationField
    bodyExpr := predicate.specification ++ " impl." ++ fieldName }

def ApplicationOperationContract.applicationPredicates
    (contract : ApplicationOperationContract) : List ApplicationPredicate :=
  contract.predicates.map fun predicate =>
    predicate.toApplicationPredicate contract.field.name

structure ApplicationContractRenderConfig where
  path : System.FilePath
  imports : List String
  namespaceName : String
  openNamespaces : List String := []
  implementationName : String := "ApplicationImpl"
  obligationsName : String := "ApplicationObligations"
  implementationFields : List ApplicationImplementationField
  predicates : List ApplicationPredicate

def ApplicationImplementationField.render
    (field : ApplicationImplementationField) : String :=
  "  " ++ field.name ++ " : " ++ field.typeExpr ++ "\n"

def ApplicationPredicate.render
    (predicate : ApplicationPredicate)
    (implementationName : String) : String :=
  "def " ++ predicate.name ++ "\n    (impl : " ++ implementationName ++
    ") : Prop :=\n" ++ indentSource predicate.bodyExpr ++ "\n\n"

def ApplicationPredicate.renderObligation
    (predicate : ApplicationPredicate) : String :=
  "  " ++ predicate.obligationField ++ " : " ++ predicate.name ++ " impl\n"

def ApplicationContractRenderConfig.source
    (config : ApplicationContractRenderConfig) : String :=
  generatedSourceNotice ++ renderImports config.imports ++ "\nnamespace " ++
    config.namespaceName ++ "\n\n" ++
    String.join (config.openNamespaces.map fun namespaceName =>
      "open " ++ namespaceName ++ "\n") ++
    (if config.openNamespaces.isEmpty then "" else "\n") ++
    "structure " ++ config.implementationName ++ " where\n" ++
    String.join (config.implementationFields.map
      ApplicationImplementationField.render) ++ "\n" ++
    String.join (config.predicates.map fun predicate =>
      predicate.render config.implementationName) ++
    "structure " ++ config.obligationsName ++ " (impl : " ++
    config.implementationName ++ ") : Prop where\n" ++
    String.join (config.predicates.map ApplicationPredicate.renderObligation) ++
    "\nend " ++ config.namespaceName ++ "\n"

def ApplicationContractRenderConfig.file
    (config : ApplicationContractRenderConfig) : GeneratedFile :=
  (config.path, config.source)

structure GeneratedModuleConfig where
  path : System.FilePath
  imports : List String
  namespaceName : Option String := none
  openNamespaces : List String := []
  declarations : List String := []

structure GeneratedDefinitionConfig where
  keyword : String := "def"
  name : String
  typeExpr : String
  valueExpr : String

def GeneratedDefinitionConfig.source
    (config : GeneratedDefinitionConfig) : String :=
  config.keyword ++ " " ++ config.name ++ " :\n" ++
    indentSource config.typeExpr ++ " :=\n" ++ indentSource config.valueExpr

structure GeneratedTheoremConfig where
  name : String
  binders : List String := []
  statement : String
  proof : String := "rfl"

def GeneratedTheoremConfig.source
    (config : GeneratedTheoremConfig) : String :=
  "theorem " ++ config.name ++
    String.join (config.binders.map fun binder => "\n    " ++ binder) ++
    " :\n" ++ indentSource config.statement ++
    " :=\n" ++ indentSource config.proof

def GeneratedModuleConfig.source (config : GeneratedModuleConfig) : String :=
  let namespaceStart := config.namespaceName.map ("namespace " ++ · ++ "\n\n") |>.getD ""
  let namespaceEnd := config.namespaceName.map ("\nend " ++ · ++ "\n") |>.getD ""
  generatedSourceNotice ++ renderImports config.imports ++ "\n" ++ namespaceStart ++
    String.join (config.openNamespaces.map fun namespaceName =>
      "open " ++ namespaceName ++ "\n") ++
    (if config.openNamespaces.isEmpty then "" else "\n") ++
    String.intercalate "\n\n" config.declarations ++ namespaceEnd

def GeneratedModuleConfig.file (config : GeneratedModuleConfig) : GeneratedFile :=
  (config.path, config.source)

/-- Conventional locations and module names for one generated application. -/
structure ApplicationModuleLayout where
  rootNamespace : String
  generatedNamespace : String
  generatedDirectory : System.FilePath

def ApplicationModuleLayout.forRoot
    (rootNamespace : String) : ApplicationModuleLayout :=
  { rootNamespace
    generatedNamespace := rootNamespace ++ ".Generated"
    generatedDirectory :=
      System.FilePath.mk (rootNamespace.replace "." "/" ++ "/Generated") }

def ApplicationModuleLayout.moduleName
    (layout : ApplicationModuleLayout) (leaf : String) : String :=
  layout.generatedNamespace ++ "." ++ leaf

def ApplicationModuleLayout.filePath
    (layout : ApplicationModuleLayout) (leaf : String) : System.FilePath :=
  System.FilePath.mk (layout.generatedDirectory.toString ++ "/" ++ leaf ++ ".lean")

structure ApplicationRootRenderConfig where
  layout : ApplicationModuleLayout
  specificationImports : List String
  contractImports : List String := []
  verifiedImports : List String := []

def ApplicationRootRenderConfig.files
    (config : ApplicationRootRenderConfig)
    (additionalSpecifications additionalContracts additionalVerified : List String) :
    List GeneratedFile :=
  let layout := config.layout
  [({ path := layout.filePath "SpecAll"
      imports := config.specificationImports ++ additionalSpecifications } :
      GeneratedImportRootConfig).file,
   ({ path := layout.filePath "Contract"
      imports := [layout.moduleName "SpecAll"] ++
        config.contractImports ++ additionalContracts } :
      GeneratedImportRootConfig).file,
   ({ path := layout.filePath "Verified"
      imports := [layout.moduleName "Contract"] ++
        config.verifiedImports ++ additionalVerified } :
      GeneratedImportRootConfig).file]

/-- Standard application certificate and the selected shipped implementation. -/
structure ApplicationCertificateRenderConfig where
  layout : ApplicationModuleLayout
  proofModule : String
  implementationType : String
  implementationValue : String
  obligationsType : String
  certificateValue : String
  trustedNamespace : String

def ApplicationCertificateRenderConfig.certificateCheck
    (config : ApplicationCertificateRenderConfig) : GeneratedFile :=
  ({ path := config.layout.filePath "CertificateCheck"
     imports := [config.proofModule]
     namespaceName := some config.trustedNamespace
     declarations := [
       ({ name := "root_certificate_has_expected_type"
          statement := config.obligationsType ++ " " ++ config.implementationValue
          proof := config.certificateValue } : GeneratedTheoremConfig).source
     ] } : GeneratedModuleConfig).file

def ApplicationCertificateRenderConfig.runtimeBinding
    (config : ApplicationCertificateRenderConfig) : GeneratedFile :=
  ({ path := config.layout.filePath "RuntimeBinding"
     imports := [config.layout.moduleName "CertificateCheck"]
     namespaceName := some config.trustedNamespace
     declarations := [
       ({ name := "shippedServer"
          typeExpr := config.implementationType
          valueExpr := config.implementationValue } : GeneratedDefinitionConfig).source,
       ({ name := "shipped_server_is_generated"
          statement := "shippedServer = " ++ config.implementationValue } :
          GeneratedTheoremConfig).source,
       ({ name := "shipped_server_satisfies_pdd"
          statement := config.obligationsType ++ " shippedServer"
          proof := "root_certificate_has_expected_type" } :
          GeneratedTheoremConfig).source
     ] } : GeneratedModuleConfig).file

def ApplicationCertificateRenderConfig.files
    (config : ApplicationCertificateRenderConfig) : List GeneratedFile :=
  [config.certificateCheck, config.runtimeBinding]

def ApplicationCertificateRenderConfig.verifiedImports
    (config : ApplicationCertificateRenderConfig) : List String :=
  [config.layout.moduleName "RuntimeBinding"]

def ApplicationCertificateRenderConfig.verifiedDeclarations
    (config : ApplicationCertificateRenderConfig) : List Lean.Name :=
  [nameFromDottedString (config.trustedNamespace ++ ".shipped_server_is_generated"),
   nameFromDottedString (config.trustedNamespace ++ ".shipped_server_satisfies_pdd")]

/-- A generated theorem that exposes one checked certificate under a stable name. -/
structure CertificateBindingRenderConfig where
  path : System.FilePath
  moduleName : String
  imports : List String
  namespaceName : String
  theoremName : String
  statement : String
  certificateValue : String

def CertificateBindingRenderConfig.file
    (config : CertificateBindingRenderConfig) : GeneratedFile :=
  ({ path := config.path
     imports := config.imports
     namespaceName := some config.namespaceName
     declarations := [
       ({ name := config.theoremName
          statement := config.statement
          proof := config.certificateValue } : GeneratedTheoremConfig).source
     ] } : GeneratedModuleConfig).file

def CertificateBindingRenderConfig.verifiedDeclaration
    (config : CertificateBindingRenderConfig) : Lean.Name :=
  nameFromDottedString (config.namespaceName ++ "." ++ config.theoremName)

end PddCore
