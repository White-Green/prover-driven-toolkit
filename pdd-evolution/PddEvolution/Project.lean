import PddCore.Project
import PddEvolution.Release

namespace PddEvolution

open PddCore

/-- All names and the executable target are supplied by the reviewed project.
    Different updates in one project can choose distinct module leaves and
    trusted namespaces. The contract root imports only the policy. -/
structure ProjectConfig where
  layout : ApplicationModuleLayout
  id : String := "update"
  buildTarget : String
  policyModule : Lean.Name
  policy : Lean.Name
  /-- Reviewed module and predicate providing additional obligations about
      the compiled application. Its dependencies belong to the full gate. -/
  composition? : Option (Lean.Name × Lean.Name) := none
  /-- Reviewed construction of the whole deployment machine for a candidate.
      The type is `policy.Program → PddEvolution.AtomicFamily`. -/
  atomic : Lean.Name × Lean.Name
  candidateModule : Lean.Name
  candidate : Lean.Name
  proofModule : Lean.Name
  certificate : Lean.Name
  trustedNamespace : Lean.Name
  obligationsLeaf : String := "EvolutionObligations"
  bindingLeaf : String := "EvolutionBinding"
  entrypointLeaf : String := "UpdateMain"

def ProjectConfig.contribution (cfg : ProjectConfig) : Contribution :=
  let spec := cfg.policy.toString
  let candidate := cfg.candidate.toString
  let ns := cfg.trustedNamespace.toString
  let obligationsModule := cfg.layout.moduleName cfg.obligationsLeaf
  let bindingModule := cfg.layout.moduleName cfg.bindingLeaf
  let policy : GeneratedModuleConfig :=
    { path := cfg.layout.filePath cfg.obligationsLeaf
      imports := ["PddEvolution.Release", cfg.policyModule.toString]
      namespaceName := some ns
      declarations := [
        ({ name := "UpdateObligations"
           typeExpr := spec ++ ".Program → Prop"
           valueExpr := spec ++ ".Obligations" } : GeneratedDefinitionConfig).source] }
  let committedSpec := match cfg.composition? with
    | none => spec
    | some (_, extra) => spec ++ ".requiring " ++ extra.toString
  let family := cfg.atomic.2.toString
  let binding : GeneratedModuleConfig :=
    { path := cfg.layout.filePath cfg.bindingLeaf
      imports := ([obligationsModule, cfg.candidateModule.toString, cfg.proofModule.toString,
                   cfg.atomic.1.toString] ++
        cfg.composition?.toList.map (fun ref : Lean.Name × Lean.Name => ref.1.toString)).eraseDups
      namespaceName := some ns
      declarations := [
        ({ name := "updateInterface"
           typeExpr := "PddEvolution.UpdateInterface"
           valueExpr := "(" ++ committedSpec ++ ").withAtomic " ++ family } : GeneratedDefinitionConfig).source,
        ({ name := "shippedUpdate"
           typeExpr := "PddEvolution.CheckedUpdate updateInterface"
           valueExpr := "⟨" ++ candidate ++ ", " ++ cfg.certificate.toString ++ "⟩" } :
            GeneratedDefinitionConfig).source,
        ({ name := "shipped_update_satisfies"
           statement := "UpdateObligations " ++ candidate
           proof := if cfg.composition?.isSome then "shippedUpdate.certificate.1.1"
                    else "shippedUpdate.certificate.1" } : GeneratedTheoremConfig).source,
        ({ name := "shipped_update_atomic"
           statement := "(" ++ family ++ " " ++ candidate ++ ").Certified"
           proof := "shippedUpdate.certificate.2" } : GeneratedTheoremConfig).source] }
  { id := cfg.id
    generatedFiles := pure [policy.file, binding.file]
    contractImports := [obligationsModule]
    verifiedImports := [bindingModule]
    auditedDeclarations := [cfg.trustedNamespace ++ `shippedUpdate,
                             cfg.trustedNamespace ++ `shipped_update_satisfies,
                             cfg.trustedNamespace ++ `shipped_update_atomic]
    runtimeTargets := [RuntimeTarget.generated cfg.layout cfg.id cfg.buildTarget cfg.entrypointLeaf
      bindingModule ("PddEvolution.CheckedUpdate.run " ++ ns ++ ".shippedUpdate")
      (description := "execute the checked update with its reviewed interpreter")] }

end PddEvolution
