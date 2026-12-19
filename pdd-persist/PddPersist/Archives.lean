import Lean.Elab.ConfigEval
import PddCore.ReleasePreparation.References
import PddPersist.ArchiveBinding

namespace PddPersist

/-- A migration cannot supply its own list of predecessors. The elaborator
    checks the lock against the archived manifests, then embeds the resulting
    selection as data so that the proof and executable use identical inputs. -/
structure FrozenSupport (cfg : Config) where
  private mk ::
  support : Support
  Provider : Type u
  loaded : LoadedReleases cfg.state Provider

private def resolveArchives (policy : Compatibility) (root : System.FilePath) : IO Support := do
  let pins ← PddCore.ReleasePreparation.verifiedHistory root
  let asOf ← IO.ofExcept <| pins.getObjValAs? String "asOf"
  let history ← IO.ofExcept <| pins.getObjValAs? (List ReleasePin) "history"
  IO.ofExcept <| policy.resolve asOf history

open Lean Elab ConfigEval
ensure_eval_expr_instance Compatibility
deriving instance Lean.ToExpr for ReleasePin
deriving instance Lean.ToExpr for DataMode
deriving instance Lean.ToExpr for DataSupport
deriving instance Lean.ToExpr for Support

private def reference (owner name : String) : TermElabM Term := do
  let decl := name.toName
  let env ← getEnv
  let some idx := env.getModuleIdxFor? decl
    | throwError "Missing release declaration {name}. Import {owner}."
  unless env.header.moduleNames[idx.toNat]! == owner.toName do
    throwError "Declaration {name} was not imported from {owner}"
  Term.exprToSyntax (mkConst decl)

private def serviceTerm (name : Option PddCore.ReleasePreparation.Entry) : TermElabM Term := do
  match name with
  | none => `(none)
  | some name => `(some (PddPersist.publishService $(← reference name.module name.name)))

private def load (cfg : Term) (binder : Ident) (provider : Term) (args : Array Term) :
    TermElabM Expr := do
  let moduleName := (← getMainModule).toString
  if moduleName.startsWith "ReleaseHistory.Origin_" || (← IO.getEnv "PDD_EXPANSIONS").isSome then
    throwErrorAt cfg "Load archives in a deployment module outside archived history roots"
  let expr ← Term.withSynthesize <|
    Term.elabTermEnsuringType cfg (some (mkConst ``PddPersist.Config))
  let expr ← instantiateMVars expr
  let policy : Compatibility ←
    ConfigEval.evalExpr (mkApp (mkConst ``PddPersist.Config.compatibility) expr)
  let root ← IO.currentDir
  let support ← resolveArchives policy root
  let refs ← PddCore.ReleasePreparation.verifiedArchiveRefs root
  let shipped ← PddCore.ReleasePreparation.verifiedCurrentRefs root
  if moduleName.startsWith "ReleaseHistory.E_" &&
      (moduleName.splitOn ".").take 2 != (shipped.driver.module.splitOn ".").take 2 then
    throwErrorAt cfg "An archived edition cannot load a newer release.lock"
  let driver ← reference shipped.driver.module shipped.driver.name
  let observe ← reference shipped.observe.module shipped.observe.name
  let service ← serviceTerm shipped.service
  let profile ← if shipped.service.isSome then reference "PddToolkit.Deployment" "PddHttp.Rollout.profile"
    else `(PddPersist.standaloneProfile)
  let mut entries := #[]
  for pin in support.history do
    let concurrent := support.concurrent.contains pin
    -- Even when no compatibility is promised the actual predecessor
    -- determines the starting states of the atomic update.
    unless concurrent || support.data.any (·.pin == pin) ||
        support.history.getLast? == some pin do continue
    let some ref := refs.find? (fun r => r.release == pin.release && r.sha256 == pin.sha256)
      | throwErrorAt cfg "Release {pin.release} lacks verified compatibility declarations"
    if concurrent && shipped.service.isSome && !ref.hasService then
      throwErrorAt cfg "Release {pin.release} lacks the archived HTTP service"
    let ns := ref.namespaceName ++ "."
    let epoch ← reference ref.module (ns ++ "epoch")
    if ref.parameters != 0 && ref.parameters != args.size then
      throwErrorAt cfg "Release {pin.release} expects {ref.parameters} epoch arguments. Use PddPersist.load_archives_with."
    let epoch ← if ref.parameters == 0 then pure epoch else `($epoch $args*)
    let svc ← serviceTerm (if ref.hasService then some ⟨ref.module, ns ++ "service"⟩ else none)
    let item ← `(PddPersist.ArchivedRelease.mk $(← Term.exprToSyntax (toExpr pin))
      $epoch $(← reference ref.module (ns ++ "release")) $(← reference ref.module (ns ++ "surface"))
      $(← reference ref.module (ns ++ "observe")) $(← reference ref.module (ns ++ "migrate")) $svc)
    entries := entries.push item
  let frozen ← Term.exprToSyntax (toExpr support)
  let conf ← Term.exprToSyntax expr
  let constructor ← Term.exprToSyntax (← Meta.mkConstWithFreshMVarLevels ``FrozenSupport.mk)
  Term.elabTermEnsuringType (← `($constructor (cfg := $conf) $frozen $provider
    ⟨⟨$driver, _, $observe, $service⟩, (fun ($binder : $provider) => [$entries,*]),
      $profile (PddPersist.Config.state $conf)⟩)) none

/-- Compile in the deployment module outside archived roots. The resulting
    value contains declarations, with no lookup in the deployed binary. -/
elab "PddPersist.load_archives " cfg:term:arg : term => do
  load cfg (mkIdent `_provider) (← `(Unit)) #[]

/-- Parameterized epochs use the very same context as the atomicity proof. -/
elab "PddPersist.load_archives_with " cfg:term:arg " (" id:ident " : " provider:term ") "
    "[" args:term,* "]" : term => do
  load cfg id provider args.getElems

end PddPersist
