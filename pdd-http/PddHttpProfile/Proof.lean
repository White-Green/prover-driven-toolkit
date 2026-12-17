import Lean.Elab.Tactic.Unfold
import Lean.Elab.Tactic.Rewrite

namespace PddHttpProfile

open Lean Elab Tactic

/--
Unfolds the constant at the head of the current proposition. Generated
property certificates use this to expose one obligation without naming every
generated declaration in a shared proof script.
-/
elab "pdd_unfold_property" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  match target.getAppFn with
  | .const declaration _ =>
      unfoldTarget declaration
  | _ =>
      throwError "pdd_unfold_property: target is not headed by a declaration"

/--
Unfolds the head declaration of proposition-valued local hypotheses. Equality
and other kernel propositions are left untouched.
-/
elab "pdd_unfold_property_hypotheses" : tactic => withMainContext do
  let env ← getEnv
  let mut candidates := []
  for localDeclaration in ← getLCtx do
    if localDeclaration.isImplementationDetail then continue
    let .const declaration _ := localDeclaration.type.getAppFn | continue
    let some (.defnInfo _) := env.find? declaration | continue
    let owner := (env.getModuleIdxFor? declaration).map
      (fun idx => env.header.moduleNames[idx.toNat]!) |>.getD env.mainModule
    if [`Init, `Std, `Lean].contains owner.getRoot then continue
    if ← Meta.isProp localDeclaration.type then
      candidates := (localDeclaration.userName, declaration) :: candidates
  let mut goal ← getMainGoal
  -- `unfoldLocalDecl` may replace declarations after the selected one.  Resolve
  -- each saved user name again in the context belonging to the current goal.
  for (userName, declaration) in candidates do
    goal ← goal.withContext do
      match (← getLCtx).findFromUserName? userName with
      | none => return goal
      | some current =>
          try
            return ← Meta.unfoldLocalDecl goal current.fvarId declaration
          catch _ =>
            return goal
  replaceMainGoal [goal]

/--
Rewrites the property hypothesis selected by its head declaration. Generated
certificates use this instead of depending on user-chosen binder names.
-/
elab "pdd_rewrite_property_hypothesis " property:ident " using " theoremName:ident : tactic =>
    withMainContext do
  let propertyName ← realizeGlobalConstNoOverload property
  for localDeclaration in ← getLCtx do
    if localDeclaration.isImplementationDetail then
      continue
    match localDeclaration.type.getAppFn with
    | .const declaration _ =>
        if declaration == propertyName then
          rewriteLocalDecl theoremName false localDeclaration.fvarId
          return
    | _ =>
        pure ()
  throwError "pdd_rewrite_property_hypothesis: matching property hypothesis not found"

/--
Succeeds only when the local context contains a hypothesis headed by the
requested property declaration. This selects proof branches for relational
specifications that intentionally have no implementation-equivalence theorem.
-/
elab "pdd_require_property_hypothesis " property:ident : tactic => withMainContext do
  let propertyName ← realizeGlobalConstNoOverload property
  for localDeclaration in ← getLCtx do
    if localDeclaration.isImplementationDetail then
      continue
    match localDeclaration.type.getAppFn with
    | .const declaration _ =>
        if declaration == propertyName then
          return
    | _ =>
        pure ()
  throwError "pdd_require_property_hypothesis: matching property hypothesis not found"

end PddHttpProfile
