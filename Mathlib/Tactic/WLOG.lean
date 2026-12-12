/-
Copyright (c) 2018 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Johan Commelin, Reid Barton, Thomas Murrills
-/
module

public meta import Lean.Meta.Tactic.Cases
public import Mathlib.Tactic.Core
public import Mathlib.Tactic.Push

import all Lean.MetavarContext -- for `mkAuxMVarType`

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Without loss of generality tactic

The tactic `wlog h : P` will add an assumption `h : P` to the main goal,
and add a new goal that requires showing that the case `h : ¬ P` can be reduced to the case
where `P` holds (typically by symmetry). `wlog! h : P` is a variant that will also call `push Not`
at `h : ¬ P`.

By default, the tactic reverts all variables in the `¬P` branch.
This can be changed by passing `generalizing x y z`.
In that case, only `x`, `y`, `z`, and their forward dependencies will be generalized.

With `replacing h₁ h₂` modifier, the tactic drops these hypotheses
from the branch assuming `h : P`.
This is useful if `h` obviously implies the hypotheses it replaces.
The most common case is a call `wlog h : a < b replacing hne`
in a context with `hne : a ≠ b`.

The new goal will be placed at the top of the goal stack.
-/

public meta section

namespace Mathlib.Tactic

open Lean Meta Elab Term Tactic MetavarContext.MkBinding Parser.Tactic

/-- The result of running `wlog` on a goal. -/
structure WLOGResult where
  /-- The `reductionGoal` requires showing that the case `h : ¬ P` can be reduced to the case where
  `P` holds. It has two additional assumptions in its context:

  * `h : ¬ P`: the assumption that `P` does not hold
  * `H`: the statement that in the original context `P` suffices to prove the goal.
  -/
  reductionGoal : MVarId
  /-- The pair `(HFVarId, negHypFVarId)` of `FVarIds` for `reductionGoal`:

  * `HFVarId`: `H`, the statement that in the original context `P` suffices to prove the goal.
  * `negHypFVarId`: `h : ¬ P`, the assumption that `P` does not hold
  -/
  reductionFVarIds : FVarId × FVarId
  /-- The original goal with the additional assumption `h : P`. -/
  hypothesisGoal   : MVarId
  /-- The `FVarId` of the hypothesis `h` in `hypothesisGoal` -/
  hypothesisFVarId : FVarId
  /-- The array of `FVarId`s that was reverted to produce the reduction hypothesis `H` in
  `reductionGoal`, which are still present in the context of `reductionGoal` (but not necessarily
  `hypothesisGoal`). -/
  revertedFVarIds  : Array FVarId

/-- `HType` must be formed in `MkBinding.M`, where we cannot throw custom errors. Instead, we
run that computation in `ExceptT HTypeError`; this type describes what went wrong, together with all
the data needed to produce an error message once we are back in `TacticM`. -/
private inductive HTypeError where
  /-- The replaced fvars `notGeneralized` are not among the fvars `generalized` that would be
  reverted without `replacing`. -/
  | unreplaceable (notGeneralized generalized : Array FVarId) : HTypeError
  /-- The statement `HSuffix` depended on the replaced fvars `offending`, so it cannot be stated
  once they have been removed from the context. -/
  | illFormed (HSuffix : Expr) (offending : Array FVarId) : HTypeError

private instance : ToMessageData HTypeError where
  toMessageData
    | .unreplaceable notGeneralized generalized =>
      m!"replaced hypotheses{indentD (notGeneralized.map Expr.fvar).toList}\n\
        were expected to depend on the generalized hypotheses\
        {indentD (generalized.map Expr.fvar).toList}"
    | .illFormed HSuffix offending =>
      m!"the statement{indentExpr HSuffix}\n\
        depends on the replaced hypotheses{indentD (offending.map Expr.fvar).toList}"

/-- `wlog goal h P generalized replaced H` will return two goals: the `hypothesisGoal`, which adds
an assumption `h : P` to the context of `goal`, and the `reductionGoal`, which requires showing that
the case `h : ¬ P` can be reduced to the case where `P` holds (typically by symmetry).

In `reductionGoal`, there will be two additional assumptions:

* `h : ¬ P`: the assumption that `P` does not hold
* `H`: which is the statement that in the old context `P` suffices to prove the goal.
  If `H` is `none`, the name `this` is used.

If `generalized` is `none`, all hypotheses are reverted to produce the reduction goal's hypothesis
`H`. Otherwise, the `generalized` identifiers are elaborated to hypotheses in the context of `goal`,
and only those hypotheses are reverted (and any that depend on them).

If `h` is `none`, the hypotheses of types `P` and `¬ P` in both branches will be inaccessible.

The hypotheses specified by `replaced` (and their forward dependencies) will be excluded from the
type of `H` and from the context of the resulting `hypothesisGoal`, as long as they are among the
hypotheses that would be reverted if `replaced` were empty. Otherwise, `wlog` fails. -/
def _root_.Lean.MVarId.wlog (goal : MVarId) (h : Option Name) (P : Expr)
    (generalized : Option (TSyntaxArray `ident)) (replaced : TSyntaxArray `ident)
    (H : Option Name) : TacticM WLOGResult := goal.withContext do
  goal.checkNotAssigned `wlog
  let H := H.getD `this
  let inaccessible := h.isNone
  let h := h.getD `h
  /- Compute the type for H and keep track of the FVarId's reverted in doing so. (Do not modify the
  tactic state.) -/
  let HSuffix := Expr.forallE h P (← goal.getType) .default
  -- The hypotheses listed by the user (all of them if there is no `generalizing` clause)
  let generalizedHyps := (← getFVarIdsAt goal generalized).map Expr.fvar
  let replacedHyps := (← getFVarIdsAt goal replaced).map Expr.fvar
  let lctx := (← goal.getDecl).lctx
  let (revertedFVars, replacedFVars, HType) ← Lean.ofExcept <| ← liftMkBindingM <|
      ReaderT.adapt (fun ctx => { preserveOrder := false, quotContext := ctx.quotContext }) <|
      ExceptT.run (ε := HTypeError) (m := M) do
    -- What would be reverted without `replacing`: the generalized hypotheses and their dependencies
    let generalizedFVars := filterOutImplementationDetails lctx <|
      (← collectForwardDeps lctx generalizedHyps).map Expr.fvarId!
    -- What gets removed: the replaced hypotheses and their dependencies
    let replacedFVars := filterOutImplementationDetails lctx <|
      (← collectForwardDeps lctx replacedHyps).map Expr.fvarId!
    -- Ensure the replaced fvars are among the generalized ones
    unless replacedFVars.all generalizedFVars.contains do
      let notGeneralized := replacedFVars.filter (!generalizedFVars.contains ·)
      throw (.unreplaceable notGeneralized generalizedFVars)
    -- What actually gets reverted, i.e., bound in `H`
    let revertedFVars := generalizedFVars.filter (!replacedFVars.contains ·)
    -- If `HSuffix` depends on a replaced fvar, the type of `H` would be ill-formed.
    if ← dependsOnPred HSuffix replacedFVars.contains then
      let offending ← replacedFVars.filterM <| exprDependsOn HSuffix
      throw (.illFormed HSuffix offending)
    let HType ← ExceptT.lift <| withFreshCache do
      mkAuxMVarType lctx (revertedFVars.map Expr.fvar) .natural HSuffix (usedLetOnly := false)
    return (revertedFVars, replacedFVars, HType)
  /- Set up the goal which will suppose `h`; this begins as a goal with type H (hence HExpr), and h
  is obtained through `introNP` -/
  let HExpr ← mkFreshExprSyntheticOpaqueMVar HType
  /- Begin the "reduction goal" which will contain hypotheses `H` and `¬h`. For now, it only
  contains `H`. Keep track of that hypothesis' FVarId. -/
  let (HFVarId, reductionGoal) ←
    goal.assertHypotheses #[{ userName := H, type := HType, value := HExpr }]
  let HFVarId := HFVarId[0]!
  /- Clear the reverted and replaced fvars from the branch that will contain `h` as a
  hypothesis. -/
  let hGoal ← HExpr.mvarId!.tryClearMany (revertedFVars ++ replacedFVars)
  /- Introduce all of the reverted fvars to the context in order to restore the original target as
  well as finally introduce the hypothesis `h`. -/
  let (_, hGoal) ← hGoal.introNP revertedFVars.size
  -- keep track of the hypothesis' FVarId
  let (hFVar, hGoal) ← if inaccessible then hGoal.intro1 else hGoal.intro1P
  /- Split the reduction goal by cases on `h`. Keep the one with `¬h` as the reduction goal,
  and prove the easy goal by applying `H` to all its premises, which are fvars in the context. -/
  let h ← if inaccessible then reductionGoal.withContext (mkFreshBinderNameForTactic h) else pure h
  let (⟨easyGoal, hyp⟩, ⟨reductionGoal, negHyp⟩) ← reductionGoal.byCases P h
  easyGoal.withContext do
    -- Exclude ldecls from the `mkAppN` arguments
    let HArgFVarIds ← revertedFVars.filterM (notM ·.isLetVar)
    let HApp ← instantiateMVars <|
      mkAppN (.fvar HFVarId) (HArgFVarIds.map .fvar) |>.app (.fvar hyp)
    ensureHasNoMVars HApp
    easyGoal.assign HApp
  return ⟨reductionGoal, (HFVarId, negHyp), hGoal, hFVar, revertedFVars⟩

/-- The implementation of `wlog` and `wlog!` -/
def wlogCore (h : TSyntax ``binderIdent) (P : Term) (generalized : Option (TSyntaxArray `ident))
    (replaced : Option (TSyntaxArray `ident)) (H : Option (TSyntax `ident))
    (pushConfig : Option (TSyntax ``optConfig) := none) : TacticM Unit := do
  withMainContext do
  let H := H.map (·.getId)
  let h := match h with
  | `(binderIdent|$h:ident) => some h.getId
  | _ => none
  let P ← elabType P
  let goal ← getMainGoal
  let { reductionGoal, hypothesisGoal, reductionFVarIds .. } ←
    goal.wlog h P generalized (replaced.getD #[]) H
  replaceMainGoal [reductionGoal, hypothesisGoal]
  if let some cfg := pushConfig then
    reductionGoal.withContext do
      let negHygName := mkIdent <| ← reductionFVarIds.2.getUserName
      Push.push (← Push.elabPushConfig cfg) none (.const ``Not) (.targets #[(negHygName)] false)
        (ifUnchanged := .error)

/-- `wlog h : P` adds an assumption `h : P` to the main goal, and adds a side goal that
requires showing that the case `h : ¬ P` can be reduced to the case where `P` holds
(typically by symmetry). The side goal will be at the top of the stack. In this side goal,
there will be two additional assumptions:

* `h : ¬ P`: the assumption that `P` does not hold
* `this`: which is the statement that in the old context `P` suffices to prove the goal.
  By default, the entire context is reverted to produce `this`.

In addition:

* `wlog h : P with H` gives the name `H` to the statement that `P` proves the goal.
* `wlog h : P generalizing x y ...` reverts certain parts of the context before creating the new
  goal. In this way, the wlog-claim `this` can be applied to `x` and `y` in different orders
  (exploiting symmetry, which is the typical use case).
* `wlog h : P replacing z ...` removes `z` (and all of its forward dependencies) both from the
  hypotheses of `this` and from the context of the main goal, so that `h` "replaces" `z`.
  For this to make sense, `z` and all its forward dependencies must be among the hypotheses
  that would be generalized without `replacing`, and `P` must not depend on `z`;
  `wlog` fails otherwise.
* `wlog! h : P` also calls `push Not` at the generated hypothesis `h`.
  `wlog! h : P ∧ Q` will transform `¬ (P ∧ Q)` to `P → ¬ Q`
* `wlog! +distrib h : P` also calls `push +distrib Not` at the generated hypothesis `h`.
  `wlog! +distrib h : P ∧ Q` will transform `¬ (P ∧ Q)` to `¬P ∨ ¬Q`.

All options can be used together, e.g. `wlog! h : P generalizing x y replacing z with H`.
-/
syntax (name := wlog) "wlog " binderIdent " : " term
  (" generalizing" (ppSpace colGt ident)*)? (" replacing" (ppSpace colGt ident)*)?
  (" with " binderIdent)? : tactic

elab_rules : tactic
| `(tactic| wlog $h:binderIdent : $P:term $[ generalizing $generalized*]? $[ replacing $replaced*]?
    $[ with $H:ident]?) =>
  wlogCore h P generalized replaced H

@[tactic_alt wlog]
syntax (name := wlog!) "wlog! " optConfig binderIdent " : " term
  (" generalizing" (ppSpace colGt ident)*)? (" replacing" (ppSpace colGt ident)*)?
  (" with " binderIdent)? : tactic

elab_rules : tactic
| `(tactic| wlog! $cfg:optConfig $h:binderIdent : $P:term $[ generalizing $generalized*]?
    $[ replacing $replaced*]? $[ with $H:ident]?) =>
  wlogCore h P generalized replaced H cfg

end Mathlib.Tactic
