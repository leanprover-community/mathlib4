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

By default, the statement that `P` suffices to prove the goal is generalized over the entire
context. This can be changed by passing `generalizing x y z`.
In that case, only `x`, `y`, `z`, and their forward dependencies will be generalized.

With `replacing h₁ h₂ ...`, the tactic drops `h₁`, `h₂`, ... (and their forward
dependencies) from the generalized hypotheses, both in the reduction hypothesis and
from the local context that includes `h : P`.

The new goal will be placed at the top of the goal stack.

## Future work

- Improve the default heuristic for selecting which hypotheses to generalize, instead of
  generalizing all of them, and require `generalizing *` for that case
- require the syntax e.g. `wlog ... := by` instead of producing a sidegoal
- add support for rcases patterns in place of `h` in `wlog h : P`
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
  /-- The original goal with the additional assumption `h : P`, and without the hypotheses in
  `replacedFVarIds`. -/
  hypothesisGoal   : MVarId
  /-- The `FVarId` of the hypothesis `h` in `hypothesisGoal` -/
  hypothesisFVarId : FVarId
  /-- The array of `FVarId`s that was reverted to produce the reduction hypothesis `H` in
  `reductionGoal`, which are still present in the context of `reductionGoal` (but not necessarily
  `hypothesisGoal`). -/
  revertedFVarIds  : Array FVarId
  /-- The array of `FVarId`s of the replaced hypotheses and their forward dependencies. They are
  present in the context of `reductionGoal`, but absent from the type of `H` and from the context
  of `hypothesisGoal`. -/
  replacedFVarIds  : Array FVarId

/- TODO: lower to `MetaM` by taking the hypotheses as `FVarId`s. -/
/-- `wlog goal h P generalized replaced H` will return two goals: the `hypothesisGoal`, which adds
an assumption `h : P` to the context of `goal`, and the `reductionGoal`, which requires showing that
the case `h : ¬ P` can be reduced to the case where `P` holds (typically by symmetry).

In `reductionGoal`, there will be two additional assumptions:

- `h : ¬ P`: the assumption that `P` does not hold
- `H`: which is the statement that in the old context `P` suffices to prove the goal.
  If `H` is `none`, the name `this` is used.

If `generalized` is `none`, all hypotheses are reverted to produce the reduction goal's hypothesis
`H`. Otherwise, the `generalized` identifiers are elaborated to hypotheses in the context of `goal`,
and only those hypotheses are reverted (and any that depend on them).

The hypotheses specified by `replaced` (and their forward dependencies) will be excluded from the
type of `H` and from the context of the resulting `hypothesisGoal`. `wlog` logs errors and aborts
if `P` or the goal depends on any `replaced` hypotheses (in which case they can't be successfully
cleared), or if they are not among the hypotheses that would otherwise be generalized.

If `h` is `none`, the hypotheses of types `P` and `¬ P` in both branches will be inaccessible. -/
def _root_.Lean.MVarId.wlog (goal : MVarId) (h : Option Name) (P : Expr)
    (generalized : Option (TSyntaxArray `ident) := none) (replaced : TSyntaxArray `ident := #[])
    (H : Option Name := none) : TacticM WLOGResult := goal.withContext do
  goal.checkNotAssigned `wlog
  let H := H.getD `this
  let inaccessible := h.isNone
  let h := h.getD `h
  /- Compute the type for H and keep track of the FVarId's reverted in doing so. (Do not modify the
  tactic state.) -/
  let HSuffix := Expr.forallE h P (← goal.getType) .default
  let lctx := (← goal.getDecl).lctx
  /- The forward dependencies of the `fvarIds` in the local context. Provided in the order they
  appear in the local context and removes implementation details. -/
  let forwardDeps (fvarIds : Array FVarId) : MetaM (Array FVarId) := do
    return filterOutImplementationDetails lctx <|
      (← collectForwardDeps (fvarIds.map .fvar) (preserveOrder := false)).map (·.fvarId!)
  -- What to revert (not considering `replacing`). This is everything if `generalized` is `none`.
  let generalizedFVars ← forwardDeps (← getFVarIdsAt goal generalized)
  -- TODO: possibly check that we don't have an explicit `generalizing x replacing x`. Though
  -- it's possible that accepting this would be useful for other metaprograms/macros.
  let mut replacedHypRefs : Array (TSyntax `ident × FVarId) := #[]
  let mut failed := false
  for r in replaced do
    let fvarId ← getFVarIdAt goal r
    -- Ensure each replaced hypothesis is in fact generalized
    unless generalizedFVars.contains fvarId do
      -- Note: we only throw the first error when error recovery is off (for performance), such as
      -- in `first | ...`
      -- TODO: consider reporting what the generalized hypotheses are in the default case
      -- after moving to an automatic heuristic
      throwOrLogErrorAt r m!"Cannot replace `{r}`: it is not among the generalized hypotheses."
      failed := true
      continue
    -- Keep the syntax `r : Ident` for error reporting later
    replacedHypRefs := replacedHypRefs.push (r, fvarId)
  let replacedFVarIds ← forwardDeps (replacedHypRefs.map (·.2))
  /- `HSuffix` cannot depend on `replacedFVarIds`, otherwise we wouldn't be able to clear them. -/
  unless replacedFVarIds.isEmpty do
    if ← dependsOnPred HSuffix replacedFVarIds.contains then
      -- Note: the following is the error path, which is allowed to be expensive for better error
      -- reporting.
      let HSuffix ← instantiateMVars HSuffix
      let offending ← replacedFVarIds.filterM (exprDependsOn HSuffix)
      -- Report at each replaced hypothesis whose forward dependencies include an offending fvar
      for (r, fvarId) in replacedHypRefs do
        let blamed := (← forwardDeps #[fvarId]).filter offending.contains
        unless blamed.isEmpty do
          let blamedStrictDeps := blamed.erase fvarId
          -- If we can't find the actual fvar in the expr despite `exprDependsOn` flagging it,
          -- that might be because it's inside an mvar's local context.
          let hidden := blamed.filter (!HSuffix.containsFVar ·)
          let mvarNote :=
            if hidden.isEmpty then
              if blamedStrictDeps.isEmpty then m!"." else m!""
            else m!"{if blamedStrictDeps.isEmpty then m!", " else m!"\nand "}\
              possibly through metavariables whose local contexts contain the following:\
                {indentD (hidden.map Expr.fvar).toList}"
          let via := m!"{if HSuffix.containsFVar fvarId then m!" directly" else m!""}\
            {if HSuffix.containsFVar fvarId && !blamedStrictDeps.isEmpty then " and" else ""}\
            {if blamedStrictDeps.isEmpty then m!"" else
              m!" transitively through the following forward dependencies:\
              {indentD (blamedStrictDeps.map Expr.fvar).toList}"}"
          throwOrLogErrorAt r m!"Cannot replace `{r}`: the statement{indentD HSuffix}\n\
            depends on it{via}{mvarNote}"
      failed := true
  if failed then
    -- Errors have been logged at this point, so admit the goal to avoid an unnecessary
    -- `unsolved goals` error
    goal.admit
    throwAbortTactic
  -- Abstract the generalized non-replaced fvars in `HSuffix`
  let revertedFVarIds := generalizedFVars.filter (!replacedFVarIds.contains ·)
  let HType ← liftMkBindingM fun ctx =>
    mkAuxMVarType lctx (revertedFVarIds.map .fvar) .natural HSuffix (usedLetOnly := false)
      { preserveOrder := false, quotContext := ctx.quotContext }
  /- Set up the goal which will suppose `h`; this begins as a goal with type `H` (hence `HExpr`),
  and `h` is obtained through `introNP` -/
  let HExpr ← mkFreshExprSyntheticOpaqueMVar HType
  /- Begin the "reduction goal" which will contain hypotheses `H` and `¬h`. For now, it only
  contains `H`. Keep track of that hypothesis' FVarId. -/
  let (HFVarId, reductionGoal) ←
    goal.assertHypotheses #[{ userName := H, type := HType, value := HExpr }]
  let HFVarId := HFVarId[0]!
  /- Clear the `generalizedFVars = revertedFVarIds ∪ replacedFVarIds` fvars from the goal that will
  contain `h` as a hypothesis. Note that we are implicitly relying on
  `collectForwardDeps (preserveOrder := false)` to put these in the order of the local context,
  which is required by `tryClearMany`.
  TODO: also clear the implementation details that depend on these fvars, as `revert` does for
  auxiliary declarations.
  TODO: fail if a replaced fvar cannot be cleared. -/
  let hGoal ← HExpr.mvarId!.tryClearMany generalizedFVars
  /- Introduce all of the reverted fvars to the context in order to restore the original target as
  well as finally introduce the hypothesis `h`. -/
  let (_, hGoal) ← hGoal.introNP revertedFVarIds.size
  -- keep track of the hypothesis' FVarId
  let (hypothesisFVarId, hGoal) ← if inaccessible then hGoal.intro1 else hGoal.intro1P
  /- Split the reduction goal by cases on `h`. Keep the one with `¬h` as the reduction goal,
  and prove the easy goal by applying `H` to all its premises, which are fvars in the context. -/
  let h ← if inaccessible then reductionGoal.withContext (mkFreshBinderNameForTactic h) else pure h
  let (⟨easyGoal, hyp⟩, ⟨reductionGoal, negHyp⟩) ← reductionGoal.byCases P h
  easyGoal.withContext do
    -- Exclude ldecls from the `mkAppN` arguments
    let HArgFVarIds ← revertedFVarIds.filterM (notM ·.isLetVar)
    let HApp ← instantiateMVars <|
      mkAppN (.fvar HFVarId) (HArgFVarIds.map .fvar) |>.app (.fvar hyp)
    ensureHasNoMVars HApp
    easyGoal.assign HApp
  return {
    reductionGoal
    reductionFVarIds := (HFVarId, negHyp)
    hypothesisGoal := hGoal
    hypothesisFVarId
    revertedFVarIds
    replacedFVarIds }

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

- `h : ¬ P`: the assumption that `P` does not hold
- `this`: which is the statement that in the old context `P` suffices to prove the goal.
  By default, the entire context is reverted to produce `this`.

* `wlog h : P with H` gives the name `H` to the statement that `P` proves the goal.
* `wlog h : P generalizing x y ...` reverts certain parts of the context before creating the new
  goal. In this way, the wlog-claim `this` can be applied to `x` and `y` in different orders
  (exploiting symmetry, which is the typical use case).
* `wlog h : P replacing z ...` removes `z` (and all of its forward
  dependencies) both from the hypotheses of `this` and from the context of the main goal, so that
  `h` "replaces" `z`. This is useful if `h` obviously implies the hypotheses it replaces, e.g.
  `wlog h : a < b replacing hne` where `hne : a ≠ b`.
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
