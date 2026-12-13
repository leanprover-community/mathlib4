/-
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Heather Macbeth
-/
module

public meta import Lean.Elab.Tactic.Location
public meta import Lean.Meta.Tactic.Simp.Main

import Lean.Elab.Tactic.Location
import Mathlib.Init
public import Mathlib.Init

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Rewriting at specified locations

Many metaprograms have the following general structure: the input is an expression `e` and the
output is a new expression `e'`, together with a proof that `e = e'`.

This file provides convenience functions to turn such a metaprogram into a variety of tactics:
using the metaprogram to modify the goal, a specified hypothesis, or (via `Tactic.Location`) a
combination of these.
-/

public meta section

/-- Runs the given `atLocal` and `atTarget` methods on each of the locations selected by the given
`loc`.
* If `loc` is a list of locations, runs at each specified hypothesis (and finally the goal if `⊢` is
  included), and fails if any of the tactic applications fail. If an earlier location closes the
  goal, later unused locations are an error.
* If `loc` is `*`, runs at the target and at the nondependent `Prop` hypotheses in reversed order
  (those produced by `Lean.MVarId.getNondepPropHyps`), calling `failed` if no location succeeds.

The implementation adapts `Lean.Elab.Tactic.withLocation` with a restricted wildcard. -/
def Lean.Elab.Tactic.withNondepPropLocation (loc : Location) (atLocal : FVarId → TacticM Unit)
    (atTarget : TacticM Unit) (failed : MVarId → TacticM Unit) : TacticM Unit := do
  match loc with
  | .targets hyps target => do
    hyps.forM fun hyp => do
      if (← getUnsolvedGoals).isEmpty then
        throwErrorAt hyp m!"Goal was closed before the tactic could be applied at `{hyp}`"
      withMainContext do
        let fvarId ← getFVarId hyp
        atLocal fvarId
    if target then
      if (← getUnsolvedGoals).isEmpty then
        throwError "Goal was closed before the tactic could be applied at ⊢"
      withMainContext atTarget
  | .wildcard => do
    let hyps ← withMainContext do (← getMainGoal).getNondepPropHyps
    withLocation loc
      (fun fvarId => do
        -- throwing causes the `fvarId` to be skipped in `withLocation`
        unless hyps.contains fvarId do throwError "not a nondependent Prop hypothesis"
        atLocal fvarId)
      atTarget failed

/-- Collect the values from running the `atLocal` and `atTarget` methods on each of the locations
selected by the given `loc`.

* If `loc` is a list of locations, collects the results of running at each specified hypothesis (and
  finally the goal if `⊢` is included), and fails if any of the applications fail.
* If `loc` is `*`, collects the results of running at the target and at the nondependent `Prop`
  hypotheses (those produced by `Lean.MVarId.getNondepPropHyps`). Locations where the application
  fails are skipped, so the result can be empty. -/
def Lean.Elab.Tactic.mapNondepPropLocation {α : Type} (loc : Location)
    (atLocal : FVarId → TacticM α) (atTarget : TacticM α) : TacticM (Array α) := do
  let results ← IO.mkRef (#[] : Array α)
  withNondepPropLocation loc
    (fun fvarId => do results.modify (·.push (← atLocal fvarId)))
    (do results.modify (·.push (← atTarget)))
    (fun _ => pure ())
  results.get

namespace Mathlib.Tactic
open Lean Meta Elab.Tactic

/-- Different settings of communicating about a tactic which made no progress:
do nothing (keep silent), print a warning or throw an error. -/
inductive BehaviorIfUnchanged where
  /-- Stay silent if this action has no effect. -/
  | silent
  /-- Log a warning if this action has no effect. -/
  | warning
  /-- Throw an error if this action has no effect. -/
  | error
deriving BEq, Inhabited, Repr

/--
Use the procedure `m` to rewrite the provided goal.

Assumes `proc` is not surrounded by backticks.
-/
def transformAtTarget (m : Expr → ReaderT Simp.Context MetaM Simp.Result) (proc : String)
    (ifUnchanged : BehaviorIfUnchanged) (goal : MVarId) :
    ReaderT Simp.Context MetaM (Option MVarId) := do
  let tgt ← instantiateMVars (← goal.getType)
  let r ← m tgt
  -- we use expression equality here (rather than defeq) to be consistent with, e.g.,
  -- `applySimpResultToTarget`
  let unchanged := tgt.cleanupAnnotations == r.expr.cleanupAnnotations
  if unchanged then
    match ifUnchanged with
    | .warning => logWarning m!"`{proc}` made no progress on the goal"
    | .error => throwError "`{proc}` made no progress on the goal"
    | .silent => pure ()
  if r.expr.isTrue then
    goal.assign (← mkOfEqTrue (← r.getProof))
    pure none
  else
    -- this ensures that we really get the same goal as an `MVarId`,
    -- not a different `MVarId` for which `MVarId.getType` is the same
    if unchanged then return goal
    applySimpResultToTarget goal tgt r

/--
Use the procedure `m` to rewrite hypothesis `fvarId`.

The `simpTheorems` of the simp-context carried with `m` will be modified to remove `fvarId`;
this ensures that if the procedure `m` involves rewriting by this `SimpTheoremsArray`, then, e.g.,
`h : x = y` is not transformed (by rewriting `h`) to `True`.

Assumes `proc` is not surrounded by backticks.
-/
def transformAtLocalDecl (m : Expr → ReaderT Simp.Context MetaM Simp.Result) (proc : String)
    (ifUnchanged : BehaviorIfUnchanged) (mayCloseGoal : Bool) (fvarId : FVarId) (goal : MVarId) :
    ReaderT Simp.Context MetaM (Option MVarId) := do
  let ldecl ← fvarId.getDecl
  if ldecl.isImplementationDetail then
    throwError "Cannot run `{proc}` at `{Expr.fvar fvarId}`, it is an implementation detail"
  let tgt ← instantiateMVars (← fvarId.getType)
  let eraseFVarId (ctx : Simp.Context) :=
    ctx.setSimpTheorems <| ctx.simpTheorems.eraseTheorem (.fvar fvarId)
  let r ← withReader eraseFVarId <| m tgt
  -- we use expression equality here (rather than defeq) to be consistent with, e.g.,
  -- `applySimpResultToLocalDeclCore`
  if tgt.cleanupAnnotations == r.expr.cleanupAnnotations then
    match ifUnchanged with
    | .warning => logWarning m!"`{proc}` made no progress at `{Expr.fvar fvarId}`"
    | .error => throwError "`{proc}` made no progress at `{Expr.fvar fvarId}`"
    | .silent => pure ()
  return (← applySimpResultToLocalDecl goal fvarId r mayCloseGoal).map Prod.snd

/--
Use the procedure `m` to transform at specified locations (hypotheses and/or goal).

Assumes `proc` is not surrounded by backticks.
-/
def transformAtLocation (m : Expr → ReaderT Simp.Context MetaM Simp.Result) (proc : String)
    (loc : Location) (ifUnchanged : BehaviorIfUnchanged := .error)
    (mayCloseGoalFromHyp : Bool := false)
    -- streamline the most common use case, in which the procedure `m`'s implementation is not
    -- simp-based and its `Simp.Context` is ignored
    (ctx : Simp.Context := default) :
    TacticM Unit :=
  withLocation loc
    (liftMetaTactic1 ∘ (transformAtLocalDecl m proc ifUnchanged mayCloseGoalFromHyp · · ctx))
    (liftMetaTactic1 (transformAtTarget m proc ifUnchanged · ctx))
    fun _ ↦ throwError "`{proc}` made no progress anywhere"

/--
Use the procedure `m` to transform at specified locations (hypotheses and/or goal).

In the wildcard case (`*`), filter out all dependent and/or non-`Prop` hypotheses.

Assumes `proc` is not surrounded by backticks.
-/
def transformAtNondepPropLocation (m : Expr → ReaderT Simp.Context MetaM Simp.Result)
    (proc : String) (loc : Location) (ifUnchanged : BehaviorIfUnchanged := .error)
    (mayCloseGoalFromHyp : Bool := false)
    -- streamline the most common use case, in which the procedure `m`'s implementation is not
    -- simp-based and its `Simp.Context` is ignored
    (ctx : Simp.Context := default) :
    TacticM Unit :=
  withNondepPropLocation loc
    (liftMetaTactic1 ∘ (transformAtLocalDecl m proc ifUnchanged mayCloseGoalFromHyp · · ctx))
    (liftMetaTactic1 (transformAtTarget m proc ifUnchanged · ctx))
    fun _ ↦ throwError "`{proc}` made no progress anywhere"

end Mathlib.Tactic
