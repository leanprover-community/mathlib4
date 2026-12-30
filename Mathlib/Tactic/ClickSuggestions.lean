/-
Copyright (c) 2026 Jovan Gerbscheid. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jovan Gerbscheid
-/
module

public meta import Lean.Server.FileWorker.RequestHandling
public meta import Lean.Widget.InteractiveGoal
public meta import Mathlib.Lean.GoalsLocation
public meta import Mathlib.Lean.Meta.KAbstractPositions
public import Mathlib.Tactic.ClickSuggestions.TryPremises
public import Mathlib.Tactic.ClickSuggestions.Unfold
public import ProofWidgets.Component.OfRpcMethod

/-!
# Point & click suggestions

This file defines `click_suggestions`, a widget that gives lemma/tactic suggestions for an
expression selected by the user.

The library search uses a (lazy) `RefinedDiscrTree` to lookup a list of candidate rewrite lemmas.
It excludes lemmas that are automatically generated.
Each lemma is then checked one by one (in parallel) to see whether it is applicable.
For each lemma that works, the corresponding `rw`/`apply`/`apply at`/`grw` tactic is constructed,
so that it can be pasted into the editor when selected by the user.

The `RefinedDiscrTree` lookup groups the results by match pattern and gives a score to each pattern.
This is used to display the results in sections. The sections are ordered by this score.
Within each section, the lemmas are sorted by

* lemmas with fewer extra goals come first
* left-to-right rewrites come before right-to-left rewrites
* shorter lemma names come first
* shorter replacement expressions come first (when taken as a string)
* alphabetically ordered by lemma name

The lemmas are optionally filtered to avoid duplicate rewrites, or trivial rewrites. This
is controlled by the filter button on the top right of the results.

When a rewrite lemma introduces new goals, these are shown after a `⊢`.

## TODO

* When selecting the whole goal, or a whole hypothesis, try running `symm` before library search.
* Improve user extensibility:
  * Modifying which tactics are suggested.
  * Modifying which lemmas are suggested.
* The `n` in `nth_rw` can be incorrect when the lemma has too many implicit arguments, such as
  `add_pos_of_left` or `and_comm`.
* When selecting multiple expressions, consider doing a rewrite at all these expressions.
* It may be possible to have integrated support for creating sequences of `calc` blocks,
  using the suggested rewrites.
* Detect whether we are in `conv` mode, by detecting the relevant mdata.
  Though the suggestions seem to work mostly fine in conv mode already.
-/

meta section

namespace Mathlib.Tactic.ClickSuggestions

open Lean Meta Server Widget ProofWidgets

/-- Run `k` with the `RwKind` of the selected position, and the subexpression at that position.
If the subexpression contains bound variables, then they are introduced as free variables. -/
def viewKAbstractSubExpr' {m α}
    [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m] [MonadError m]
    (e : Expr) (pos : SubExpr.Pos) (k : Expr → RwKind → m α) : m α := do
  if let some (subExpr, occ) ← viewKAbstractSubExpr e pos then
    let tpCorrect ← kabstractIsTypeCorrect e subExpr pos
    k subExpr (.valid tpCorrect occ)
  else
    Meta.viewSubexpr (fun _ e ↦ k e .hasBVars) pos e

/-- Compute the suggestions. Use `token` for the output. -/
public def generateSuggestions (loc : SubExpr.GoalsLocation) (parentDecl? : Option Name)
    (token : RefreshToken) : ClickSuggestionsM Unit := withReducible do
  -- Instantiate all metavariables, so that we won't need to worry about this later on.
  instantiateMVarDeclMVars loc.mvarId
  loc.mvarId.withContext do
  -- TODO: instead of just putting `✝` after inaccessible names,
  -- we should figure out how to use `rename_i` to actually refer to shadowed local variables.
  let lctx := (← getLCtx).sanitizeNames.run' { options := (← getOptions) }
  Meta.withLCtx' lctx do
  trackingComputation "click_suggestions" do
  let (fvarId?, pos) ← match loc.loc with
    | .hypType fvarId pos  => pure (some fvarId, pos)
    | .target pos => pure (none, pos)
    | .hyp _fvarId =>
      -- In a follow-up PR: suggestions for `induction`/`cases`, `contrapose`
      return
    | .hypValue .. =>
      token.update <| .text "internal click_suggestions error: selected location is a `.hypValue`"
      return
  let rootExpr ← match fvarId? with
    | some fvarId => fvarId.getType
    | none => loc.mvarId.getType
  viewKAbstractSubExpr' rootExpr pos fun subExpr rwKind ↦ do
  let mut htmls : Array ProofWidgets.Html := #[]

  -- In a follow-up PR: suggestions for
  -- `induction`/`cases`, `contrapose`, if `subExpr` is an fvar.
  -- `rfl`, `intro`, `by_contra`
  -- `push`, `simp`, `norm_cast`, `ring`/`field`/`abel`/..

  if let some html ← suggestUnfold subExpr rwKind then
    markProgress
    htmls := htmls.push html

  let (searchHtml, token') ← mkRefreshComponent
  htmls := htmls.push searchHtml
  token.update (.element "div" #[("style", json% {"marginLeft" : "4px"})] htmls)

  librarySearchSuggestions rootExpr subExpr lctx rwKind parentDecl? token'

/-- Enable suggestions for shift-clicks in the tactic state. -/
register_option click_suggestions : Bool := {
  defValue := true
  descr := "enable suggestions for shift-clicks in the tactic state"
}

/-- Rpc function for the `click_suggestions` widget. -/
@[server_rpc_method]
public def rpc (props : PanelWidgetProps) : RequestM (RequestTask ProofWidgets.Html) := do
  let some firstGoal := props.goals[0]? | return .pure <| .text ""
  unless click_suggestions.get firstGoal.ctx.val.options do
    return .pure <| .text ""
  let some loc := props.selectedLocations.back? |
    return .pure <| jsx%{<details>
      <summary className="mv2 pointer">
        Shift-click a term in the tactic state to get suggestions.
      </summary>
      <div className="ml1">
        <p>
        The <code>click_suggestions</code> widget gives tactic suggestions for
        the (most recently) selected expression in the tactic state.
        To select an expression, use <code>shift</code>+click in VS Code,
        and <code>ctrl</code>+click or <code>gK</code> in Neovim.
        Each suggestion has a button for pasting the suggested tactic into the source code.
        </p>
        <p>
        Theorems are suggested for
        the <code>apply</code>, <code>apply at</code>, <code>rw</code> and <code>grw</code> tactics.
        These suggestions are grouped and sorted by the pattern that the theorems match with.
        Rewrites that don't change the goal and rewrites that create the same goal as another
        rewrite are filtered out, as well as suggestions that create new goal(s) with metavariables
        in them. To see all suggestions, click on the filter button (▼) on the right.
        </p>
        <p>
        Note: This widget can be disabled with <code>set_option click_suggestions false</code>
        </p>
      </div>
    </details>}
  RequestM.asTask do
  let doc ← RequestM.readDoc
  if loc.loc matches .hypValue .. then
    return .text "click_suggestions cannot suggest anything about the value of a let variable."
  let some onGoal := props.goals.findFinIdx? (·.mvarId == loc.mvarId) |
    return .text "click_suggestions: please reload the tactic state"
  let goal := props.goals[onGoal]
  let some goalsAt := (FileWorker.findGoalsAt? doc (doc.meta.text.lspPosToUtf8Pos props.pos)).get |
    return .text "Internal click_suggestions error: could not find any goal at the cursor position"
  let some goalsAt :=
    goalsAt.find? fun { useAfter, tacticInfo, .. } ↦
      let goals := if useAfter then tacticInfo.goalsAfter else tacticInfo.goalsBefore
      goals.contains loc.mvarId
    | return .text "click_suggestions: Please reload the tactic state"
  goal.ctx.val.runMetaM {} do withConfig Elab.Term.setElabConfig do loc.mvarId.withContext do
    let (statusHtml, statusToken) ← mkRefreshComponent
    let (solvedHtml, solvedToken) ← mkRefreshComponent
    let targetHtml ←
      if let .hyp h := loc.loc then
        pure jsx%{<span> hypothesis {← exprToHtml (.fvar h)}</span>}
      else
        Meta.viewSubexpr (fun _ e ↦ exprToHtml e) loc.pos (← loc.rootExpr)
    let html ← mkRefreshComponentM
      (.text "click_suggestions has started searching.") fun masterToken ↦ do
      (generateSuggestions loc goalsAt.ctxInfo.parentDecl? masterToken).run {
        onGoal, masterToken, statusToken, solvedToken, goalsAt
        fileMap := doc.meta.text
        fileVersion := doc.versionedIdentifier
        numGoals := props.goals.size
        cursorPos := props.pos
        goal := loc.mvarId
        hyp? := loc.fvarId?
        pos := loc.pos
      } |>.run (← IO.mkRef {})
    return jsx%{<details open={true}>
      <summary className="mv2 pointer">
        Suggestions for {targetHtml}: {statusHtml}
      </summary>
      {solvedHtml}
      {html}
    </details>}

/-- The component called by the `click_suggestions` widget. -/
@[widget_module]
public def clickSuggestionsComponent : Component PanelWidgetProps :=
  mk_rpc_widget% rpc

/-- The `WidgetInstance` called by `click_suggestions`. -/
public def clickSuggestionsWidget : WidgetInstance where
  id := ``clickSuggestionsComponent
  javascriptHash := clickSuggestionsComponent.javascriptHash
  props := return json% {}

run_cmd addPanelWidgetGlobal clickSuggestionsComponent.javascriptHash ``clickSuggestionsWidget

/--
`#click_suggestions` enables a widget in the infoview that gives tactic suggestions for
the (most recently) selected expression in the tactic state.
To select an expression, use `shift`+click in VS Code, and `ctrl`+click or `gK` in Neovim.
Each suggestion starts with a button for pasting the tactic into the editor
at the position of the cursor.

Theorems are searched for the `apply`, `apply at`, `rw` and `grw` tactics.
These suggestions are grouped and sorted by the pattern that the lemmas match with.
Rewrites that don't change the goal and rewrites that create the same goal as another rewrite
are filtered out, as well as suggestions that create new goal(s) with metavariables in them.
To see all suggestions, click on the filter button (▼) in the top right.
-/
elab "#click_suggestions" : command => do
  logWarning "The `#click_suggestions` command has been deprecated: \
    it is now active by default."
  let widget ← Elab.Command.liftCoreM <|
    WidgetInstance.ofHash clickSuggestionsComponent.javascriptHash (return json% {})
  addPanelWidgetLocal widget

end Mathlib.Tactic.ClickSuggestions
