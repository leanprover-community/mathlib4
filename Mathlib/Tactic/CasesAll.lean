/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public meta import Mathlib.Init

/-! # The `cases!` tactic

The tactic `cases` and `rcases` are frequently used to unfold a structure. In the cases that the
structure extends other structures (as it is the case for many homomorphisms), then one is forced
to use `rcases ⟨⟨⟨_⟩⟩⟩` with the number of brackets indicating the number of extensions. The tactic
`cases!` calls `cases` recursively to avoid this issue.

The main use for this tactic is as an `autoParam` for the `FunLike.coe_injective` and the
`EquivLike.coe_injective` fields.

-/

public meta section

open Lean Meta Elab Tactic

namespace Mathlib.Tactic.CasesAll

/-- Whether `e` is a free variable whose type is (an application of) a structure. -/
private def _root_.Lean.Expr.isStructureFVar? (e : Expr) : MetaM Bool := do
  let .fvar fvarId := e | return false
  let ty ← whnfD (← fvarId.getType)
  let .const n _ := ty.getAppFn | return false
  return isStructure (← getEnv) n

/-- Recursively run `cases` on `h` as long as it is a structure field.  -/
partial def casesAll (g : MVarId) (h : FVarId) : MetaM (MVarId × FVarSubst) := do
  let #[sg] ← g.cases h
    | throwError "`cases!` does not support multiple constructors"
  let mut goal := sg.mvarId
  let mut subst := sg.subst
  for field in sg.fields do
    let field := subst.apply field
    if ← goal.withContext field.isStructureFVar? then
      let (goal', subst') ← casesAll goal field.fvarId!
      goal := goal'
      subst := subst.domain.foldl (fun s fv => s.insert fv (subst'.apply (subst.get fv))) subst'
  return (goal, subst)

/-- `cases! h` completely unfolds `h` when its type is a structure by running `cases` recursively.
This is equivalent to calling `rcases ⟨⟨_⟩⟩` with the appropriate number of brackets.

Note that `cases!` does not support `with` syntax. -/
elab "cases! " h:term : tactic => withMainContext do
  let e ← elabTerm h none
  let e ← if e.isFVar then pure e else
    let g ← getMainGoal
    let (fvarId, g) ← g.note `h e
    replaceMainGoal [g]
    pure (.fvar fvarId)
  let g ← getMainGoal
  unless ← g.withContext e.isStructureFVar? do
    throwError "The type of {e} is not a structure"
  let (g, _) ← casesAll g e.fvarId!
  replaceMainGoal [g]

end Mathlib.Tactic.CasesAll
