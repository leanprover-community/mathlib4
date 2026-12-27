/-
Copyright (c) 2025 Vasilii Nesterov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasilii Nesterov
-/
module

public meta import Mathlib.Tactic.ToAdditive
public import Mathlib.Data.PNat.Basic

/-!
# `pnat_to_nat`

This file implements the `pnat_to_nat` tactic that shifts `PNat`s in the context to `Nat`.

## Implementation notes

The implementation follows these steps:

1. For each `x : PNat` in the context, add the hypothesis `0 < (↑x : ℕ)`.
2. Translate arithmetic on `PNat` to `Nat` using the `pnat_to_nat_coe` simp set.
-/

public meta section

namespace Mathlib.Tactic.PNatToNat

open Lean Meta Elab Tactic Qq

/-- For each `x : PNat` in the context, add the hypothesis `0 < (↑x : ℕ)`. -/
elab "pnat_positivity" : tactic => withMainContext do
  let result ← (← getLCtx).foldlM (init := ← getMainGoal) fun g decl => do
    let ⟨1, declType, declExpr⟩ ← inferTypeQ decl.toExpr | return g
    let ~q(PNat) := declType | return g
    let pf := q(PNat.pos $declExpr)
    let ctx ← getLCtx
    let alreadyDeclared := Option.isSome <| ← ctx.findDeclM? fun ldecl => do
      if ← isDefEq ldecl.type q(0 < ($declExpr : ℕ)) then
        pure <| some ()
      else
        pure none
    if alreadyDeclared then
      return g
    let (_, mvarIdNew) ← (← g.assert .anonymous q(0 < ($declExpr : ℕ)) pf).intro1P
    return mvarIdNew
  setGoals [result]

@[pnat_to_nat_coe]
lemma val_inj (m n : PNat) : m = n ↔ (m : ℕ) = (n : ℕ) := by simp

@[deprecated (since := "2026-12-27")] alias coe_inj := val_inj

@[pnat_to_nat_coe]
lemma val_le_val (m n : PNat) : m ≤ n ↔ (m : ℕ) ≤ (n : ℕ) := by simp

@[deprecated (since := "2026-12-27")] alias coe_le_coe := val_le_val

@[pnat_to_nat_coe]
lemma val_lt_val (m n : PNat) : m < n ↔ (m : ℕ) < (n : ℕ) := by simp

@[deprecated (since := "2026-12-27")] alias coe_lt_coe := val_lt_val

attribute [pnat_to_nat_coe] PNat.val_add PNat.val_mul PNat.val_ofNat

set_option backward.isDefEq.respectTransparency false in
@[pnat_to_nat_coe]
lemma val_sub (a b : PNat) : ((a - b : PNat) : Nat) = a.val - 1 - b.val + 1 := by
  cases a
  cases b
  simp only [_root_.PNat.val_sub, ← _root_.PNat.val_lt_val]
  split_ifs <;> lia

@[deprecated (since := "2026-12-27")] alias sub_coe := val_sub

/-- `pnat_to_nat` shifts all `PNat`s in the context to `Nat`, rewriting propositions about them.
A typical use case is `pnat_to_nat; lia`. -/
macro "pnat_to_nat" : tactic => `(tactic| focus (
  pnat_positivity;
  simp only [pnat_to_nat_coe] at *)
)

end Mathlib.Tactic.PNatToNat
