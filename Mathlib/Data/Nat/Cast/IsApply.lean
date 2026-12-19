/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Data.Nat.Cast.Defs

/-!
# Numeric literals applied to function-like types

The `IsNatCastApply` and `IsNatCastApplyEqSMul` classes are stated for `Nat.cast`.
In this file we provide the corresponding `simp` lemmas for numeric literals `ofNat(n)`.

This is separated from `Mathlib/Algebra/Group/IsApply.lean`
because `Nat.AtLeastTwo` is not available there.
See note [IsApply classes].
-/

public section

variable {F α : Type*} {β : α → Type*}

@[simp]
theorem ofNat_apply_eq_const [DFunLike F α β] [NatCast F] [∀ a, NatCast (β a)] [IsNatCastApply F]
    (n : ℕ) [n.AtLeastTwo] (x : α) : (ofNat(n) : F) x = ofNat(n) :=
  natCast_apply_eq_const n x

@[simp]
theorem ofNat_apply_eq_smul [FunLike F α α] [NatCast F] [SMul ℕ α] [IsNatCastApplyEqSMul F]
    (n : ℕ) [n.AtLeastTwo] (x : α) : (ofNat(n) : F) x = (ofNat(n) : ℕ) • x :=
  natCast_apply_eq_smul n x

@[simp, norm_cast]
theorem FunLike.coe_ofNat [DFunLike F α β] [NatCast F] [∀ a, NatCast (β a)] [IsNatCastApply F]
    (n : ℕ) [n.AtLeastTwo] : ⇑(ofNat(n) : F) = ofNat(n) := by
  funext x; exact ofNat_apply_eq_const n x
