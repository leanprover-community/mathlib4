/-
Copyright (c) 2019 Neil Strickland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Neil Strickland, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Group.Semiconj.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Commuting pairs of elements in monoids

We define the predicate `Commute a b := a * b = b * a` and provide some operations on terms
`(h : Commute a b)`. E.g., if `a`, `b`, and c are elements of a semiring, and that
`hb : Commute a b` and `hc : Commute a c`.  Then `hb.pow_left 5` proves `Commute (a ^ 5) b` and
`(hb.pow_right 2).add_right (hb.mul_right hc)` proves `Commute a (b ^ 2 + b * c)`.

Lean does not immediately recognise these terms as equations, so for rewriting we need syntax like
`rw [(hb.pow_left 5).eq]` rather than just `rw [hb.pow_left 5]`.

This file defines only a few operations (`mul_left`, `inv_right`, etc).  Other operations
(`pow_right`, field inverse etc) are in the files that define corresponding notions.

## Implementation notes

Most of the proofs come from the properties of `SemiconjBy`.
-/

@[expose] public section

assert_not_exists MonoidWithZero DenselyOrdered

variable {G M S : Type*}

namespace Commute

section Mul

variable [Mul S]

/-- Any element commutes with itself. -/
@[to_additive (attr := refl, simp) /-- Any element commutes with itself. -/]
protected theorem refl (a : S) : Commute a a :=
  Eq.refl (a * a)

/-- If `a` commutes with `b`, then `b` commutes with `a`. -/
@[to_additive (attr := symm) /-- If `a` commutes with `b`, then `b` commutes with `a`. -/]
protected theorem symm {a b : S} (h : Commute a b) : Commute b a :=
  Eq.symm h

@[to_additive]
protected theorem semiconjBy {a b : S} (h : Commute a b) : SemiconjBy a b b :=
  h

@[to_additive (attr := grind =)]
protected theorem symm_iff {a b : S} : Commute a b ↔ Commute b a :=
  ⟨Commute.symm, Commute.symm⟩

@[to_additive]
instance : @Std.Refl S Commute :=
  ⟨Commute.refl⟩

@[to_additive]
instance : @Std.Symm S Commute where
  symm _ _ := .symm

-- This instance is useful for `Finset.noncommProd`
@[to_additive]
instance on_refl {f : G → S} : Std.Refl fun a b => Commute (f a) (f b) :=
  ⟨fun _ => Commute.refl _⟩

end Mul

section Semigroup

variable [Semigroup S] {a b c : S}

/-- If `a` commutes with both `b` and `c`, then it commutes with their product. -/
@[to_additive (attr := simp)
/-- If `a` commutes with both `b` and `c`, then it commutes with their sum. -/]
theorem mul_right (hab : Commute a b) (hac : Commute a c) : Commute a (b * c) :=
  SemiconjBy.mul_right hab hac

/-- If both `a` and `b` commute with `c`, then their product commutes with `c`. -/
@[to_additive (attr := simp)
/-- If both `a` and `b` commute with `c`, then their product commutes with `c`. -/]
theorem mul_left (hac : Commute a c) (hbc : Commute b c) : Commute (a * b) c :=
  SemiconjBy.mul_left hac hbc

@[to_additive]
protected theorem right_comm (h : Commute b c) (a : S) : a * b * c = a * c * b := by
  simp only [mul_assoc, h.eq]

@[to_additive]
protected theorem left_comm (h : Commute a b) (c) : a * (b * c) = b * (a * c) := by
  simp only [← mul_assoc, h.eq]

@[to_additive]
protected theorem mul_mul_mul_comm (hbc : Commute b c) (a d : S) :
    a * b * (c * d) = a * c * (b * d) := by simp only [hbc.left_comm, mul_assoc]

@[to_additive (attr := simp)]
theorem ppow_right (h : Commute a b) (n : ℕ+) : Commute a (b ^ n) :=
  SemiconjBy.ppow_right h n

@[to_additive (attr := simp)]
theorem ppow_left (h : Commute a b) (n : ℕ+) : Commute (a ^ n) b :=
  (h.symm.ppow_right n).symm

@[to_additive]
theorem ppow_ppow (h : Commute a b) (m n : ℕ+) : Commute (a ^ m) (b ^ n) := by
  simp [h]

@[to_additive]
theorem self_ppow (a : S) (n : ℕ+) : Commute a (a ^ n) :=
  (Commute.refl a).ppow_right n

@[to_additive]
theorem ppow_self (a : S) (n : ℕ+) : Commute (a ^ n) a :=
  (Commute.refl a).ppow_left n

@[to_additive]
theorem ppow_ppow_self (a : S) (m n : ℕ+) : Commute (a ^ m) (a ^ n) :=
  (Commute.refl a).ppow_ppow m n

@[to_additive] lemma mul_ppow (h : Commute a b) (n : ℕ+) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n using Semigroup.ppow_induction a generalizing b with
  | h1 => simp
  | hsucc n IH =>
    rw [ppow_succ, IH h, eq_comm, ppow_succ b, mul_assoc _ (b ^ _), ← mul_assoc (b ^ _),
      mul_assoc _ a, h.right_comm, (ppow_self b _).eq, h.mul_right (h.ppow_right _),
      (self_ppow b _).eq]

end Semigroup

@[to_additive]
protected theorem all [CommMagma S] (a b : S) : Commute a b :=
  mul_comm a b

section MulOneClass

variable [MulOneClass M]

@[to_additive (attr := simp)]
theorem one_right (a : M) : Commute a 1 :=
  SemiconjBy.one_right a

@[to_additive (attr := simp)]
theorem one_left (a : M) : Commute 1 a :=
  SemiconjBy.one_left a

end MulOneClass

section Monoid

variable [Monoid M] {a b : M}

@[to_additive (attr := simp)]
theorem pow_right (h : Commute a b) (n : ℕ) : Commute a (b ^ n) :=
  SemiconjBy.pow_right h n

@[to_additive (attr := simp)]
theorem pow_left (h : Commute a b) (n : ℕ) : Commute (a ^ n) b :=
  (h.symm.pow_right n).symm

-- todo: should nat power be called `nsmul` here?
@[to_additive]
theorem pow_pow (h : Commute a b) (m n : ℕ) : Commute (a ^ m) (b ^ n) := by
  simp [h]

@[to_additive]
theorem self_pow (a : M) (n : ℕ) : Commute a (a ^ n) :=
  (Commute.refl a).pow_right n

@[to_additive]
theorem pow_self (a : M) (n : ℕ) : Commute (a ^ n) a :=
  (Commute.refl a).pow_left n

@[to_additive]
theorem pow_pow_self (a : M) (m n : ℕ) : Commute (a ^ m) (a ^ n) :=
  (Commute.refl a).pow_pow m n

@[to_additive] lemma mul_pow (h : Commute a b) : ∀ n, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by simp only [pow_succ', h.mul_pow n, ← mul_assoc, (h.pow_left n).right_comm]

end Monoid

section DivisionMonoid

variable [DivisionMonoid G] {a b : G}

@[to_additive]
protected theorem mul_inv (hab : Commute a b) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by rw [hab.eq, mul_inv_rev]

@[to_additive]
protected theorem inv (hab : Commute a b) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by rw [hab.eq, mul_inv_rev]

@[to_additive AddCommute.zsmul_add]
protected lemma mul_zpow (h : Commute a b) : ∀ n : ℤ, (a * b) ^ n = a ^ n * b ^ n
  | (n : ℕ) => by simp [zpow_natCast, h.mul_pow n]
  | .negSucc n => by simp [h.mul_pow, (h.pow_pow _ _).eq, mul_inv_rev]

end DivisionMonoid

section Group

variable [Group G] {a b : G}

@[to_additive]
protected theorem mul_inv_cancel (h : Commute a b) : a * b * a⁻¹ = b := by
  rw [h.eq, mul_inv_cancel_right]

@[to_additive]
theorem mul_inv_cancel_assoc (h : Commute a b) : a * (b * a⁻¹) = b := by
  rw [← mul_assoc, h.mul_inv_cancel]

@[to_additive nsmul_sub]
lemma div_pow (h : Commute a b) : ∀ n, (a / b) ^ n = a ^ n / b ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, div_self']
  | n + 1 => by
    rw [pow_succ', pow_succ', pow_succ, h.div_pow n]
    simp only [div_eq_mul_inv, mul_assoc, mul_right_inj]
    apply mul_right_injective b
    simp [← mul_assoc, ← (h.pow_left n).eq]

@[to_additive zsmul_sub]
lemma div_zpow (h : Commute a b) : ∀ n : ℤ, (a / b) ^ n = a ^ n / b ^ n
  | (n : ℕ) => by simpa using h.div_pow n
  | .negSucc n => by
    rw [zpow_negSucc, h.div_pow]
    apply inv_eq_of_mul_eq_one_left
    simp [div_eq_mul_inv, ← (h.pow_pow (n + 1) (n + 1)).mul_mul_mul_comm]

end Group

end Commute

@[to_additive] protected lemma IsLeftRegular.commute_mul_left_iff [Semigroup S] {a b : S}
    (reg : IsLeftRegular a) : Commute (a * b) a ↔ Commute a b := by
  simp [commute_iff_eq, mul_assoc, reg.eq_iff, eq_comm]

@[to_additive] protected lemma IsRightRegular.commute_mul_right_iff [Semigroup S] {a b : S}
    (reg : IsRightRegular a) : Commute (b * a) a ↔ Commute a b := by
  simp [commute_iff_eq, ← mul_assoc, reg.eq_iff, eq_comm]
