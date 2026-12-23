/-
Copyright (c) 2025 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Expand power series

Given a power series `φ`, one may replace every occurrence of `X i` by `X i ^ n`,
for some nonzero natural number `n`.
This operation is called `PowerSeries.expand` and it is an algebra homomorphism.

## Main declaration

* `PowerSeries.expand`: expand a power series by a nonzero factor of p,
  so `∑ aₙ xⁿ` becomes `∑ aₙ xⁿᵖ`.
-/

@[expose] public section

namespace PowerSeries

variable {τ R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [NeZero p]

/--
Expand the power series by a factor of p, so `∑ aₙ xⁿ` becomes `∑ aₙ xⁿᵖ`.

See also `PowerSeries.expand`.
-/
noncomputable def expand : PowerSeries R →ₐ[R] PowerSeries R :=
  MvPowerSeries.expand p

theorem expand_apply (f : PowerSeries R) : expand p f = subst (X ^ p) f := by
  simp [expand, MvPowerSeries.expand, subst, X]

theorem expand_C (r : R) : expand p (C r : PowerSeries R) = C r := by
  conv_lhs => rw [← mul_one (C r), ← smul_eq_C_mul, expand, AlgHom.map_smul_of_tower,
    map_one, smul_eq_C_mul, mul_one]

theorem expand_mul_eq_comp (q : ℕ) [NeZero q] :
    expand (p * q) = (expand p (R := R)).comp (expand q) := by
  ext1 i
  simp [expand, MvPowerSeries.expand_mul_eq_comp p q]

theorem expand_mul (q : ℕ) [NeZero q] (φ : PowerSeries R) :
    φ.expand (p * q) = (φ.expand q).expand p :=
  congr($(expand_mul_eq_comp p q) φ)

theorem expand_smul (a : R) (φ : PowerSeries R) :
    expand p (a • φ) = a • φ.expand p := AlgHom.map_smul_of_tower _ _ _

@[simp]
theorem expand_X : expand p (X (R := R)) = X ^ p :=
  substAlgHom_X (HasSubst.X_pow (NeZero.ne p))

@[simp]
theorem expand_monomial (d : ℕ) (r : R) :
    expand p (monomial d r) = monomial (p * d) r := by
  simp [expand, monomial, MvPowerSeries.expand_monomial]

@[simp]
theorem expand_one : expand 1 = AlgHom.id R (PowerSeries R) := by
  simp [expand]

theorem expand_one_apply (f : PowerSeries R) : expand 1 f = f := by simp

@[simp]
theorem map_expand (f : R →+* S) (φ : PowerSeries R) :
    map f (expand p φ) = expand p (map f φ) := by
  simp [map, expand, MvPowerSeries.map_expand]

theorem expand_subst {f : MvPowerSeries τ S} (hf : HasSubst f) (φ : PowerSeries S) :
    (subst f φ).expand p = subst (f.expand p) φ := by
  rw [PowerSeries.subst, MvPowerSeries.expand_subst _ (HasSubst.const hf) (φ := φ),
    PowerSeries.subst]

/- TODO : In the original file of multivariate polynomial, there are two theorems about rename
here, but we don't have rename for multivariate power series. And for `eval₂Hom`, `eval₂`
and `aeval`, the expression does not look good. -/

variable (φ : PowerSeries R)

@[simp]
theorem coeff_expand_mul (m : ℕ) :
    (expand p φ).coeff (p * m) = φ.coeff m := by
  rw [coeff, coeff, expand, ← smul_eq_mul, ← Finsupp.smul_single, MvPowerSeries.coeff_expand_smul]

@[simp]
theorem constantCoeff_expand (φ : PowerSeries R) :
    (φ.expand p).constantCoeff = φ.constantCoeff := by
  conv_lhs => rw [← coeff_zero_eq_constantCoeff, ← mul_zero p, coeff_expand_mul]
  simp

theorem coeff_expand_of_not_dvd {m : ℕ} (h : ¬ p ∣ m) :
    (expand p φ).coeff m = 0 := by
  rw [coeff, expand, MvPowerSeries.coeff_expand_of_not_dvd p (i := ())]
  simpa

theorem support_expand_subset :
    (expand p φ).support ⊆ φ.support.image (p • ·) := by
  rw [expand, MvPowerSeries.support_expand]

theorem support_expand :
    (expand p φ).support = φ.support.image (p • ·) := by
  rw [expand, MvPowerSeries.support_expand]

theorem coeff_expand {n : ℕ} :
    (φ.expand p).coeff n = if p ∣ n then φ.coeff (n / p) else 0 := by
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    rw [hq, coeff_expand_mul, Nat.mul_div_cancel_left _ (NeZero.pos p)]
  exact coeff_expand_of_not_dvd p _ h

@[simp]
theorem order_expand : (φ.expand p).order = p • φ.order := by
  simp_rw [expand, order_eq_order, MvPowerSeries.order_expand p φ]

section ExpChar

variable [ExpChar R p]

omit [NeZero p]

theorem map_frobenius_expand {f : R⟦X⟧} :
    haveI : NeZero p := ⟨expChar_ne_zero R p⟩
    (f.expand p).map (frobenius R p) = f ^ p := by
  rw [expand, map, MvPowerSeries.map_frobenius_expand p]

theorem map_iterateFrobenius_expand (f : R⟦X⟧) (n : ℕ) :
    haveI : NeZero p := ⟨expChar_ne_zero R p⟩
    map (iterateFrobenius R p n) (expand (p ^ n) f) = f ^ p ^ n := by
  rw [expand, map, MvPowerSeries.map_iterateFrobenius_expand p]

theorem _root_.FiniteField.PowerSeries.expand_card {K : Type*} [Field K] [Fintype K] (f : K⟦X⟧) :
    f.expand (Fintype.card K) = f ^ (Fintype.card K) := by
  rw [expand, FiniteField.MvPowerSeries.expand_card]

end ExpChar

end PowerSeries
