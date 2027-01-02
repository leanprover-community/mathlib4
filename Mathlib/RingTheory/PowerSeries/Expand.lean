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
for some nonzero natural number `n`. When `n = 0`, we use the junk value `C ∘ constantCoeff`.
This operation is called `PowerSeries.expand` and it is an algebra homomorphism.

## Main declaration

* `PowerSeries.expand`: expand a power series by a nonzero factor of p,
  so `∑ aₙ xⁿ` becomes `∑ aₙ xⁿᵖ`.
-/

@[expose] public section

namespace PowerSeries

variable {τ R S : Type*} [CommRing R] [CommRing S] (p : ℕ)

/--
Expand the power series by a factor of p, so `∑ aₙ xⁿ` becomes `∑ aₙ xⁿᵖ`. When `p = 0`, this takes
the junk value `φ ↦ C (constantCoeff φ)`.

See also `MvPowerSeries.expand`.
-/
noncomputable def expand : PowerSeries R →ₐ[R] PowerSeries R :=
  MvPowerSeries.expand p

theorem expand_apply (hp : p ≠ 0) (f : PowerSeries R) : expand p f = subst (X ^ p) f := by
  simp [expand, MvPowerSeries.expand_of_ne_zero p hp, subst, X]

@[simp]
theorem expand_zero_apply (f : PowerSeries R) : expand 0 f = C (constantCoeff f) :=
  MvPowerSeries.expand_zero_apply f

theorem expand_C (r : R) : expand p (C r : PowerSeries R) = C r := by
  conv_lhs => rw [← mul_one (C r), ← smul_eq_C_mul, expand, AlgHom.map_smul_of_tower,
    map_one, smul_eq_C_mul, mul_one]

theorem expand_mul_eq_comp (q : ℕ) :
    expand (p * q) = (expand p (R := R)).comp (expand q) := by
  ext1 i
  simp [expand, MvPowerSeries.expand_mul_eq_comp p q]

theorem expand_mul (q : ℕ) (φ : PowerSeries R) :
    φ.expand (p * q) = (φ.expand q).expand p :=
  congr($(expand_mul_eq_comp p q) φ)

theorem expand_smul (a : R) (φ : PowerSeries R) :
    expand p (a • φ) = a • φ.expand p := AlgHom.map_smul_of_tower _ _ _

@[simp]
theorem expand_X (hp : p ≠ 0) : expand p (X (R := R)) = X ^ p :=
  MvPowerSeries.expand_X p hp ()

@[simp]
theorem expand_monomial (hp : p ≠ 0) (d : ℕ) (r : R) :
    expand p (monomial d r) = monomial (p * d) r := by
  simp [expand, monomial, MvPowerSeries.expand_monomial p hp]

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

@[simp]
theorem coeff_expand_mul (hp : p ≠ 0) (φ : PowerSeries R) (m : ℕ) :
    (expand p φ).coeff (p * m) = φ.coeff m := by
  rw [coeff, coeff, expand, ← smul_eq_mul, ← Finsupp.smul_single,
    MvPowerSeries.coeff_expand_smul p hp]

@[simp]
theorem constantCoeff_expand (φ : PowerSeries R) :
    (φ.expand p).constantCoeff = φ.constantCoeff :=
  MvPowerSeries.constantCoeff_expand p φ

theorem coeff_expand_of_not_dvd (φ : PowerSeries R) {m : ℕ} (h : ¬ p ∣ m) :
    (expand p φ).coeff m = 0 := by
  rw [coeff, expand, MvPowerSeries.coeff_expand_of_not_dvd p (i := ())]
  simpa

theorem support_expand_subset (φ : PowerSeries R) :
    (expand p φ).support ⊆ φ.support.image (p • ·) :=
  MvPowerSeries.support_expand_subset p φ

theorem support_expand (hp : p ≠ 0) (φ : PowerSeries R) :
    (expand p φ).support = φ.support.image (p • ·) := by
  rw [expand, MvPowerSeries.support_expand p hp]

theorem coeff_expand (φ : PowerSeries R) {n : ℕ} :
    (φ.expand p).coeff n = if p ∣ n then φ.coeff (n / p) else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rw [coeff_expand_mul p hp, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
  exact coeff_expand_of_not_dvd p _ h

@[simp]
theorem order_expand (hp : p ≠ 0) (φ : PowerSeries R) : (φ.expand p).order = p • φ.order := by
  simp_rw [expand, order_eq_order, MvPowerSeries.order_expand p hp φ]

section ExpChar

variable [ExpChar R p]

theorem map_frobenius_expand {f : R⟦X⟧} :
    (f.expand p).map (frobenius R p) = f ^ p := by
  rw [expand, map, MvPowerSeries.map_frobenius_expand p]

theorem map_iterateFrobenius_expand (f : R⟦X⟧) (n : ℕ) :
    map (iterateFrobenius R p n) (expand (p ^ n) f) = f ^ p ^ n := by
  rw [expand, map, MvPowerSeries.map_iterateFrobenius_expand p]

theorem _root_.FiniteField.PowerSeries.expand_card {K : Type*} [Field K] [Fintype K] (f : K⟦X⟧) :
    f.expand (Fintype.card K) = f ^ (Fintype.card K) := by
  rw [expand, FiniteField.MvPowerSeries.expand_card]

end ExpChar

end PowerSeries
