/-
Copyright (c) 2024 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.SimpleModule.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Fractional ideal norms

This file defines the absolute ideal norm of a fractional ideal `I : FractionalIdeal R⁰ K` where
`K` is a fraction field of `R`. The norm is defined as the extension by multiplicativity of
`Ideal.absNorm` to fractional ideals. The theorem `FractionalIdeal.absNorm_eq` gives the formula
`FractionalIdeal.absNorm I = Ideal.absNorm I.num / |Algebra.norm ℤ I.den|`, where `I.num` is an
ideal of `R` and `I.den` an element of `R⁰` such that `I.den • I = I.num`.

## Main definitions and results

* `FractionalIdeal.absNorm`: the norm as a zero-preserving morphism with values in `ℚ`.
* `FractionalIdeal.absNorm_eq_div_of_mul_eq`: if `J₀ * I = I₀`, where `I₀` and `J₀` are
  ideals of `R` and `J₀ ≠ ⊥`, then the norm of `I` is `Ideal.absNorm I₀ / Ideal.absNorm J₀`.
* `FractionalIdeal.absNorm_eq'`: the value of the norm does not depend on the choice of
  `I.num` and `I.den`.
* `FractionalIdeal.abs_det_basis_change`: the norm is given by the determinant
  of the basis change matrix.
* `FractionalIdeal.absNorm_span_singleton`: the norm of a principal fractional ideal is the
  norm of its generator
-/

@[expose] public section

open Module
open scoped Pointwise nonZeroDivisors

namespace FractionalIdeal
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K]

section HasFiniteQuotients

variable [Ring.HasFiniteQuotients R]

/-- The absolute norm of a fractional ideal, extending by multiplicativity the absolute norm of
ideals. -/
noncomputable def absNorm : FractionalIdeal R⁰ K →*₀ ℚ :=
  (localizationMap R⁰ K le_rfl).liftGroupWithZero ((Nat.castRingHom ℚ : ℕ →*₀ ℚ).comp Ideal.absNorm)
    (by
      rintro I ⟨x, rfl⟩
      simp [nonZeroDivisors.ne_zero x.prop])

@[simp]
theorem coeIdeal_absNorm (I₀ : Ideal R) :
    absNorm (I₀ : FractionalIdeal R⁰ K) = Ideal.absNorm I₀ :=
  Submonoid.LocalizationMap.liftGroupWithZero_eq _ _ _ I₀

theorem absNorm_eq_div_of_mul_eq {I : FractionalIdeal R⁰ K} {I₀ J₀ : Ideal R} (hJ₀ : J₀ ≠ ⊥)
    (h : (J₀ : FractionalIdeal R⁰ K) * I = I₀) :
    absNorm I = Ideal.absNorm I₀ / Ideal.absNorm J₀ := by
  rw [eq_div_iff (by simpa), ← coeIdeal_absNorm (K := K), ← coeIdeal_absNorm (K := K), mul_comm,
    ← map_mul, h]

theorem absNorm_eq_absNorm_span' {I : FractionalIdeal R⁰ K} (a : R⁰) (I₀ : Ideal R)
    (h : a • (I : Submodule R K) = Submodule.map (Algebra.linearMap R K) I₀) :
    absNorm I = (Ideal.absNorm I₀ : ℚ) / (Ideal.absNorm (Ideal.span {(a : R)}) : ℚ) := by
  rw [absNorm_eq_div_of_mul_eq (I₀ := I₀) (J₀ := Ideal.span {(a : R)}) (by simp)]
  rwa [← coeToSubmodule_inj, coeToSubmodule_mul, coeIdeal_span_singleton,
    coeToSubmodule_spanSingleton, Submodule.span_singleton_mul, IsScalarTower.algebraMap_smul]

theorem absNorm_eq_absNorm_span (I : FractionalIdeal R⁰ K) :
    absNorm I = (Ideal.absNorm I.num : ℚ) / (Ideal.absNorm (Ideal.span {(I.den : R)}) : ℚ) :=
  absNorm_eq_absNorm_span' I.den I.num I.den_mul_self_eq_num

theorem absNorm_nonneg (I : FractionalIdeal R⁰ K) : 0 ≤ absNorm I := by
  rw [absNorm_eq_absNorm_span]
  positivity

theorem absNorm_bot : absNorm (⊥ : FractionalIdeal R⁰ K) = 0 := by
  simp

theorem absNorm_one : absNorm (1 : FractionalIdeal R⁰ K) = 1 := by
  simp

theorem absNorm_eq_zero_iff {I : FractionalIdeal R⁰ K} :
    absNorm I = 0 ↔ I = 0 := by
  obtain ⟨I₀, J, rfl⟩ := (localizationMap R⁰ K le_rfl).mk'_surjective I
  rw [absNorm, Submonoid.LocalizationMap.liftGroupWithZero_mk'_eq_zero_iff,
    Submonoid.LocalizationMap.mk'_eq_iff_eq_mul, zero_mul, localizationMap_apply,
    MonoidWithZeroHom.comp_apply, RingHom.coe_toMonoidWithZeroHom, Nat.coe_castRingHom,
    Rat.natCast_eq_zero_iff, Ideal.absNorm_eq_zero_iff, coeIdeal_eq_zero' le_rfl]

end HasFiniteQuotients

variable [Module.Free ℤ R] [Module.Finite ℤ R]

-- A module-finite `ℤ`-algebra has finite quotients; declared locally so that the results below
-- can be deduced from the ones above.
local instance : Ring.HasFiniteQuotients R := .of_module_finite ℤ R

theorem absNorm_eq' {I : FractionalIdeal R⁰ K} (a : R⁰) (I₀ : Ideal R)
    (h : a • (I : Submodule R K) = Submodule.map (Algebra.linearMap R K) I₀) :
    absNorm I = (Ideal.absNorm I₀ : ℚ) / |Algebra.norm ℤ (a : R)| := by
  rw [absNorm_eq_absNorm_span' a I₀ h, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem absNorm_eq (I : FractionalIdeal R⁰ K) :
    absNorm I = (Ideal.absNorm I.num : ℚ) / |Algebra.norm ℤ (I.den : R)| :=
  absNorm_eq' I.den I.num I.den_mul_self_eq_num

@[deprecated "This lemma is of no use anymore: it was only used in the proof of \
  `FractionalIdeal.absNorm_eq'`." (since := "2026-12-07")]
theorem absNorm_div_norm_eq_absNorm_div_norm {I : FractionalIdeal R⁰ K} (a : R⁰) (I₀ : Ideal R)
    (h : a • (I : Submodule R K) = Submodule.map (Algebra.linearMap R K) I₀) :
    (Ideal.absNorm I.num : ℚ) / |Algebra.norm ℤ (I.den : R)| =
      (Ideal.absNorm I₀ : ℚ) / |Algebra.norm ℤ (a : R)| :=
  (absNorm_eq I).symm.trans (absNorm_eq' a I₀ h)

section IsLocalization

variable [Algebra ℚ K]

theorem abs_det_basis_change {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ R)
    (I : FractionalIdeal R⁰ K) (bI : Basis ι ℤ I) :
    |(b.localizationLocalization ℚ ℤ⁰ K).det ((↑) ∘ bI)| = absNorm I := by
  have : IsDomain K := IsFractionRing.isDomain R
  let b₀ : Basis ι ℚ K := b.localizationLocalization ℚ ℤ⁰ K
  let bI.num : Basis ι ℤ I.num := bI.map
      ((equivNum (nonZeroDivisors.coe_ne_zero _)).restrictScalars ℤ)
  rw [absNorm_eq, ← Ideal.natAbs_det_basis_change b I.num bI.num, Nat.cast_natAbs, Int.cast_abs,
    Int.cast_abs, Basis.det_apply, Basis.det_apply]
  change _ = |algebraMap ℤ ℚ _| / _
  rw [RingHom.map_det, show RingHom.mapMatrix (algebraMap ℤ ℚ) (b.toMatrix ((↑) ∘ bI.num)) =
      b₀.toMatrix ((algebraMap R K (den I : R)) • ((↑) ∘ bI)) by
    ext : 2
    simp_rw [bI.num, RingHom.mapMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply,
      ← Basis.localizationLocalization_repr_algebraMap ℚ ℤ⁰ K, Function.comp_apply,
      Basis.map_apply, LinearEquiv.restrictScalars_apply, equivNum_apply, Submonoid.smul_def,
      Algebra.smul_def]
    rfl]
  rw [Basis.toMatrix_smul, Matrix.det_mul, abs_mul, ← Algebra.norm_eq_matrix_det,
    Algebra.norm_localization ℤ ℤ⁰, show (Algebra.norm ℤ (den I : R) : ℚ) =
    algebraMap ℤ ℚ (Algebra.norm ℤ (den I : R)) by rfl, mul_div_assoc, mul_div_cancel₀ _ (by
    rw [ne_eq, abs_eq_zero, IsFractionRing.to_map_eq_zero_iff, Algebra.norm_eq_zero_iff_of_basis b]
    exact nonZeroDivisors.coe_ne_zero _)]

variable (R) in
@[simp]
theorem absNorm_span_singleton (x : K) :
    absNorm (spanSingleton R⁰ x) = |(Algebra.norm ℚ x)| := by
  obtain ⟨d, ⟨r, hr⟩⟩ := IsLocalization.exists_integer_multiple R⁰ x
  rw [absNorm_eq' d (Ideal.span {r})]
  · rw [div_eq_iff (by simp), Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      show ((Algebra.norm ℤ _) : ℚ) = algebraMap ℤ ℚ (Algebra.norm ℤ _) by rfl,
      ← Algebra.norm_localization ℤ ℤ⁰ (Sₘ := K), hr, Algebra.smul_def, map_mul, abs_mul, mul_comm,
      Int.cast_abs, show ((Algebra.norm ℤ _) : ℚ) = algebraMap ℤ ℚ (Algebra.norm ℤ _) by rfl,
      ← Algebra.norm_localization ℤ ℤ⁰ (Sₘ := K)]
  · rw [Submodule.map_span, Set.image_singleton, Algebra.linearMap_apply, hr, Submonoid.smul_def,
      coeToSubmodule_spanSingleton, Submodule.smul_span, Set.smul_set_singleton]

end IsLocalization

end FractionalIdeal
