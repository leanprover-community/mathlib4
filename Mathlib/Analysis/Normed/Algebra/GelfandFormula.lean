/-
Copyright (c) 2021 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Mul

import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Gelfand's formula and other results on the spectrum in complex Banach algebras

This file contains results on the spectrum of elements in a complex Banach algebra, including
*Gelfand's formula* and the *Gelfand-Mazur theorem* and the fact that every element in a
complex Banach algebra has nonempty spectrum.

We establish Gelfand's formula even for non-unital algebras.

## Main results

* `spectralRadius_le_gelfandRadius`: the spectral radius is at most the Gelfand radius, over any
  normed field. Over `ℂ` this is an equality, see `spectralRadius_eq_gelfandRadius`.
* `hasDerivAt_resolvent_const_left`: the resolvent function is differentiable on the
  resolvent set.
* `eNorm_pow_rPow_tendsto_nhds_spectralRadius`: Gelfand's formula for the
  spectral radius in Banach algebras over `ℂ`.
* `eNorm_mul_left_iterate_rPow_tendsto_nhds_spectralRadius`,
  `norm_mul_left_iterate_rPow_tendsto_nhds_spectralRadius`: Gelfand's formula for the
  spectral radius in non-unital Banach algebras over `ℂ`.
* `Complex.nonempty_spectrum`: the spectrum of any element in a complex Banach algebra is nonempty.
* `NormedRing.algEquivComplexOfComplete`: *Gelfand-Mazur theorem* For a complex
  Banach division algebra, the natural `algebraMap ℂ A` is an algebra isomorphism whose inverse
  is given by selecting the (unique) element of `spectrum ℂ a`

## Implementation notes

Note that it is important here that the complex analysis files are privately imported, since the
material proven here gets used in contexts that have nothing to do with complex analysis
(i.e. C⋆-algebras, etc).
-/

@[expose] public section

variable {𝕜 A : Type*}

open scoped NNReal Topology Ring
open Filter ENNReal

section

variable [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A]

variable (𝕜) in
/-- The spectral radius is at most the Gelfand radius. When `𝕜 := ℂ`, this holds with equality,
see `spectralRadius_eq_gelfandRadius`. -/
theorem spectralRadius_le_gelfandRadius (a : A) :
    spectralRadius 𝕜 a ≤ ENNReal.ofReal (gelfandRadius a) := by
  refine (spectralRadius_le_liminf_pow_eNorm_rPow_one_div 𝕜 a).trans_eq (Tendsto.liminf_eq ?_)
  simpa [← ofReal_rpow_of_nonneg] using tendsto_ofReal (tendsto_gelfandRadius a)

variable (𝕜) in
/-- The spectral radius as a real number is at most the Gelfand radius. When `𝕜 := ℂ`, this holds
with equality, see `toReal_spectralRadius_eq_gelfandRadius`. -/
theorem toReal_spectralRadius_le_gelfandRadius (a : A) :
    (spectralRadius 𝕜 a).toReal ≤ gelfandRadius a :=
  toReal_le_of_le_ofReal (gelfandRadius_nonneg a) (spectralRadius_le_gelfandRadius 𝕜 a)

theorem mem_resolventSet_of_gelfandRadius_lt {k : 𝕜} {a : A} (h : gelfandRadius a < ‖k‖) :
    k ∈ resolventSet 𝕜 a := by
  refine spectrum.mem_resolventSet_of_spectralRadius_lt ?_
  grw [spectralRadius_le_gelfandRadius, ← ofReal_norm]
  exact (ofReal_lt_ofReal_iff_of_nonneg (gelfandRadius_nonneg a)).mpr h

theorem spectrum.norm_le_gelfandRadius_of_mem {k : 𝕜} {a : A} (hk : k ∈ spectrum 𝕜 a) :
    ‖k‖ ≤ gelfandRadius a :=
  le_of_not_gt fun h ↦ hk (mem_resolventSet_of_gelfandRadius_lt h)

variable (𝕜) in
theorem spectrum.subset_closedBall_gelfandRadius (a : A) :
    spectrum 𝕜 a ⊆ Metric.closedBall 0 (gelfandRadius a) :=
  fun _ hk ↦ mem_closedBall_zero_iff.mpr (norm_le_gelfandRadius_of_mem hk)

end

section NonTriviallyNormedField

variable [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [HasSummableGeomSeries A]

theorem hasDerivAt_resolvent_const_left {a : A} {k : 𝕜} (hk : k ∈ resolventSet 𝕜 a) :
    HasDerivAt (resolvent a) (-resolvent a k ^ 2) k := by
  have H₁ : HasFDerivAt Ring.inverse _ (algebraMap 𝕜 A k - a) :=
    hasFDerivAt_ringInverse (𝕜 := 𝕜) hk.unit
  have H₂ : HasDerivAt (fun k => algebraMap 𝕜 A k - a) 1 k := by
    simpa using! (Algebra.linearMap 𝕜 A).hasDerivAt.sub_const a
  simpa [resolvent, sq, hk.unit_spec, ← Ring.inverse_unit hk.unit] using! H₁.comp_hasDerivAt k H₂

@[deprecated (since := "2026-12-17")]
protected alias spectrum.hasDerivAt_resolvent_const_left := hasDerivAt_resolvent_const_left

theorem hasFDerivAt_resolvent {a : A} {k : 𝕜} (hk : k ∈ resolventSet 𝕜 a) :
    HasFDerivAt (resolvent · k)
      (((ContinuousLinearMap.mulLeftRight 𝕜 A) (resolvent a k)) (resolvent a k)) a := by
  have H₁ : HasFDerivAt Ring.inverse _ (algebraMap 𝕜 A k - a) :=
    hasFDerivAt_ringInverse (𝕜 := 𝕜) hk.unit
  have H₂ : HasFDerivAt (fun a => algebraMap 𝕜 A k - a) (- .id 𝕜 A) a := by
    simpa using! (hasFDerivAt_const _ a).sub (hasFDerivAt_id a)
  simpa [spectrum.resolvent_eq hk] using! H₁.comp a H₂

@[deprecated (since := "2026-12-17")]
protected alias spectrum.hasFDerivAt_resolvent := hasFDerivAt_resolvent

end NonTriviallyNormedField

theorem hasDerivAt_resolvent_const_right [NontriviallyNormedField 𝕜] [NontriviallyNormedField A]
    [NormedAlgebra 𝕜 A] {a : A} {k : 𝕜} (hk : k ∈ resolventSet 𝕜 a) :
    HasDerivAt (resolvent · k) (resolvent a k ^ 2) a := by
  convert! hasFDerivAt_resolvent (𝕜 := A) hk |>.hasDerivAt
  simp [resolvent, pow_two]

@[deprecated (since := "2026-12-17")]
protected alias spectrum.hasDerivAt_resolvent_const_right := hasDerivAt_resolvent_const_right

open ENNReal in
/-- In a Banach algebra `A` over `𝕜`, for `a : A` the function `fun z ↦ (1 - z • a)⁻¹` is
differentiable on any closed ball centered at zero of radius `r < (spectralRadius 𝕜 a)⁻¹`. -/
theorem differentiableOn_inverse_one_sub_smul [NontriviallyNormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A] {a : A} {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < (spectralRadius 𝕜 a)⁻¹) :
    DifferentiableOn 𝕜 (fun z : 𝕜 => (1 - z • a)⁻¹ʳ) (Metric.closedBall 0 r) := by
  intro z z_mem
  apply DifferentiableAt.differentiableWithinAt
  have hu : IsUnit (1 - z • a) := by
    refine isUnit_one_sub_smul_of_lt_inv_spectralRadius (lt_of_le_of_lt (coe_mono ?_) hr)
    simpa only [norm_toNNReal, Real.toNNReal_coe] using
      Real.toNNReal_mono (mem_closedBall_zero_iff.mp z_mem)
  have H₁ : Differentiable 𝕜 fun w : 𝕜 => 1 - w • a := (differentiable_id.smul_const a).const_sub 1
  exact DifferentiableAt.comp z (differentiableAt_inverse hu) H₁.differentiableAt

@[deprecated (since := "2026-12-17")]
protected alias spectrum.differentiableOn_inverse_one_sub_smul :=
  differentiableOn_inverse_one_sub_smul

section Unital

variable [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

open ContinuousMultilinearMap in
/-- The `limsup` relationship for the spectral radius used to prove `gelfand_formula`. -/
theorem limsup_norm_pow_rPow_le_spectralRadius (a : A) :
    limsup (fun n : ℕ => ‖a ^ n‖ₑ ^ (1 / n : ℝ)) atTop ≤ spectralRadius ℂ a := by
  refine ENNReal.inv_le_inv.mp (le_of_forall_pos_nnreal_lt fun r r_pos r_lt ↦ ?_)
  simp_rw [inv_limsup, ← one_div]
  let p : FormalMultilinearSeries ℂ ℂ A := fun n ↦ .mkPiRing ℂ (Fin n) (a ^ n)
  calc
    r ≤ p.radius :=
      have H₁ := (differentiableOn_inverse_one_sub_smul r_lt).hasFPowerSeriesOnBall r_pos
      ((hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ a).exchange_radius H₁).r_le
    _ = liminf (fun n : ℕ ↦ 1 / ‖a ^ n‖ₑ ^ (1 / n : ℝ)) atTop := by
      simp only [p, p.radius_eq_liminf, ← norm_toNNReal, norm_mkPiRing]
      congr with n
      rw [norm_toNNReal, ← rpow_ofNNReal (by positivity), ← eNorm_eq_nnNorm]

@[deprecated (since := "2026-12-28")]
alias limsup_pow_eNorm_pow_one_div_le_spectralRadius :=
  limsup_norm_pow_rPow_le_spectralRadius

@[deprecated limsup_norm_pow_rPow_le_spectralRadius +typeChanged (since := "2026-12-17")]
theorem spectrum.limsup_pow_nnNorm_pow_one_div_le_spectralRadius (a : A) :
    limsup (fun n : ℕ => (‖a ^ n‖₊ : ℝ≥0∞) ^ (1 / n : ℝ)) atTop ≤ spectralRadius ℂ a :=
  limsup_norm_pow_rPow_le_spectralRadius a

@[deprecated limsup_norm_pow_rPow_le_spectralRadius +typeChanged (since := "2026-10-31")]
alias spectrum.limsup_pow_nnnorm_pow_one_div_le_spectralRadius :=
  spectrum.limsup_pow_nnNorm_pow_one_div_le_spectralRadius

end Unital

section NonUnital

variable [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]

open WithLp Unitization in
theorem limsup_norm_mul_left_iterate_rPow_le_spectralRadius (a : A) :
    limsup (fun n : ℕ ↦ ‖(a * ·)^[n] a‖ₑ ^ (1 / (n + 1) : ℝ)) atTop ≤ spectralRadius ℂ a := by
  let (eq := he) e := (unitizationAlgEquiv ℂ).symm.toNonUnitalAlgHom.comp (inrNonUnitalAlgHom ℂ A)
  convert limsup_nat_add (_ : ℕ → ℝ≥0∞) 1 ▸ limsup_norm_pow_rPow_le_spectralRadius (e a)
    using 3
  · rw [he, ← mul_left_iterate_apply_self, ← map_mul_left_iterate]
    simp [unitization_eNorm_inr]
  · simp [-unitizationAlgEquiv_symm_apply, e]

/-- *Gelfand's formula*: Given an element `a : A` of a non-unital complex Banach algebra, the
`spectralRadius` of `a` is the limit of the sequence `‖(a * ·)^[n] a‖ₑ ^ (1 / (n + 1))`. -/
theorem eNorm_mul_left_iterate_rPow_tendsto_nhds_spectralRadius (a : A) :
    Tendsto (fun n : ℕ ↦ ‖(a * ·)^[n] a‖ₑ ^ (1 / (n + 1) : ℝ)) atTop
      (𝓝 (spectralRadius ℂ a)) :=
  tendsto_of_le_liminf_of_limsup_le
    (spectralRadius_le_liminf_norm_mul_left_iterate_rPow ℂ a)
    (limsup_norm_mul_left_iterate_rPow_le_spectralRadius a)

/-- *Gelfand's formula*: Given an element `a : A` of a non-unital complex Banach algebra, the
`spectralRadius` of `a` is the limit of the sequence `‖(a * ·)^[n] a‖ ^ (1 / (n + 1))`. -/
theorem norm_mul_left_iterate_rPow_tendsto_nhds_spectralRadius (a : A) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖(a * ·)^[n] a‖ ^ (1 / (n + 1) : ℝ))) atTop
      (𝓝 (spectralRadius ℂ a)) := by
  convert eNorm_mul_left_iterate_rPow_tendsto_nhds_spectralRadius a using 2
  rw [← ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ofReal_norm]

end NonUnital

section Unital

variable [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- *Gelfand's formula*: Given an element `a : A` of a complex Banach algebra, the
`spectralRadius` of `a` is the limit of the sequence `‖a ^ n‖ₑ ^ (1 / n)`. -/
theorem eNorm_pow_rPow_tendsto_nhds_spectralRadius (a : A) :
    Tendsto (fun n : ℕ => ‖a ^ n‖ₑ ^ (1 / n : ℝ)) atTop (𝓝 (spectralRadius ℂ a)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [mul_left_iterate_apply_self, Nat.cast_add, Nat.cast_one] using
    eNorm_mul_left_iterate_rPow_tendsto_nhds_spectralRadius a

@[deprecated (since := "2026-12-28")]
alias pow_eNorm_pow_one_div_tendsto_nhds_spectralRadius :=
  eNorm_pow_rPow_tendsto_nhds_spectralRadius

@[deprecated eNorm_pow_rPow_tendsto_nhds_spectralRadius +typeChanged (since := "2026-12-17")]
theorem spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (a : A) :
    Tendsto (fun n : ℕ => (‖a ^ n‖₊ : ℝ≥0∞) ^ (1 / n : ℝ)) atTop (𝓝 (spectralRadius ℂ a)) :=
  eNorm_pow_rPow_tendsto_nhds_spectralRadius a

@[deprecated eNorm_pow_rPow_tendsto_nhds_spectralRadius +typeChanged (since := "2026-10-31")]
alias spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius :=
  spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius

alias gelfand_formula := eNorm_pow_rPow_tendsto_nhds_spectralRadius

@[deprecated gelfand_formula +typeChanged (since := "2026-12-17")]
protected alias spectrum.gelfand_formula :=
  spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius

/-- *Gelfand's formula*: Given an element `a : A` of a complex Banach algebra, the
`spectralRadius` of `a` is the limit of the sequence `‖a ^ n‖ ^ (1 / n)`.

This is the same as `eNorm_pow_rPow_tendsto_nhds_spectralRadius` but for `norm`
instead of `eNorm`. -/
theorem norm_pow_rPow_tendsto_nhds_spectralRadius (a : A) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (‖a ^ n‖ ^ (1 / n : ℝ))) atTop
      (𝓝 (spectralRadius ℂ a)) := by
  convert eNorm_pow_rPow_tendsto_nhds_spectralRadius a using 2
  rw [← ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  simp

@[deprecated (since := "2026-12-28")]
alias pow_norm_pow_one_div_tendsto_nhds_spectralRadius :=
  norm_pow_rPow_tendsto_nhds_spectralRadius

@[deprecated (since := "2026-12-17")]
protected alias spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius :=
  norm_pow_rPow_tendsto_nhds_spectralRadius

/-- *Gelfand's formula*: Given an element `a : A` of a complex Banach algebra, the
`spectralRadius` of `a` is the limit of the sequence `‖a ^ n‖ ^ (1 / n)`. -/
theorem spectralRadius_eq_gelfandRadius (a : A) :
    spectralRadius ℂ a = ENNReal.ofReal (gelfandRadius a) :=
  tendsto_nhds_unique (by simpa using norm_pow_rPow_tendsto_nhds_spectralRadius a)
    (tendsto_ofReal (tendsto_gelfandRadius a))

/-- **Gelfand's formula**: Given an element `a : A` of a complex Banach algebra, the
`spectralRadius` of `a` as a real number is the limit of the sequence `‖a ^ n‖ ^ (1 / n)`. -/
theorem toReal_spectralRadius_eq_gelfandRadius (a : A) :
    (spectralRadius ℂ a).toReal = gelfandRadius a := by
  rw [spectralRadius_eq_gelfandRadius, toReal_ofReal (gelfandRadius_nonneg a)]

@[deprecated (since := "2026-12-17")]
protected alias spectrum.spectralRadius_eq_gelfandRadius := spectralRadius_eq_gelfandRadius

section Nontrivial

variable [Nontrivial A]

/-- In a (nontrivial) complex Banach algebra, every element has nonempty spectrum. -/
theorem Complex.nonempty_spectrum (a : A) : (spectrum ℂ a).Nonempty := by
  /- Suppose `σ a = ∅`, then resolvent set is `ℂ`, any `(z • 1 - a)` is a unit, and `resolvent a`
    is differentiable on `ℂ`. -/
  by_contra! h
  have H₀ : resolventSet ℂ a = Set.univ := by rwa [spectrum, Set.compl_empty_iff] at h
  have H₁ : Differentiable ℂ fun z : ℂ => resolvent a z := fun z =>
    hasDerivAt_resolvent_const_left (H₀.symm ▸ Set.mem_univ z : z ∈ resolventSet ℂ a)
      |>.differentiableAt
  /- Since `resolvent a` tends to zero at infinity, by Liouville's theorem `resolvent a = 0`,
  which contradicts that `resolvent a z` is invertible. -/
  have H₃ := H₁.apply_eq_of_tendsto_cocompact 0 <| by
    simpa [Metric.cobounded_eq_cocompact] using resolvent_tendsto_cobounded a (𝕜 := ℂ)
  exact not_isUnit_zero <| H₃ ▸ (spectrum.isUnit_resolvent.mp <| H₀.symm ▸ Set.mem_univ 0)

@[deprecated (since := "2026-12-17")]
protected alias spectrum.nonempty := Complex.nonempty_spectrum

/-- In a complex Banach algebra, the spectral radius is always attained by some element of the
spectrum. -/
theorem exists_eNorm_spectrum_eq_spectralRadius (a : A) :
    ∃ z ∈ spectrum ℂ a, ‖z‖ₑ = spectralRadius ℂ a :=
  exists_eNorm_spectrum_eq_spectralRadius_of_nonempty (Complex.nonempty_spectrum a)

@[deprecated (since := "2026-10-31")]
alias spectrum.exists_nnnorm_eq_spectralRadius := exists_eNorm_spectrum_eq_spectralRadius
@[deprecated (since := "2026-11-10")]
alias spectrum.exists_nnNorm_eq_spectralRadius := exists_eNorm_spectrum_eq_spectralRadius
@[deprecated (since := "2026-12-17")]
alias spectrum.exists_eNorm_eq_spectralRadius := exists_eNorm_spectrum_eq_spectralRadius

/-- In a complex Banach algebra, if every element of the spectrum has norm strictly less than
`r : ℝ≥0`, then the spectral radius is also strictly less than `r`. -/
theorem spectralRadius_lt_of_forall_mem_spectrum_lt (a : A) {r : ℝ≥0}
    (hr : ∀ z ∈ spectrum ℂ a, ‖z‖ₑ < r) : spectralRadius ℂ a < r :=
  spectralRadius_lt_of_forall_lt_of_nonempty (Complex.nonempty_spectrum a) hr

@[deprecated (since := "2026-12-17")]
protected alias spectrum.spectralRadius_lt_of_forall_lt :=
  spectralRadius_lt_of_forall_mem_spectrum_lt

open Polynomial in
omit [Nontrivial A] in
/-- The *spectral mapping theorem* for polynomials in a Banach algebra over `ℂ`. -/
theorem spectrum.map_polynomial_aeval (a : A) (p : ℂ[X]) :
    spectrum ℂ (aeval a p) = (fun k => eval k p) '' spectrum ℂ a := by
  nontriviality A
  exact map_polynomial_aeval_of_nonempty a p (Complex.nonempty_spectrum a)

open Polynomial in
omit [Nontrivial A] in
/-- A specialization of the spectral mapping theorem for polynomials in a Banach algebra over `ℂ`
to monic monomials. -/
protected theorem spectrum.map_pow (a : A) (n : ℕ) :
    spectrum ℂ (a ^ n) = (· ^ n) '' spectrum ℂ a := by
  simpa only [aeval_X_pow, eval_X_pow] using map_polynomial_aeval a (X ^ n)

end Nontrivial

omit [CompleteSpace A] in
theorem algebraMap_eq_of_mem_spectrum (hA : ∀ {a : A}, IsUnit a ↔ a ≠ 0) {a : A} {z : ℂ}
    (h : z ∈ spectrum ℂ a) : algebraMap ℂ A z = a := by
  rwa [spectrum.mem_iff, hA, Classical.not_not, sub_eq_zero] at h

@[deprecated (since := "2026-12-17")]
alias spectrum.algebraMap_eq_of_mem := algebraMap_eq_of_mem_spectrum

/-- *Gelfand-Mazur theorem*: For a complex Banach division algebra, the natural `algebraMap ℂ A`
is an algebra isomorphism whose inverse is given by selecting the (unique) element of
`spectrum ℂ a`. In addition, `algebraMap_isometry` guarantees this map is an isometry.

Note: because `NormedDivisionRing` requires the field `norm_mul : ∀ a b, ‖a * b‖ = ‖a‖ * ‖b‖`, we
don't use this type class and instead opt for a `NormedRing` in which the nonzero elements are
precisely the units. This allows for the application of this isomorphism in broader contexts, e.g.,
to the quotient of a complex Banach algebra by a maximal ideal. In the case when `A` is actually a
`NormedDivisionRing`, one may fill in the argument `hA` with the lemma `isUnit_iff_ne_zero`.
-/
@[simps]
noncomputable def NormedRing.algEquivComplexOfComplete (hA : ∀ {a : A}, IsUnit a ↔ a ≠ 0) :
    ℂ ≃ₐ[ℂ] A :=
  let nt : Nontrivial A := ⟨⟨1, 0, hA.mp ⟨⟨1, 1, mul_one _, mul_one _⟩, rfl⟩⟩⟩
  { Algebra.ofId ℂ A with
    toFun := algebraMap ℂ A
    invFun := fun a => (@Complex.nonempty_spectrum _ _ _ _ nt a).some
    left_inv := fun z => by
      simpa only [@spectrum.scalar_eq _ _ _ _ _ nt _] using!
        (@Complex.nonempty_spectrum _ _ _ _ nt <| algebraMap ℂ A z).some_mem
    right_inv := fun a =>
      algebraMap_eq_of_mem_spectrum (@hA) (@Complex.nonempty_spectrum _ _ _ _ nt a).some_mem }

end Unital
