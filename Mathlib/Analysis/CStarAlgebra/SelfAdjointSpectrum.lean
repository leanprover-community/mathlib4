/-
Copyright (c) 2022 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Complex.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Real.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The spectrum of unitary, selfadjoint and normal elements

## Main statements

* `Unitary.spectrum_subset_circle`: The spectrum of a unitary element is contained in the unit
  sphere in `ℂ`.
* `IsSelfAdjoint.spectralRadius_eq_nnNorm`: The spectral radius of a selfadjoint element is equal
  to its norm.
* `IsStarNormal.spectralRadius_eq_nnNorm`: The spectral radius of a normal element is equal to
  its norm.
* `spectralRadius_toReal_star_self_mul_self_eq_normSq`: The spectral radius of `a⋆ * a` is equal to
  the square of the norm of `a`.
* `IsSelfAdjoint.spectrumRestricts_of_cStarRing`: The spectrum of a selfadjoint element is real.
-/

public section

local postfix:max "⋆" => star

open scoped Topology ENNReal NNReal

open Filter ENNReal spectrum CStarRing NormedSpace

section UnitarySpectrum

variable {𝕜 : Type*} [NormedField 𝕜] {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
  [NormedAlgebra 𝕜 E] [CompleteSpace E]

theorem Unitary.spectrum_subset_circle (u : unitary E) :
    spectrum 𝕜 (u : E) ⊆ Metric.sphere 0 1 := by
  nontriviality E
  refine fun k hk => mem_sphere_zero_iff_norm.mpr (le_antisymm ?_ ?_)
  · simpa only [CStarRing.norm_coe_unitary u] using norm_le_norm_of_mem hk
  · rw [← Unitary.val_toUnits_apply u] at hk
    have hnk := ne_zero_of_mem_of_unit hk
    rw [← inv_inv (Unitary.toUnits u), ← spectrum.map_inv, Set.mem_inv] at hk
    have : ‖k‖⁻¹ ≤ ‖(↑(Unitary.toUnits u)⁻¹ : E)‖ := by
      simpa only [norm_inv] using norm_le_norm_of_mem hk
    simpa using inv_le_of_inv_le₀ (norm_pos_iff.mpr hnk) this

theorem spectrum.subset_circle_of_unitary {u : E} (h : u ∈ unitary E) :
    spectrum 𝕜 u ⊆ Metric.sphere 0 1 :=
  Unitary.spectrum_subset_circle ⟨u, h⟩

theorem spectrum.norm_eq_one_of_unitary {u : E} (hu : u ∈ unitary E)
    ⦃z : 𝕜⦄ (hz : z ∈ spectrum 𝕜 u) : ‖z‖ = 1 := by
  simpa using spectrum.subset_circle_of_unitary hu hz

end UnitarySpectrum

section ComplexScalars

open Complex

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [CompleteSpace A] [NormedAlgebra ℂ A]

theorem IsSelfAdjoint.spectralRadius_eq_nnNorm {a : A} (ha : IsSelfAdjoint a) :
    spectralRadius ℂ a = ‖a‖₊ := by
  have hconst : Tendsto (fun _n : ℕ => (‖a‖₊ : ℝ≥0∞)) atTop _ := tendsto_const_nhds
  refine tendsto_nhds_unique_of_forall ((pow_eNorm_pow_one_div_tendsto_nhds_spectralRadius a).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) hconst fun n ↦ ?_
  rw [Function.comp_apply, eNorm_eq_nnNorm, ha.nnNorm_pow_two_pow, ENNReal.coe_pow, ← rpow_natCast,
    ← rpow_mul]
  simp

@[deprecated (since := "2026-10-31")]
alias IsSelfAdjoint.spectralRadius_eq_nnnorm := IsSelfAdjoint.spectralRadius_eq_nnNorm

/-- In a C⋆-algebra, the spectral radius of a self-adjoint element is equal to its norm.
See `IsSelfAdjoint.toReal_spectralRadius_eq_norm` for a version involving
`spectralRadius ℝ a`. -/
lemma IsSelfAdjoint.toReal_spectralRadius_complex_eq_norm {a : A} (ha : IsSelfAdjoint a) :
    (spectralRadius ℂ a).toReal = ‖a‖ := by
  simp [ha.spectralRadius_eq_nnNorm]

theorem IsStarNormal.spectralRadius_eq_nnNorm (a : A) [IsStarNormal a] :
    spectralRadius ℂ a = ‖a‖₊ := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  have heq :
    (fun n : ℕ => ‖(a⋆ * a) ^ n‖ₑ ^ (1 / n : ℝ)) =
      (fun x => x ^ 2) ∘ fun n : ℕ => ‖a ^ n‖ₑ ^ (1 / n : ℝ) := by
    funext n
    rw [Function.comp_apply, ← rpow_natCast, ← rpow_mul, mul_comm, rpow_mul, rpow_natCast,
      eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← coe_pow, sq, ← nnNorm_star_mul_self,
      Commute.mul_pow (star_comm_self' a), star_pow]
  have h₂ :=
    ((ENNReal.continuous_pow 2).tendsto (spectralRadius ℂ a)).comp
      (pow_eNorm_pow_one_div_tendsto_nhds_spectralRadius a)
  rw [← heq] at h₂
  convert tendsto_nhds_unique h₂ (pow_eNorm_pow_one_div_tendsto_nhds_spectralRadius (a⋆ * a))
  rw [(IsSelfAdjoint.star_mul_self a).spectralRadius_eq_nnNorm, sq, nnNorm_star_mul_self, coe_mul]

@[deprecated (since := "2026-10-31")]
alias IsStarNormal.spectralRadius_eq_nnnorm := IsStarNormal.spectralRadius_eq_nnNorm

namespace CStarAlgebra

theorem toReal_spectralRadius_star_mul_self_eq_norm_sq (a : A) :
    (spectralRadius ℂ (a⋆ * a)).toReal = ‖a‖ ^ 2 := by
  rw [(IsSelfAdjoint.star_mul_self a).toReal_spectralRadius_complex_eq_norm,
    CStarRing.norm_star_mul_self, ← pow_two]

theorem toReal_spectralRadius_self_mul_star_eq_norm_sq (a : A) :
    (spectralRadius ℂ (a * a⋆)).toReal = ‖a‖ ^ 2 := by
  rw [← norm_star a, ← toReal_spectralRadius_star_mul_self_eq_norm_sq, star_star]

theorem sqrt_toReal_spectralRadius_star_mul_self_eq_norm (a : A) :
    (spectralRadius ℂ (a⋆ * a)).toReal.sqrt = ‖a‖ := by
  simp [toReal_spectralRadius_star_mul_self_eq_norm_sq]

theorem sqrt_toReal_spectralRadius_self_mul_star_eq_norm (a : A) :
    (spectralRadius ℂ (a * a⋆)).toReal.sqrt = ‖a‖ := by
  simp [toReal_spectralRadius_self_mul_star_eq_norm_sq]

end CStarAlgebra

variable [StarModule ℂ A]

/-- The spectrum of a selfadjoint element is real.

This version assumes the algebra is a Banach ⋆-algebra with the C⋆-property, as opposed to
`IsSelfAdjoint.spectrumRestricts` which assumes it possesses a continuous functional calculus. -/
theorem IsSelfAdjoint.spectrumRestricts_of_cStarRing {a : A} (ha : IsSelfAdjoint a) :
    SpectrumRestricts a reCLM := by
  refine SpectrumRestricts.real_iff.mpr fun z hz ↦ ?_
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hu := exp_mem_unitary_of_mem_skewAdjoint (ha.smul_mem_skewAdjoint conj_I)
  let Iu := Units.mk0 I I_ne_zero
  have : NormedSpace.exp (I • z) ∈ spectrum ℂ (NormedSpace.exp (I • a)) := by
    simpa only [Units.smul_def, Units.val_mk0] using!
      exp_mem_spectrum_exp (Iu • a) (smul_mem_smul_iff.mpr hz)
  exact Complex.ext (ofReal_re _) <| by
    simpa only [← Complex.exp_eq_exp_ℂ, mem_sphere_zero_iff_norm, norm_exp, Real.exp_eq_one_iff,
      smul_eq_mul, I_mul, neg_eq_zero] using!
      spectrum.subset_circle_of_unitary hu this

/-- The complement of the spectrum of a selfadjoint element in a C⋆-algebra is connected. -/
lemma IsSelfAdjoint.isConnected_spectrum_compl {a : A} (ha : IsSelfAdjoint a) :
    IsConnected (spectrum ℂ a)ᶜ := by
  suffices IsConnected (((spectrum ℂ a)ᶜ ∩ {z | 0 ≤ z.im}) ∪ (spectrum ℂ a)ᶜ ∩ {z | z.im ≤ 0}) by
    simpa [← Set.inter_union_distrib_left, ← Set.ofPred_or, le_total] using this
  refine IsConnected.union ?nonempty ?upper ?lower
  case nonempty =>
    have := Filter.NeBot.nonempty_of_mem inferInstance <| Filter.mem_map.mp <|
      Complex.isometry_ofReal.antilipschitzWith.tendsto_cobounded (spectrum.isBounded ℂ a |>.compl)
    exact this.image Complex.ofReal |>.mono <| by simp
  case' upper => apply Complex.isConnected_of_upperHalfPlane ?_ Set.inter_subset_right
  case' lower => apply Complex.isConnected_of_lowerHalfPlane ?_ Set.inter_subset_right
  all_goals
    refine Set.subset_inter (fun z hz hz' ↦ ?_) (fun _ ↦ by simpa using le_of_lt)
    rw [Set.mem_ofPred_eq, SpectrumRestricts.real_iff.mp ha.spectrumRestricts_of_cStarRing z hz',
      ofReal_im] at hz
    simp_all

lemma SpectrumRestricts.nnReal_iff_nnNorm {a : A} {t : ℝ≥0} (ha : IsSelfAdjoint a) (ht : ‖a‖₊ ≤ t) :
    SpectrumRestricts a ContinuousMap.realToNNReal ↔ ‖algebraMap ℝ A t - a‖₊ ≤ t := by
  have : IsSelfAdjoint (algebraMap ℝ A t - a) := IsSelfAdjoint.algebraMap A (.all (t : ℝ)) |>.sub ha
  rw [← ENNReal.coe_le_coe, ← IsSelfAdjoint.spectralRadius_eq_nnNorm,
    ← SpectrumRestricts.spectralRadius_eq (f := Complex.reCLM)] at ht ⊢
  · exact SpectrumRestricts.nnReal_iff_spectralRadius_le ht
  all_goals
    first | assumption | exact IsSelfAdjoint.spectrumRestricts_of_cStarRing ‹_›

@[deprecated (since := "2026-10-31")]
alias SpectrumRestricts.nnreal_iff_nnnorm := SpectrumRestricts.nnReal_iff_nnNorm

lemma SpectrumRestricts.nnreal_add {a b : A} (ha₁ : IsSelfAdjoint a)
    (hb₁ : IsSelfAdjoint b) (ha₂ : SpectrumRestricts a ContinuousMap.realToNNReal)
    (hb₂ : SpectrumRestricts b ContinuousMap.realToNNReal) :
    SpectrumRestricts (a + b) ContinuousMap.realToNNReal := by
  rw [SpectrumRestricts.nnReal_iff_nnNorm (ha₁.add hb₁) (nnNorm_add_le a b), NNReal.coe_add,
    map_add, add_sub_add_comm]
  refine nnNorm_add_le _ _ |>.trans ?_
  gcongr
  all_goals rw [← SpectrumRestricts.nnReal_iff_nnNorm] <;> first | rfl | assumption

lemma SpectrumRestricts.eq_zero_of_neg {a : A} (ha : IsSelfAdjoint a)
    (ha₁ : SpectrumRestricts a ContinuousMap.realToNNReal)
    (ha₂ : SpectrumRestricts (-a) ContinuousMap.realToNNReal) :
    a = 0 := by
  rw [SpectrumRestricts.nnreal_iff] at ha₁ ha₂
  suffices spectralRadius ℝ a = 0 by
    simpa [ha.spectrumRestricts_of_cStarRing.spectralRadius_eq, ha.spectralRadius_eq_nnNorm]
      using this
  simp only [spectralRadius, ENNReal.iSup_eq_zero]
  intro x hx
  obtain rfl | hx := mem_quasispectrum_iff.mp hx
  · simp
  have hx' := ha₂ (-x) (by simpa [← spectrum.neg_eq] using hx)
  simp [show x = 0 by linarith [ha₁ x hx]]

lemma IsSelfAdjoint.sq_spectrumRestricts {a : A} (ha : IsSelfAdjoint a) :
    SpectrumRestricts (a ^ 2) ContinuousMap.realToNNReal := by
  rw [SpectrumRestricts.nnreal_iff]
  intro x hx
  obtain ⟨z, hz, h⟩ := spectrum.map_pow_of_pos (𝕜 := ℂ) a two_pos ▸ spectrum.algebraMap_mem ℂ hx
  rw [SpectrumRestricts.real_iff.mp ha.spectrumRestricts_of_cStarRing z hz] at h
  exact (sq_nonneg z.re).trans_eq (ofReal_injective (by simpa using h))

lemma SpectrumRestricts.smul_of_nonneg {A : Type*} [Ring A] [Algebra ℝ A] {a : A}
    (ha : SpectrumRestricts a ContinuousMap.realToNNReal) {r : ℝ} (hr : 0 ≤ r) :
    SpectrumRestricts (r • a) ContinuousMap.realToNNReal := by
  rw [SpectrumRestricts.nnreal_iff] at ha ⊢
  nontriviality A
  intro x hx
  by_cases hr' : r = 0
  · simp only [hr', zero_smul, spectrum.zero_eq, Set.mem_singleton_iff] at hx ⊢
    exact hx.symm.le
  · lift r to ℝˣ using IsUnit.mk0 r hr'
    rw [← Units.smul_def, spectrum.unit_smul_eq_smul, Set.mem_smul_set_iff_inv_smul_mem] at hx
    refine le_of_smul_le_smul_left ?_ (inv_pos.mpr <| lt_of_le_of_ne hr <| ne_comm.mpr hr')
    simpa [Units.smul_def] using ha _ hx

end ComplexScalars
