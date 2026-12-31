/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Curve integrals along absolutely continuous paths

The definition of `curveIntegral` makes sense for any path,
but it gives the expected value only if the path is nice enough.
For example, if `γ` is a path in `ℝ` that parametrizes `[0, 1]` by the Cantor function,
then `γ' = 0` a.e., hence the integral of `dx` along `γ` is zero, not one.

In this file we prove theorems about `curveIntegral` for *absolutely continuous* paths.
This class includes piecewise $`C^1` paths and Lipschitz continuous paths.

## Main results

- `AbsolutelyContinuousOnInterval.extend_symm`, `AbsolutelyContinuousOnInterval.extend_trans`:
  the reverse of an absolutely continuous path and the concatenation of two such paths
  are absolutely continuous.

- `Path.ae_differentiableAt_extend_symm`, `Path.ae_differentiableAt_extend_trans`:
  similar statements about paths that are differentiable a.e. on `[0, 1]`.

- `ContinuousOn.curveIntegrable_of_absolutelyContinuousOnInterval`:
  a continuous 1-form is curve integrable along an absolutely continuous path.

- `curveIntegral_eq_sub_of_hasStrictFDerivAt`, `curveIntegral_eq_sub_of_eventually_hasFDerivAt`:
  the integral of an exact 1-form `df` along a path from `a` to `b` is equal to `f b - f a`.

- `curveIntegral_const`: the integral of a constant 1-form `ω` along a path from `a` to `b`
  is equal to `ω (b - a)`.

- `norm_curveIntegral_le_of_norm_le`: if the norm of a 1-form is at most `C` along a path,
  then the norm of the integral is at most `C` times the length of the path.

## Implementation notes

In an infinite dimensional space, an absolutely continuous path may be nowhere differentiable.
For example, this is the case for the path `t ↦ Set.indicator (Set.Icc 0 t) 1` in $`L^1([0, 1])`.
Thus the theorems that compute the integral
additionally assume that the path is differentiable a.e. on `[0, 1]`.
In a finite dimensional space, this follows from absolute continuity,
see `AbsolutelyContinuousOnInterval.ae_differentiableAt`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology unitInterval

/-!
### Operations on paths
-/

namespace AbsolutelyContinuousOnInterval

variable {X : Type*} [PseudoMetricSpace X] {x y z : X}

/-- If a path is absolutely continuous, then so is the reversed path. -/
theorem extend_symm {γ : Path x y} (h : AbsolutelyContinuousOnInterval γ.extend 0 1) :
    AbsolutelyContinuousOnInterval γ.symm.extend 0 1 := by
  have hφ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 - t) 0 1 :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (uIcc 0 1) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have := h.comp_antitoneOn hφ (fun s _ t _ hst ↦ by linarith) hmaps
  rwa [Path.extend_symm]

/-- The concatenation of two absolutely continuous paths is absolutely continuous. -/
theorem extend_trans {γ₁ : Path x y} {γ₂ : Path y z}
    (h₁ : AbsolutelyContinuousOnInterval γ₁.extend 0 1)
    (h₂ : AbsolutelyContinuousOnInterval γ₂.extend 0 1) :
    AbsolutelyContinuousOnInterval (γ₁.trans γ₂).extend 0 1 := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hI₁ : uIcc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) := uIcc_of_le (by norm_num)
  have hI₂ : uIcc (1 / 2 : ℝ) 1 = Icc (1 / 2) 1 := uIcc_of_le (by norm_num)
  have hφ₁ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 2 * t) 0 (1 / 2) :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hφ₂ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 2 * t - 1) (1 / 2) 1 :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have H₁ := h₁.comp_monotoneOn hφ₁ (fun s _ t _ hst ↦ by linarith) <| by
    rw [hI, hI₁]
    exact fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have H₂ := h₂.comp_monotoneOn hφ₂ (fun s _ t _ hst ↦ by linarith) <| by
    rw [hI, hI₂]
    exact fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine AbsolutelyContinuousOnInterval.trans (H₁.congr fun t ht ↦ ?_) (H₂.congr fun t ht ↦ ?_)
  · rw [hI₁] at ht
    exact (Path.extend_trans_of_le_half _ _ ht.2).symm
  · rw [hI₂] at ht
    exact (Path.extend_trans_of_half_le _ _ ht.1).symm

end AbsolutelyContinuousOnInterval

/-- A path is absolutely continuous iff the reversed path is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_extend_symm {X : Type*} [PseudoMetricSpace X] {x y : X}
    {γ : Path x y} :
    AbsolutelyContinuousOnInterval γ.symm.extend 0 1 ↔
      AbsolutelyContinuousOnInterval γ.extend 0 1 :=
  ⟨fun h ↦ by simpa only [Path.symm_symm] using h.extend_symm, .extend_symm⟩

section AEDifferentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : E}

/-- If a path is differentiable a.e. on `[0, 1]`, then so is the reversed path. -/
theorem Path.ae_differentiableAt_extend_symm {γ : Path a b}
    (h : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ γ.extend t) :
    ∀ᵐ t, t ∈ I → DifferentiableAt ℝ γ.symm.extend t := by
  rw [Path.extend_symm]
  filter_upwards [(Measure.measurePreserving_sub_left volume (1 : ℝ)).quasiMeasurePreserving.ae h]
    with t ht htI
  exact (ht ⟨by linarith [htI.2], by linarith [htI.1]⟩).comp t (by fun_prop)

/-- If two paths are differentiable a.e. on `[0, 1]`, then so is their concatenation. -/
theorem Path.ae_differentiableAt_extend_trans {γ₁ : Path a b} {γ₂ : Path b c}
    (h₁ : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ γ₁.extend t)
    (h₂ : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ γ₂.extend t) :
    ∀ᵐ t, t ∈ I → DifferentiableAt ℝ (γ₁.trans γ₂).extend t := by
  have hmul : QuasiMeasurePreserving (fun t : ℝ ↦ 2 * t) :=
    ⟨by fun_prop, by
      rw [Real.map_volume_mul_left two_ne_zero]
      exact Measure.smul_absolutelyContinuous⟩
  have hsub := (measurePreserving_sub_right volume (1 : ℝ)).quasiMeasurePreserving.comp hmul
  filter_upwards [hmul.ae h₁, hsub.ae h₂, Measure.ae_ne volume (1 / 2 : ℝ)] with t ht₁ ht₂ ht htI
  rcases ht.lt_or_gt with hlt | hgt
  · have heq : (γ₁.trans γ₂).extend =ᶠ[𝓝 t] γ₁.extend ∘ (2 * ·) :=
      (eventually_le_nhds hlt).mono fun _ ↦ Path.extend_trans_of_le_half _ _
    rw [heq.differentiableAt_iff]
    exact (ht₁ ⟨by linarith [htI.1], by linarith⟩).comp t (by fun_prop)
  · have heq : (γ₁.trans γ₂).extend =ᶠ[𝓝 t] γ₂.extend ∘ (2 * · - 1) :=
      (eventually_ge_nhds hgt).mono fun _ ↦ Path.extend_trans_of_half_le _ _
    rw [heq.differentiableAt_iff]
    exact (ht₂ ⟨by simp; linarith, by simp; linarith [htI.2]⟩).comp t (by fun_prop)

end AEDifferentiable

/-!
### Curve integrals
-/

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a b : E} {ω : E → E →L[𝕜] F} {γ : Path a b}

/-- If a 1-form `ω` is continuous on a set `s`,
then it is curve integrable along any absolutely continuous path in this set.

See also `ContinuousOn.curveIntegrable_of_contDiffOn` for a version about $`C^1` paths
that doesn't assume completeness of the space. -/
theorem ContinuousOn.curveIntegrable_of_absolutelyContinuousOnInterval [CompleteSpace E]
    {s : Set E} (hω : ContinuousOn ω s) (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1)
    (hγs : ∀ t, γ t ∈ s) : CurveIntegrable ω γ := by
  have hcont : Continuous fun t ↦ ω (γ.extend t) :=
    hω.comp_continuous (by fun_prop) fun _ ↦ hγs _
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := I))
  have hint : IntervalIntegrable (fun t ↦ ω (γ.extend t) (deriv γ.extend t)) volume 0 1 := by
    refine (hγ.intervalIntegrable_deriv.norm.const_mul C).mono_fun' ?_ ?_
    · exact (ContinuousLinearMap.apply 𝕜 F).aestronglyMeasurable_comp₂
        (hγ.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc)
        hcont.aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact (ω _).le_of_opNorm_le (hC t (Ioc_subset_Icc_self ht)) _
  refine hint.congr_ae ?_
  rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [curveIntegralFun_def, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- **Fundamental theorem of calculus** for curve integrals:
if `ω = df` is an exact 1-form and `γ` is an absolutely continuous a.e. differentiable path
from `a` to `b`, then `∫ᶜ x in γ, ω x = f b - f a`.

This version assumes that `f` is strictly differentiable at each point of the path. -/
theorem curveIntegral_eq_sub_of_hasStrictFDerivAt [CompleteSpace F] {f : E → F}
    (hf : ∀ t, HasStrictFDerivAt f (ω (γ t)) (γ t))
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1)
    (hγd : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ γ.extend t) :
    ∫ᶜ x in γ, ω x = f b - f a := by
  let _ : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have hLip : LocallyLipschitzOn (range γ) f := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨K, u, hu, hK⟩ := (hf t).exists_lipschitzOnWith
    exact ⟨K, u, mem_nhdsWithin_of_mem_nhds hu, hK⟩
  obtain ⟨K, hK⟩ := hLip.exists_lipschitzOnWith_of_compact (isCompact_range γ.continuous)
  have hac : AbsolutelyContinuousOnInterval (f ∘ γ.extend) 0 1 :=
    hK.comp_absolutelyContinuousOnInterval (fun t _ ↦ mem_range_self _) hγ
  have hderiv : ∀ᵐ t, t ∈ uIcc (0 : ℝ) 1 →
      HasDerivAt (f ∘ γ.extend) (ω (γ.extend t) (deriv γ.extend t)) t := by
    rw [uIcc_of_le zero_le_one]
    filter_upwards [hγd] with t ht htI
    exact HasFDerivAt.comp_hasDerivAt t ((hf _).hasFDerivAt.restrictScalars ℝ) (ht htI).hasDerivAt
  calc
    ∫ᶜ x in γ, ω x = ∫ t in 0..1, deriv (f ∘ γ.extend) t := by
      rw [curveIntegral_eq_intervalIntegral_deriv]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hderiv] with t ht htI
      exact (ht (uIoc_subset_uIcc htI)).deriv.symm
    _ = f b - f a := by
      rw [hac.integral_deriv_eq_sub_of_ae_differentiableAt
        (hderiv.mono fun t ht htI ↦ (ht htI).differentiableAt)]
      simp

/-- **Fundamental theorem of calculus** for curve integrals:
if `ω = df` is an exact 1-form and `γ` is an absolutely continuous a.e. differentiable path
from `a` to `b`, then `∫ᶜ x in γ, ω x = f b - f a`.

This version assumes that `f` is a primitive of `ω` near each point of the path
and `ω` is continuous at each point of the path. -/
theorem curveIntegral_eq_sub_of_eventually_hasFDerivAt [CompleteSpace F] {f : E → F}
    (hf : ∀ t, ∀ᶠ x in 𝓝 (γ t), HasFDerivAt f (ω x) x) (hω : ∀ t, ContinuousAt ω (γ t))
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1)
    (hγd : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ γ.extend t) :
    ∫ᶜ x in γ, ω x = f b - f a :=
  curveIntegral_eq_sub_of_hasStrictFDerivAt
    (fun t ↦ hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (hf t) (hω t)) hγ hγd

/-- The integral of a constant 1-form `ω` along an absolutely continuous a.e. differentiable path
from `a` to `b` is equal to `ω (b - a)`.

See also `curveIntegral_segment_const` for a `simp` lemma about segments. -/
theorem curveIntegral_const [CompleteSpace F] (ω : E →L[𝕜] F)
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1)
    (hγd : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ γ.extend t) :
    ∫ᶜ _ in γ, ω = ω (b - a) := by
  rw [curveIntegral_eq_sub_of_hasStrictFDerivAt (fun _ ↦ ω.hasStrictFDerivAt) hγ hγd, map_sub]

/-- If `‖ω z‖ ≤ C` at all points of a path `γ` of bounded variation,
then the norm of `∫ᶜ x in γ, ω x` is at most `C` times the length of `γ`.

If `γ` is absolutely continuous, then the assumption `hγ` follows from
`AbsolutelyContinuousOnInterval.boundedVariationOn`.
See also `norm_curveIntegral_segment_le` for a version about segments. -/
theorem norm_curveIntegral_le_of_norm_le {C : ℝ} (hγ : BoundedVariationOn γ.extend I)
    (hC : ∀ t, ‖ω (γ t)‖ ≤ C) :
    ‖∫ᶜ x in γ, ω x‖ ≤ C * (eVariationOn γ.extend I).toReal := by
  let _ : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hI : I = uIcc 0 1 := (uIcc_of_le zero_le_one).symm
  rw [hI] at hγ ⊢
  set v := variationOnFromTo γ.extend (uIcc 0 1) 0
  have hv : MonotoneOn v (uIcc 0 1) :=
    variationOnFromTo.monotoneOn hγ.locallyBoundedVariationOn left_mem_uIcc
  have hv₀ : v 0 = 0 := variationOnFromTo.self ..
  have hv₁ : v 1 = (eVariationOn γ.extend (uIcc 0 1)).toReal := by
    simp [v, variationOnFromTo.eq_of_le]
  have hle : ∫ t in 0..1, deriv v t ≤ v 1 := by
    have := hv.intervalIntegral_deriv_mem_uIcc
    rw [hv₀, sub_zero, uIcc_of_le (hv₁ ▸ ENNReal.toReal_nonneg)] at this
    exact this.2
  rw [curveIntegral_eq_intervalIntegral_deriv, ← hv₁]
  calc
    ‖∫ t in 0..1, ω (γ.extend t) (deriv γ.extend t)‖ ≤ ∫ t in 0..1, C * deriv v t := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
        (hv.intervalIntegrable_deriv.const_mul C)
      filter_upwards [hγ.ae_norm_deriv_le_deriv_variationOnFromTo] with t ht htI
      rw [← uIoc_of_le zero_le_one] at htI
      exact ((ω _).le_of_opNorm_le (hC _) _).trans <|
        mul_le_mul_of_nonneg_left (ht (uIoc_subset_uIcc htI)) hC₀
    _ ≤ C * v 1 := by
      rw [intervalIntegral.integral_const_mul]
      gcongr
