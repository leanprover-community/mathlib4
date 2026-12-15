/-
Copyright (c) 2026 Jonathan Thomas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Thomas
-/
module

public import Mathlib.Probability.BerryEsseen.Concentration
public import Mathlib.Probability.BerryEsseen.SteinTerm

import Mathlib.MeasureTheory.Order.Group.Lattice

set_option doc.verso true
set_option doc.verso.module false
set_option doc.verso.suggestions false

/-!
# The Berry–Esseen theorem

We prove the Berry–Esseen theorem with explicit constant `136 / 25 = 5.44` for finite sums of
independent, centred, not necessarily identically distributed real random variables with finite
third absolute moments.

## Main statements

* `ProbabilityTheory.berry_esseen`: if `X i`, `i : ι` (`ι` finite), are independent, centred,
  `MemLp (X i) 3 P` and `∑ i, E (X i)² = 1`, then for every `z : ℝ`,
  `|P (∑ i, X i ≤ z) - Φ z| ≤ 136 / 25 * ∑ i, E |X i|³`, where `Φ = cdf (gaussianReal 0 1)`.
* `ProbabilityTheory.berry_esseen_of_variance`: the same with arbitrary total variance
  `σ ^ 2 = ∑ i, E (X i)² > 0`:
  `|P (∑ i, X i ≤ z) - Φ (z / σ)| ≤ 136 / 25 / σ ^ 3 * ∑ i, E |X i|³`.
* `ProbabilityTheory.berry_esseen_gaussianReal`: the same, phrased with the cdf of
  `gaussianReal 0 v`, `v = ∑ i, E (X i)²`.

## Implementation notes

The proof follows the Stein's method proof of Chen and Shao: the Stein identity reduces the
Kolmogorov distance to a sum of per-summand terms (`stein_term`), which are controlled using the
concentration inequality `concentration` for the leave-one-out sums. Independence is used only
through `iIndepFun`, via the product structure of the law of `(X i, ∑ j ≠ i, X j)`.

The constant `136 / 25 = 5.44` is not optimal: the best known constant in this
(non-identically distributed) setting is about `0.56` (Shevtsova). It comes from
`|f'| ≤ 1` and the sharp bound `0 ≤ f ≤ √(2π) / 4 ≤ 627 / 1000` for the Stein solution `f`,
the concentration bound `P (a ≤ W' ≤ b) ≤ 941 / 1000 * (b - a) + 397 / 250 * γ` for the
leave-one-out sums when `γ ≤ (58 / 125) ^ 3` (`concentration_erase`), and the per-summand bound
`K (E|ξ| E ξ² + E|ξ|³ / 2) + 397 / 250 * γ E ξ²` with `K = 1 + 627 / 1000 + 941 / 1000`, giving
`3 / 2 * K + 397 / 250 = 136 / 25`. For `γ > (58 / 125) ^ 3` the bound exceeds
the universal bound `0.5434` (`abs_measureReal_le_sub_cdf_le`, from Cantelli's inequality).
The proof is self-contained and does not use characteristic functions or smoothing inequalities.
-/

@[expose] public section

namespace ProbabilityTheory.BerryEsseen

open MeasureTheory ProbabilityTheory Set Real Filter Topology Function

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] {ξ : ι → Ω → ℝ}

/-- For independent `X` and `Y`, `E F (X, Y)` is the iterated integral of `F` against the laws
of `X` and `Y`. -/
theorem integral_comp_prodMk_eq_integral_integral {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (h : IndepFun X Y P) {F : ℝ × ℝ → ℝ}
    (hF : Integrable F ((P.map X).prod (P.map Y))) :
    ∫ ω, F (X ω, Y ω) ∂P = ∫ x, ∫ y, F (x, y) ∂(P.map Y) ∂(P.map X) := by
  have e := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h
  rw [← integral_prod F hF, ← e,
    integral_map (hX.prodMk hY).aemeasurable (by rw [e]; exact hF.aestronglyMeasurable)]

/-- A universal bound on the Kolmogorov distance: if `E W = 0` and `E W ^ 2 ≤ 1`, then
`|P (W ≤ z) - Φ z| ≤ 0.5434` for every `z`. This uses Cantelli's inequality and
`Φ x ≤ 1 / 2 + x / √(2π)`. -/
theorem abs_measureReal_le_sub_cdf_le {W : Ω → ℝ} (hW : Measurable W) (hWi : Integrable W P)
    (hW2 : Integrable (fun ω ↦ W ω ^ 2) P) (h0 : ∫ ω, W ω ∂P = 0) (h1 : ∫ ω, W ω ^ 2 ∂P ≤ 1)
    (z : ℝ) : |P.real {ω | W ω ≤ z} - Φ z| ≤ 5434 / 10000 := by
  have hu : 1 ≤ P.real {ω | W ω ≤ z} + P.real {ω | z ≤ W ω} := by
    have := measureReal_union_le (μ := P) {ω | W ω ≤ z} {ω | z ≤ W ω}
    have e : {ω | W ω ≤ z} ∪ {ω | z ≤ W ω} = univ := by ext ω; simp [le_total]
    rw [e] at this; simp at this; linarith
  have hF0 : 0 ≤ P.real {ω | W ω ≤ z} := measureReal_nonneg
  rw [abs_le]
  rcases le_total 0 z with hz | hz
  · have hc := measureReal_le_le_one_div_one_add_sq hW hWi hW2 h0 h1 hz
    have ht := cdf_sub_one_add_one_div_le hz
    have hΦ : Φ 0 ≤ Φ z := cdf_gaussianReal_zero_one_mono hz
    rw [cdf_gaussianReal_zero_one_zero] at hΦ
    have hF1 : P.real {ω | W ω ≤ z} ≤ 1 := measureReal_le_one
    constructor <;> linarith
  · have hc := measureReal_le_le_one_div_one_add_sq (Y := fun ω ↦ -W ω) hW.neg hWi.neg
      (by simp only [neg_sq]; exact hW2) (by rw [integral_neg, h0, neg_zero])
      (by simp only [neg_sq]; exact h1) (neg_nonneg.2 hz)
    have e : {ω | -z ≤ -W ω} = {ω | W ω ≤ z} := by ext ω; simp
    rw [e, neg_sq] at hc
    have ht := cdf_sub_one_add_one_div_le (neg_nonneg.2 hz)
    rw [neg_sq, cdf_gaussianReal_zero_one_neg] at ht
    have hΦ : Φ z ≤ Φ 0 := cdf_gaussianReal_zero_one_mono hz
    rw [cdf_gaussianReal_zero_one_zero] at hΦ
    constructor <;> linarith

/-- Berry–Esseen in terms of the hypotheses structure `Hyp`;
see `ProbabilityTheory.berry_esseen`. -/
theorem berry_esseen_aux (H : Hyp P ξ) (hvar : ∑ i, ∫ ω, ξ i ω ^ 2 ∂P = 1) (z : ℝ) :
    |P.real {ω | ∑ i, ξ i ω ≤ z} - Φ z| ≤ 136 / 25 * ∑ i, ∫ ω, |ξ i ω| ^ 3 ∂P := by
  classical
  set γ := ∑ i, ∫ ω, |ξ i ω| ^ 3 ∂P with hγ
  have hβ0 : ∀ i, 0 ≤ ∫ ω, |ξ i ω| ^ 3 ∂P := fun i ↦ integral_nonneg fun _ ↦ by positivity
  have hσ0 : ∀ i, 0 ≤ ∫ ω, ξ i ω ^ 2 ∂P := fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hβγ : ∀ i, ∫ ω, |ξ i ω| ^ 3 ∂P ≤ γ := fun i ↦
    Finset.single_le_sum (fun j _ ↦ hβ0 j) (Finset.mem_univ i)
  have hP01 : 0 ≤ P.real {ω | ∑ i, ξ i ω ≤ z} ∧ P.real {ω | ∑ i, ξ i ω ≤ z} ≤ 1 :=
    ⟨measureReal_nonneg, by simp⟩
  by_cases hbig : (58 / 125) ^ 3 < γ
  · have hWm0 : Measurable (fun ω ↦ ∑ i, ξ i ω) :=
      Finset.measurable_sum _ (fun k _ ↦ H.measurable k)
    have hW20 : Integrable (fun ω ↦ (∑ i, ξ i ω) ^ 2) P := by
      have := memLp_finsetSum' Finset.univ (fun j _ ↦ H.memLp_two j)
      rw [Finset.sum_fn] at this
      exact (memLp_two_iff_integrable_sq hWm0.aestronglyMeasurable).1 this
    have h00 : ∫ ω, ∑ i, ξ i ω ∂P = 0 := by
      rw [integral_finsetSum _ (fun k _ ↦ H.integrable k)]
      exact Finset.sum_eq_zero fun i _ ↦ H.integral_eq_zero i
    have h10 : ∫ ω, (∑ i, ξ i ω) ^ 2 ∂P ≤ 1 := by
      rw [integral_finsetSum_sq H Finset.univ, hvar]
    have hK := abs_measureReal_le_sub_cdf_le hWm0
      (integrable_finsetSum _ (fun k _ ↦ H.integrable k)) hW20 h00 h10 z
    norm_num at hbig
    linarith
  push Not at hbig
  -- γ > 0
  have hγpos : 0 < γ := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < ∫ ω, ξ i ω ^ 2 ∂P := by
      by_contra h; push Not at h
      have : ∑ i, ∫ ω, ξ i ω ^ 2 ∂P = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (hσ0 i)
      linarith
    have := (H.moment_bounds i).2
    have : 0 < √(∫ ω, ξ i ω ^ 2 ∂P) * ∫ ω, ξ i ω ^ 2 ∂P := mul_pos (Real.sqrt_pos.2 hi) hi
    linarith [hβγ i]
  set W : Ω → ℝ := fun ω ↦ ∑ i, ξ i ω with hW
  have hWm : Measurable W := Finset.measurable_sum _ (fun k _ ↦ H.measurable k)
  set Wi : ι → Ω → ℝ := fun i ω ↦ ∑ k ∈ Finset.univ.erase i, ξ k ω with hWi
  have hWim : ∀ i, Measurable (Wi i) := fun i ↦ Finset.measurable_sum _ (fun k _ ↦ H.measurable k)
  have hWsplit : ∀ i ω, W ω = ξ i ω + Wi i ω := fun i ω ↦
    (Finset.add_sum_erase Finset.univ (fun k ↦ ξ k ω) (Finset.mem_univ i)).symm
  have hsf := continuous_steinSol z
  have hsfm : Measurable (steinSol z) := hsf.measurable
  -- integrability of the pieces
  have hfpW : Integrable (fun ω ↦ steinSolDeriv z (W ω)) P :=
    Integrable.of_bound ((measurable_steinSolDeriv z).comp hWm).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_steinSolDeriv_le z _)
  have hWfW : Integrable (fun ω ↦ W ω * steinSol z (W ω)) P :=
    Integrable.of_bound (hWm.mul (hsfm.comp hWm)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_mul_steinSol_le z _)
  have hxf : ∀ i (F : Ω → ℝ), Measurable F → Integrable (fun ω ↦ ξ i ω * steinSol z (F ω)) P :=
    fun i F hF ↦ ((H.integrable_abs i).mul_const (26 / 25)).mono'
      ((H.measurable i).mul (hsfm.comp hF)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (steinSol_nonneg z _)]
        exact mul_le_mul_of_nonneg_left (steinSol_le z _) (abs_nonneg _))
  -- the global Stein identity
  have hid : P.real {ω | ∑ i, ξ i ω ≤ z} - Φ z =
      ∑ i, ((∫ ω, ξ i ω ^ 2 ∂P) * ∫ ω, steinSolDeriv z (W ω) ∂P -
        ∫ ω, ξ i ω * (steinSol z (W ω) - steinSol z (Wi i ω)) ∂P) := by
    have h1 : P.real {ω | ∑ i, ξ i ω ≤ z} = ∫ ω, (if W ω ≤ z then (1 : ℝ) else 0) ∂P := by
      have : (fun ω ↦ if W ω ≤ z then (1 : ℝ) else 0) = (W ⁻¹' Iic z).indicator 1 := by
        ext ω; by_cases h : W ω ≤ z <;> simp [h]
      rw [this, integral_indicator_one (hWm measurableSet_Iic)]; rfl
    have hindi : Integrable (fun ω ↦ if W ω ≤ z then (1 : ℝ) else 0) P :=
      Integrable.of_bound ((Measurable.ite measurableSet_Iic measurable_const measurable_const :
        Measurable fun w : ℝ ↦ if w ≤ z then (1 : ℝ) else 0).comp hWm).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
    have h2 : P.real {ω | ∑ i, ξ i ω ≤ z} - Φ z =
        ∫ ω, steinSolDeriv z (W ω) ∂P - ∫ ω, W ω * steinSol z (W ω) ∂P := by
      rw [h1, ← integral_sub hfpW hWfW]
      have : Φ z = ∫ ω, Φ z ∂P := by simp
      rw [this, ← integral_sub hindi (integrable_const _)]
      congr 1; ext ω; unfold steinSolDeriv; ring
    have h3 : ∫ ω, W ω * steinSol z (W ω) ∂P =
        ∑ i, ∫ ω, ξ i ω * (steinSol z (W ω) - steinSol z (Wi i ω)) ∂P := by
      have e1 : ∫ ω, W ω * steinSol z (W ω) ∂P = ∑ i, ∫ ω, ξ i ω * steinSol z (W ω) ∂P := by
        rw [← integral_finsetSum _ (fun i _ ↦ hxf i W hWm)]
        congr 1; ext ω; rw [hW, Finset.sum_mul]
      rw [e1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h0 : ∫ ω, ξ i ω * steinSol z (Wi i ω) ∂P = 0 :=
        integral_mul_comp_finsetSum_erase H Finset.univ i hsfm
      simp_rw [mul_sub]
      rw [integral_sub (hxf i W hWm) (hxf i (Wi i) (hWim i)), h0, sub_zero]
    rw [h2, h3, Finset.sum_sub_distrib, ← Finset.sum_mul, hvar, one_mul]
  -- per-summand bound
  set K : ℝ := 1 + 627 / 1000 + 941 / 1000 with hK
  have hterm : ∀ i, |(∫ ω, ξ i ω ^ 2 ∂P) * ∫ ω, steinSolDeriv z (W ω) ∂P -
      ∫ ω, ξ i ω * (steinSol z (W ω) - steinSol z (Wi i ω)) ∂P| ≤
      K * ((∫ ω, |ξ i ω| ∂P) * (∫ ω, ξ i ω ^ 2 ∂P) + (∫ ω, |ξ i ω| ^ 3 ∂P) / 2) +
        397 / 250 * γ * ∫ ω, ξ i ω ^ 2 ∂P := by
    intro i
    have : IsProbabilityMeasure (P.map (ξ i)) :=
      (Measure.isProbabilityMeasure_map_iff (H.measurable i).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (P.map (Wi i)) :=
      (Measure.isProbabilityMeasure_map_iff (hWim i).aemeasurable).2 inferInstance
    set α := P.map (ξ i)
    set ν := P.map (Wi i)
    have hsplitσ : ∫ ω, ξ i ω ^ 2 ∂P + ∑ k ∈ Finset.univ.erase i, ∫ ω, ξ k ω ^ 2 ∂P = 1 := by
      exact (Finset.add_sum_erase _ (fun k ↦ ∫ ω, ξ k ω ^ 2 ∂P) (Finset.mem_univ i)).trans hvar
    have hs2 : ∑ k ∈ Finset.univ.erase i, ∫ ω, ξ k ω ^ 2 ∂P ≤ 1 := by linarith [hσ0 i]
    have hc : ∀ a b, a ≤ b → ν.real (Ioc a b) ≤ 941 / 1000 * (b - a) + 397 / 250 * γ := by
      intro a b hab
      rw [map_measureReal_apply (hWim i) measurableSet_Ioc]
      refine (measureReal_mono (preimage_mono Ioc_subset_Icc_self)).trans ?_
      exact concentration_erase H hvar i hγpos le_rfl hbig hab
    have hWiI : Integrable (Wi i) P := integrable_finsetSum _ (fun k _ ↦ H.integrable k)
    have hy : Integrable (fun y ↦ |y|) ν :=
      (integrable_map_measure measurable_abs.aestronglyMeasurable (hWim i).aemeasurable).2
        hWiI.abs
    have hm : ∫ y, |y| ∂ν ≤ 1 := by
      rw [integral_map (hWim i).aemeasurable measurable_abs.aestronglyMeasurable]
      have hW2 : ∫ ω, Wi i ω ^ 2 ∂P ≤ 1 := by rw [hWi, integral_finsetSum_sq H _]; exact hs2
      have hW2i : Integrable (fun ω ↦ Wi i ω ^ 2) P := by
        have := (memLp_finsetSum' (Finset.univ.erase i) (fun j _ ↦ H.memLp_two j))
        rw [Finset.sum_fn] at this
        exact (memLp_two_iff_integrable_sq (hWim i).aestronglyMeasurable).1 this
      have hb : Integrable (fun ω ↦ (1 + Wi i ω ^ 2 / 1) / 2) P :=
        ((integrable_const 1).add (hW2i.div_const 1)).div_const 2
      calc ∫ ω, |Wi i ω| ∂P ≤ ∫ ω, (1 + Wi i ω ^ 2 / 1) / 2 ∂P :=
            integral_mono hWiI.abs hb (fun ω ↦ abs_le_half_add_sq_div one_pos _)
        _ = (1 + ∫ ω, Wi i ω ^ 2 ∂P) / 2 := by
            rw [integral_div, integral_add (integrable_const 1) (hW2i.div_const 1)]
            simp
        _ ≤ 1 := by linarith
    have hα1 : Integrable (fun x ↦ |x|) α :=
      (integrable_map_measure measurable_abs.aestronglyMeasurable (H.measurable i).aemeasurable).2
        (H.integrable_abs i)
    have hα2 : Integrable (fun x ↦ x ^ 2) α :=
      (integrable_map_measure (by fun_prop) (H.measurable i).aemeasurable).2 (H.integrable_sq i)
    have hα3 : Integrable (fun x ↦ |x| ^ 3) α :=
      (integrable_map_measure (by fun_prop) (H.measurable i).aemeasurable).2
        (H.integrable_abs_pow_three i)
    have hST := stein_term z ν α (941 / 1000) (397 / 250 * γ) (by norm_num) hy hm hc hα1 hα2 hα3
    rw [integral_map (H.measurable i).aemeasurable measurable_abs.aestronglyMeasurable,
      integral_map (f := fun x : ℝ ↦ x ^ 2) (H.measurable i).aemeasurable (by fun_prop),
      integral_map (f := fun x : ℝ ↦ |x| ^ 3) (H.measurable i).aemeasurable (by fun_prop)] at hST
    have hind := (indepFun_finsetSum_erase H Finset.univ i).symm
    -- E steinSolDeriv(W) = ∫ steinConv dα
    have e1 : ∫ ω, steinSolDeriv z (W ω) ∂P = ∫ x, steinConv z ν x ∂α := by
      have hF : Integrable (fun p : ℝ × ℝ ↦ steinSolDeriv z (p.1 + p.2)) (α.prod ν) :=
        Integrable.of_bound (measurable_steinSolDeriv_add z).aestronglyMeasurable 1
          (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact abs_steinSolDeriv_le z _)
      have := integral_comp_prodMk_eq_integral_integral (H.measurable i) (hWim i) hind hF
      simp only at this
      rw [show (fun ω ↦ steinSolDeriv z (W ω)) = fun ω ↦ steinSolDeriv z (ξ i ω + Wi i ω) from
        funext fun ω ↦ by rw [hWsplit i ω]]
      exact this
    -- E ξ(f(W) − f(W')) = ∫ x·∫₀ˣ steinConv dα
    have e2 : ∫ ω, ξ i ω * (steinSol z (W ω) - steinSol z (Wi i ω)) ∂P =
        ∫ x, x * (∫ t in (0 : ℝ)..x, steinConv z ν t) ∂α := by
      have hF : Integrable (fun p : ℝ × ℝ ↦ p.1 * (steinSol z (p.1 + p.2) - steinSol z p.2))
          (α.prod ν) := by
        have hb : Integrable (fun p : ℝ × ℝ ↦ (52 / 25 * |p.1|) * (1 : ℝ)) (α.prod ν) :=
          (hα1.const_mul (52 / 25)).mul_prod (integrable_const (1 : ℝ))
        refine hb.mono' ?_ (ae_of_all _ fun p ↦ ?_)
        · exact (measurable_fst.mul ((hsfm.comp (measurable_fst.add measurable_snd)).sub
            (hsfm.comp measurable_snd))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, mul_one]
          have h1 := steinSol_le z (p.1 + p.2); have h2 := steinSol_nonneg z (p.1 + p.2)
          have h3 := steinSol_le z p.2; have h4 := steinSol_nonneg z p.2
          have : |steinSol z (p.1 + p.2) - steinSol z p.2| ≤ 52 / 25 := by
            rw [abs_le]; constructor <;> linarith
          nlinarith [abs_nonneg p.1]
      have := integral_comp_prodMk_eq_integral_integral (H.measurable i) (hWim i) hind hF
      simp only at this
      rw [show (fun ω ↦ ξ i ω * (steinSol z (W ω) - steinSol z (Wi i ω))) =
          fun ω ↦ ξ i ω * (steinSol z (ξ i ω + Wi i ω) - steinSol z (Wi i ω)) from
        funext fun ω ↦ by rw [hWsplit i ω], this]
      exact integral_congr_ae (ae_of_all _ fun x ↦ integral_mul_steinSol_sub z ν x)
    rw [e1, e2]
    exact hST
  -- sum up
  rw [hid]
  have hsum : ∑ i, (K * ((∫ ω, |ξ i ω| ∂P) * (∫ ω, ξ i ω ^ 2 ∂P) + (∫ ω, |ξ i ω| ^ 3 ∂P) / 2) +
      397 / 250 * γ * ∫ ω, ξ i ω ^ 2 ∂P) ≤
      ∑ i, (3 / 2 * K * ∫ ω, |ξ i ω| ^ 3 ∂P + 397 / 250 * γ * ∫ ω, ξ i ω ^ 2 ∂P) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := (H.moment_bounds i).1
    have hK0 : 0 ≤ K := by rw [hK]; norm_num
    nlinarith
  have hval : ∑ i, (3 / 2 * K * ∫ ω, |ξ i ω| ^ 3 ∂P + 397 / 250 * γ * ∫ ω, ξ i ω ^ 2 ∂P) =
      (3 / 2 * K + 397 / 250) * γ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hvar, ← hγ]; ring
  calc |∑ i, ((∫ ω, ξ i ω ^ 2 ∂P) * ∫ ω, steinSolDeriv z (W ω) ∂P -
        ∫ ω, ξ i ω * (steinSol z (W ω) - steinSol z (Wi i ω)) ∂P)|
      ≤ ∑ i, |(∫ ω, ξ i ω ^ 2 ∂P) * ∫ ω, steinSolDeriv z (W ω) ∂P -
        ∫ ω, ξ i ω * (steinSol z (W ω) - steinSol z (Wi i ω)) ∂P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ _ := hsum
    _ = (3 / 2 * K + 397 / 250) * γ := hval
    _ = 136 / 25 * γ := by rw [hK]; ring

end ProbabilityTheory.BerryEsseen

namespace ProbabilityTheory

open MeasureTheory Set
open scoped NNReal ENNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] {X : ι → Ω → ℝ}

/-- **Berry–Esseen theorem**, normalized form, with explicit constant `136 / 25 = 5.44`.

Let `X i`, `i : ι` (`ι` finite), be independent centred real random variables with finite third
moments (`MemLp (X i) 3 P`), whose variances sum to `1`. Then for every `z : ℝ`, the distribution
function of `∑ i, X i` at `z` differs from the standard Gaussian distribution function at `z` by
at most `136 / 25 * ∑ i, E |X i| ^ 3`. The variables need not be identically distributed. -/
theorem berry_esseen (hX : ∀ i, MemLp (X i) 3 P) (hindep : iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1) (z : ℝ) :
    |P.real {ω | ∑ i, X i ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      136 / 25 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  classical
  -- Replace each `X i` by a measurable version `Y i`, equal almost everywhere.
  set Y : ι → Ω → ℝ := fun i ↦ (hX i).aestronglyMeasurable.mk (X i) with hY
  have hXY (i : ι) : X i =ᵐ[P] Y i := (hX i).aestronglyMeasurable.ae_eq_mk
  have hYm (i : ι) : Measurable (Y i) :=
    (hX i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hYind : iIndepFun Y P := hindep.congr hXY
  have h3 (i : ι) : ∫ ω, |X i ω| ^ 3 ∂P = ∫ ω, |Y i ω| ^ 3 ∂P :=
    integral_congr_ae ((hXY i).mono fun ω h ↦ by simp only [h])
  have hYint (i : ι) : Integrable (fun ω ↦ |Y i ω| ^ 3) P := by
    have h : MemLp (Y i) ((3 : ℕ) : ℝ≥0∞) P := by exact_mod_cast (hX i).ae_eq (hXY i)
    simpa only [Real.norm_eq_abs] using h.integrable_norm_pow' (p := 3)
  have hYmean (i : ι) : ∫ ω, Y i ω ∂P = 0 := by rw [← integral_congr_ae (hXY i), hmean i]
  have hYvar : ∑ i, ∫ ω, Y i ω ^ 2 ∂P = 1 := by
    rw [← hvar]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_congr_ae ((hXY i).mono fun ω h ↦ by simp only [h])).symm
  have hset : {ω | ∑ i, X i ω ≤ z} =ᵐ[P] {ω | ∑ i, Y i ω ≤ z} := by
    filter_upwards [ae_all_iff.2 hXY] with ω h
    simp only [h]
  rw [measureReal_congr hset, Finset.sum_congr rfl fun i _ ↦ h3 i]
  exact BerryEsseen.berry_esseen_aux ⟨hYm, hYind, hYint, hYmean⟩ hYvar z

/-- **Berry–Esseen theorem** with arbitrary positive total variance `σ ^ 2 = ∑ i, E (X i) ^ 2`:
`|P (∑ i, X i ≤ z) - Φ (z / σ)| ≤ 136 / 25 / σ ^ 3 * ∑ i, E |X i| ^ 3`,
where `Φ = cdf (gaussianReal 0 1)` is the standard Gaussian distribution function. -/
theorem berry_esseen_of_variance {σ : ℝ} (hσ : 0 < σ) (hX : ∀ i, MemLp (X i) 3 P)
    (hindep : iIndepFun X P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = σ ^ 2) (z : ℝ) :
    |P.real {ω | ∑ i, X i ω ≤ z} - cdf (gaussianReal 0 1) (z / σ)| ≤
      136 / 25 / σ ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  set Y : ι → Ω → ℝ := fun i ω ↦ X i ω / σ with hY
  have hYX (i : ι) : MemLp (Y i) 3 P := by
    simpa only [hY, div_eq_mul_inv] using (hX i).mul_const σ⁻¹
  have hYind : iIndepFun Y P :=
    hindep.comp (fun _ x ↦ x / σ) (fun _ ↦ measurable_id.div_const σ)
  have habs (i : ι) (ω : Ω) : |Y i ω| ^ 3 = |X i ω| ^ 3 / σ ^ 3 := by
    rw [hY, abs_div, abs_of_pos hσ, div_pow]
  have hYmean (i : ι) : ∫ ω, Y i ω ∂P = 0 := by
    rw [hY, integral_div, hmean i, zero_div]
  have hYvar : ∑ i, ∫ ω, Y i ω ^ 2 ∂P = 1 := by
    simp only [hY, div_pow, integral_div, ← Finset.sum_div, hvar]
    exact div_self (pow_ne_zero 2 hσ.ne')
  have hset : {ω | ∑ i, X i ω ≤ z} = {ω | ∑ i, Y i ω ≤ z / σ} := by
    ext ω
    simp only [mem_ofPred_eq, hY, ← Finset.sum_div, div_le_div_iff_of_pos_right hσ]
  rw [hset]
  calc _ ≤ 136 / 25 * ∑ i, ∫ ω, |Y i ω| ^ 3 ∂P := berry_esseen hYX hYind hYmean hYvar (z / σ)
    _ = 136 / 25 / σ ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
      simp only [habs, integral_div, ← Finset.sum_div]
      ring

/-- The distribution function of a centred Gaussian with variance `v ≠ 0` is the standard one,
rescaled: `cdf (gaussianReal 0 v) z = cdf (gaussianReal 0 1) (z / √v)`. -/
lemma cdf_gaussianReal_zero_eq {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    cdf (gaussianReal 0 v) z = cdf (gaussianReal 0 1) (z / √(v : ℝ)) := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hmap : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt v.coe_nonneg]
  rw [← hmap, cdf_eq_real, cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hs, mul_comm]

/-- **Berry–Esseen theorem**, phrased with the distribution function of the Gaussian
`gaussianReal 0 v` whose variance `v = ∑ i, E (X i) ^ 2` matches that of `∑ i, X i`. -/
theorem berry_esseen_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) (hX : ∀ i, MemLp (X i) 3 P)
    (hindep : iIndepFun X P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = v) (z : ℝ) :
    |P.real {ω | ∑ i, X i ω ≤ z} - cdf (gaussianReal 0 v) z| ≤
      136 / 25 / √(v : ℝ) ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  rw [cdf_gaussianReal_zero_eq hv]
  refine berry_esseen_of_variance (Real.sqrt_pos.2 (by positivity)) hX hindep hmean ?_ z
  rw [hvar, Real.sq_sqrt v.coe_nonneg]

end ProbabilityTheory
