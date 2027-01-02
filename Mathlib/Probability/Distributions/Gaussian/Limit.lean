/-
Copyright (c) 2026 Rodrigo Villa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Villa
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Limits in distribution of Gaussian random variables

A limit in distribution of Gaussian random variables is Gaussian.
-/

public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- A real Gaussian measure gives mass at least `1/2` to each side of its mean. -/
private lemma inv_two_le_gaussianReal (m : ℝ) (v : ℝ≥0) :
    2⁻¹ ≤ gaussianReal m v (Set.Iic m) ∧ 2⁻¹ ≤ gaussianReal m v (Set.Ici m) := by
  have hsym : gaussianReal m v (Set.Iic m) = gaussianReal m v (Set.Ici m) := by
    have h : (gaussianReal m v).map (fun x ↦ 2 * m - x) = gaussianReal m v := by
      rw [gaussianReal_map_const_sub, two_mul, add_sub_cancel_right]
    conv_lhs => rw [← h]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro <;> linarith
  have h1 : 1 ≤ 2 * gaussianReal m v (Set.Ici m) := by
    calc (1 : ℝ≥0∞) = gaussianReal m v (Set.Iic m ∪ Set.Ici m) := by
          rw [Set.Iic_union_Ici, measure_univ]
      _ ≤ gaussianReal m v (Set.Iic m) + gaussianReal m v (Set.Ici m) := measure_union_le _ _
      _ = 2 * gaussianReal m v (Set.Ici m) := by rw [hsym, two_mul]
  have h2 : 2⁻¹ ≤ gaussianReal m v (Set.Ici m) := by
    rw [← one_div]
    exact ENNReal.div_le_of_le_mul' h1
  exact ⟨hsym ▸ h2, h2⟩

/-- A weak limit of real Gaussian measures is Gaussian. -/
lemma isGaussian_of_tendsto_real {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hG : ∀ n, IsGaussian (μs n : Measure ℝ)) (h : Tendsto μs atTop (𝓝 μ)) :
    IsGaussian (μ : Measure ℝ) := by
  have hgauss : ∀ n, ∃ m v, (μs n : Measure ℝ) = gaussianReal m v := fun n ↦
    ⟨_, _, IsGaussian.eq_gaussianReal _ (hG n)⟩
  choose m v hmv using hgauss
  have hφ := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h
  -- the means are bounded, by tightness
  have htight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt hφ
  obtain ⟨K, hK, hKμ⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight 4⁻¹ (by simp)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hmR : ∀ n, |m n| ≤ R := by
    intro n
    by_contra! hlt
    have key : ∀ s : Set ℝ, 2⁻¹ ≤ gaussianReal (m n) (v n) s → s ⊆ Kᶜ → False := by
      intro s hs hsK
      have : (2⁻¹ : ℝ≥0∞) ≤ 4⁻¹ :=
        hs.trans ((measure_mono hsK).trans (hmv n ▸ hKμ _ ⟨n, rfl⟩))
      norm_num [ENNReal.inv_le_inv] at this
    rcases lt_abs.mp hlt with hpos | hneg
    · refine key _ (inv_two_le_gaussianReal _ _).2 fun x (hx : m n ≤ x) hxK ↦ ?_
      have := abs_le.mp (mem_closedBall_zero_iff.mp (hR hxK))
      linarith [this.2]
    · refine key _ (inv_two_le_gaussianReal _ _).1 fun x (hx : x ≤ m n) hxK ↦ ?_
      have := abs_le.mp (mem_closedBall_zero_iff.mp (hR hxK))
      linarith [this.1]
  -- the variances converge, by looking at the modulus of the characteristic functions
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), charFun (μ : Measure ℝ) s ≠ 0 :=
    nhdsWithin_le_nhds (continuous_charFun.continuousAt.eventually_ne (by simp [charFun_zero]))
  obtain ⟨t₀, ht₀, ht₀0⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have ht2 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp ht₀0)
  have hvar : ∀ n, (v n : ℝ) = -2 * Real.log ‖charFun (μs n : Measure ℝ) t₀‖ / t₀ ^ 2 := by
    intro n
    have : (t₀ : ℂ) * m n * I - (v n : ℝ) * t₀ ^ 2 / 2
        = ((t₀ * m n : ℝ) : ℂ) * I - (((v n : ℝ) * t₀ ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmv, charFun_gaussianReal, this, norm_exp, eq_div_iff ht2]
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, Real.log_exp]
    ring
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = -2 * Real.log ‖charFun (μ : Measure ℝ) t₀‖ / t₀ ^ 2 := ⟨_, rfl⟩
  have hvw : Tendsto (fun n ↦ (v n : ℝ)) atTop (𝓝 w) := by
    have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr ht₀)).tendsto.comp (hφ t₀).norm
    rw [funext hvar, hw]
    exact (hlog.const_mul (-2)).div_const (t₀ ^ 2)
  have hw0 : 0 ≤ w := ge_of_tendsto' hvw fun n ↦ NNReal.coe_nonneg _
  -- a subsequence of the means converges
  obtain ⟨a, -, ns, hns, ha⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (r := R))
    (x := m) fun n ↦ mem_closedBall_zero_iff.mpr (hmR n)
  -- identify the limit through its characteristic function
  have hmap : (μ : Measure ℝ) = gaussianReal a w.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hw0]
    have ha' := (continuous_ofReal.tendsto _).comp ha
    have hv' := (continuous_ofReal.tendsto _).comp (hvw.comp hns.tendsto_atTop)
    have h2 : Tendsto (fun k ↦ charFun (μs (ns k) : Measure ℝ) t) atTop
        (𝓝 (exp (t * a * I - w * t ^ 2 / 2))) :=
      ((((tendsto_const_nhds.mul ha').mul tendsto_const_nhds).sub
        ((hv'.mul tendsto_const_nhds).div_const 2)).cexp).congr fun k ↦ by
          rw [hmv, charFun_gaussianReal]; rfl
    exact tendsto_nhds_unique ((hφ t).comp hns.tendsto_atTop) h2
  rw [hmap]
  infer_instance

/-- A limit in distribution of Gaussian random variables is Gaussian. -/
theorem HasGaussianLaw.of_tendstoInDistribution {ι E Ω' : Type*} {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {X : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] (hX : ∀ i, HasGaussianLaw (X i) (P i))
    (h : TendstoInDistribution X l Z P P') :
    HasGaussianLaw Z P' := by
  refine ⟨h.aemeasurable_limit, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable h.aemeasurable_limit]
  refine isGaussian_of_tendsto_real (fun n ↦ ?_)
    ((h.continuous_comp L.continuous).tendsto.comp hu)
  simp only [Function.comp_apply, Measure.coe_toProbabilityMeasure]
  exact ((hX (u n)).map_fun L).isGaussian_map

end ProbabilityTheory
