/-
Copyright (c) 2026 Moe Tabei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moe Tabei
-/
module

public import Mathlib.Algebra.Group.Nat.AddChar
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Z-transform and probability generating functions

For a random variable `X` valued in an additive monoid `M`, the Z-transform sends a character
`χ : AddChar M 𝕜` to `zTransform X μ χ = μ[χ ∘ X]`. The characters `n ↦ t ^ n` of `ℕ` give the
probability generating function `pgf X μ t = μ[t ^ X]` of an `ℕ`-valued random variable, and the
characters `n ↦ ∏ i, t i ^ n i` of `ι → ℕ` give the multivariate one.

The probability generating function is related to the moment-generating function by
`pgf X μ (exp s) = mgf (fun ω ↦ (X ω : ℝ)) μ s` (`ProbabilityTheory.pgf_exp_eq_mgf`).

## Main definitions

* `ProbabilityTheory.zTransform X μ χ`: Z-transform of `X` with respect to the measure `μ`,
  `μ[χ ∘ X]`.
* `ProbabilityTheory.pgf X μ t`: probability generating function of `X : Ω → ℕ`, `μ[t ^ X]`.
* `ProbabilityTheory.mPGF X μ t`: multivariate probability generating function of
  `X : Ω → ι → ℕ`, `μ[∏ i, t i ^ X i]`.

## Main results

* `ProbabilityTheory.integrable_pow_pgf`: for `|t| ≤ 1` and a finite measure the defining
  integrand is integrable, so the generating function is well-defined on `[-1, 1]`.
* `ProbabilityTheory.pgf_eq_tsum`: the usual power-series form
  `pgf X μ t = ∑' n, μ.real (X ⁻¹' {n}) * t ^ n`.
* `ProbabilityTheory.hasFPowerSeriesOnBall_pgf`: on the open unit ball, `pgf X μ` is given by
  the power series whose coefficients are the point masses of `X`.
* `ProbabilityTheory.map_eq_of_pgf_frequently_eq`: the generating function determines the law —
  if two generating functions agree at points accumulating at `0`, the distributions coincide.
* `ProbabilityTheory.IndepFun.zTransform_add`: if `X` and `Y` are independent then
  `zTransform (X + Y) μ χ = zTransform X μ χ * zTransform Y μ χ`;
  `ProbabilityTheory.iIndepFun.zTransform_sum` is the version for finitely many independent
  variables. `ProbabilityTheory.IndepFun.pgf_add` and `ProbabilityTheory.iIndepFun.pgf_sum` are
  the special cases for `pgf`.
* `ProbabilityTheory.pgf_exp_eq_mgf`: `pgf X μ (exp s) = mgf (fun ω ↦ (X ω : ℝ)) μ s`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Finset Real
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

section ZTransform

variable {M 𝕜 : Type*} [RCLike 𝕜]

section AddMonoid

variable [AddMonoid M] {X Y : Ω → M} {χ : AddChar M 𝕜}

/-- Z-transform of a random variable `X` valued in an additive monoid `M`: the function
`χ ↦ μ[χ ∘ X]` on the characters of `M`. -/
def zTransform (X : Ω → M) (μ : Measure Ω) (χ : AddChar M 𝕜) : 𝕜 :=
  μ[fun ω ↦ χ (X ω)]

@[simp]
lemma zTransform_zero_measure : zTransform X (0 : Measure Ω) χ = 0 := by simp [zTransform]

@[simp]
lemma zTransform_one [IsProbabilityMeasure μ] : zTransform X μ (1 : AddChar M 𝕜) = 1 := by
  simp [zTransform]

@[to_fun zTransform_fun_const]
lemma zTransform_const [IsProbabilityMeasure μ] (c : M) :
    zTransform (Function.const _ c) μ χ = χ c := by
  simp [zTransform]

@[to_fun (attr := simp) zTransform_fun_zero]
lemma zTransform_zero_fun [IsProbabilityMeasure μ] : zTransform (0 : Ω → M) μ χ = 1 := by
  simp [zTransform]

lemma zTransform_congr (h : X =ᵐ[μ] Y) : zTransform X μ χ = zTransform Y μ χ :=
  integral_congr_ae (h.fun_comp χ)

lemma zTransform_map {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω'} {Y : Ω' → Ω}
    (hY : AEMeasurable Y μ) (hX : AEStronglyMeasurable (fun ω ↦ χ (X ω)) (μ.map Y)) :
    zTransform X (μ.map Y) χ = zTransform (X ∘ Y) μ χ :=
  integral_map hY hX

lemma norm_zTransform_le_one [IsProbabilityMeasure μ] (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    ‖zTransform X μ χ‖ ≤ 1 :=
  (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦ hχ (X ω))).trans_eq (by simp)

lemma zTransform_nonneg {χ : AddChar M ℝ} (hχ : ∀ x, 0 ≤ χ x) : 0 ≤ zTransform X μ χ :=
  integral_nonneg fun ω ↦ hχ (X ω)

lemma zTransform_mono {χ ψ : AddChar M ℝ} (hχ : ∀ x, 0 ≤ χ x) (hχψ : ∀ x, χ x ≤ ψ x)
    (hψ : Integrable (fun ω ↦ ψ (X ω)) μ) : zTransform X μ χ ≤ zTransform X μ ψ :=
  integral_mono_of_nonneg (.of_forall fun ω ↦ hχ (X ω)) hψ (.of_forall fun ω ↦ hχψ (X ω))

variable [MeasurableSpace M]

lemma zTransform_id_map (hX : AEMeasurable X μ) (hχ : AEStronglyMeasurable χ (μ.map X)) :
    zTransform id (μ.map X) χ = zTransform X μ χ :=
  zTransform_map hX hχ

/-- Identically distributed random variables have the same Z-transform. -/
lemma zTransform_congr_identDistrib {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    {Y : Ω' → M} (h : IdentDistrib X Y μ μ') (hχ : AEStronglyMeasurable χ (μ.map X)) :
    zTransform X μ χ = zTransform Y μ' χ := by
  rw [← zTransform_id_map h.aemeasurable_fst hχ,
    ← zTransform_id_map h.aemeasurable_snd (h.map_eq ▸ hχ), h.map_eq]

section Countable

variable [Countable M] [MeasurableSingletonClass M]

/-- For `X` valued in a countable monoid, the Z-transform is the sum of the values of the character
weighted by the point masses of `X`. -/
lemma hasSum_zTransform (hX : AEMeasurable X μ)
    (hχ : Integrable (fun ω ↦ χ (X ω)) μ) :
    HasSum (fun x ↦ μ.real (X ⁻¹' {x}) • χ x) (zTransform X μ χ) := by
  have hχ' : AEStronglyMeasurable χ (μ.map X) := by fun_prop
  have h_int : Integrable χ (μ.map X) := (integrable_map_measure hχ' hX).mpr hχ
  rw [zTransform, ← integral_map hX hχ']
  rw [← Measure.sum_smul_dirac (μ.map X)] at h_int ⊢
  refine (hasSum_integral_measure h_int).congr_fun fun x ↦ ?_
  rw [integral_smul_measure, integral_dirac, Measure.real,
    Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x)]

/-- For `X` valued in a countable monoid, the Z-transform is the sum of the values of the character
weighted by the point masses of `X`. Both sides are `0` when the series does not converge. -/
lemma zTransform_eq_tsum [IsFiniteMeasure μ] (hX : AEMeasurable X μ) :
    zTransform X μ χ = ∑' x, μ.real (X ⁻¹' {x}) • χ x := by
  rw [zTransform, ← integral_map hX (by fun_prop)]
  rw [← Measure.sum_smul_dirac (μ.map X), integral_sum_dirac (fun _ ↦ measure_ne_top _ _)]
  simp [Measure.real, Measure.map_apply_of_aemeasurable hX]

end Countable

/-- The Z-transform of a sum of independent variables is the product of the Z-transforms. -/
@[to_fun zTransform_fun_add]
theorem IndepFun.zTransform_add (h_indep : X ⟂ᵢ[μ] Y)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hχX : AEStronglyMeasurable χ (μ.map X)) (hχY : AEStronglyMeasurable χ (μ.map Y)) :
    zTransform (X + Y) μ χ = zTransform X μ χ * zTransform Y μ χ := by
  simp_rw [zTransform, Pi.add_apply, AddChar.map_add_eq_mul]
  exact h_indep.integral_fun_comp_mul_comp hX hY hχX hχY

end AddMonoid

/-- The Z-transform of a sum of finitely many independent variables is the product of the
Z-transforms. -/
@[to_fun zTransform_fun_sum]
theorem iIndepFun.zTransform_sum [AddCommMonoid M] [MeasurableSpace M] {χ : AddChar M 𝕜}
    {ι : Type*} {X : ι → Ω → M} (h_indep : iIndepFun X μ) {s : Finset ι}
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hχ : ∀ i ∈ s, AEStronglyMeasurable χ (μ.map (X i))) :
    zTransform (∑ i ∈ s, X i) μ χ = ∏ i ∈ s, zTransform (X i) μ χ := by
  have h_prod (ω : Ω) : χ (∑ i ∈ s, X i ω) = ∏ i ∈ s, χ (X i ω) :=
    map_prod χ.toMonoidHom (fun i ↦ Multiplicative.ofAdd (X i ω)) s
  simp_rw [zTransform, Finset.sum_apply, h_prod, ← prod_coe_sort s]
  exact (h_indep.restrict s).integral_fun_prod_comp (fun i ↦ h_meas i i.prop)
    fun i ↦ hχ i i.prop

end ZTransform

variable {X : Ω → ℕ} {t s : ℝ}

/-- Probability generating function of an `ℕ`-valued random variable `X`: the function
`t ↦ μ[t ^ X]`. This is the Z-transform of `X` at the character `n ↦ t ^ n` of `ℕ`. -/
abbrev pgf (X : Ω → ℕ) (μ : Measure Ω) (t : ℝ) : ℝ :=
  zTransform X μ (.natPow t)

/-- Multivariate probability generating function of a random variable `X` valued in `ι → ℕ`: the
function `t ↦ μ[∏ i, t i ^ X i]`. This is the Z-transform of `X` at the character
`n ↦ ∏ i, t i ^ n i` of `ι → ℕ`. -/
abbrev mPGF {ι : Type*} [Fintype ι] (X : Ω → ι → ℕ) (μ : Measure Ω) (t : ι → ℝ) : ℝ :=
  zTransform X μ (.piNatPow t)

lemma pgf_eq_integral : pgf X μ t = μ[fun ω ↦ t ^ X ω] := rfl

lemma mPGF_eq_integral {ι : Type*} [Fintype ι] {X : Ω → ι → ℕ} {t : ι → ℝ} :
    mPGF X μ t = μ[fun ω ↦ ∏ i, t i ^ X ω i] := rfl

/-- In one variable, the multivariate generating function is the generating function. -/
lemma mPGF_eq_pgf {ι : Type*} [Fintype ι] [Unique ι] {X : Ω → ι → ℕ} {t : ι → ℝ} :
    mPGF X μ t = pgf (fun ω ↦ X ω default) μ (t default) := by
  simp [mPGF_eq_integral, pgf_eq_integral]

@[simp]
lemma pgf_one [IsProbabilityMeasure μ] : pgf X μ 1 = 1 := by simp [pgf_eq_integral]

@[to_fun pgf_fun_const]
lemma pgf_const [IsProbabilityMeasure μ] (c : ℕ) : pgf (Function.const _ c) μ t = t ^ c :=
  zTransform_const c

lemma pgf_nonneg (ht : 0 ≤ t) : 0 ≤ pgf X μ t :=
  zTransform_nonneg fun _ ↦ pow_nonneg ht _

/-- The value at `0` of the generating function is the mass of `{X = 0}`. -/
lemma pgf_zero (hX : AEMeasurable X μ) : pgf X μ 0 = μ.real (X ⁻¹' {0}) := by
  have h_eq : (fun n : ℕ ↦ (0 : ℝ) ^ n) = ({0} : Set ℕ).indicator fun _ ↦ (1 : ℝ) := by
    ext n
    by_cases h : n = 0 <;> simp [h]
  rw [pgf, ← zTransform_id_map hX (by fun_prop), ← pgf, pgf_eq_integral]
  simp only [id_eq]
  rw [h_eq, integral_indicator_const _ (measurableSet_singleton 0),
    smul_eq_mul, mul_one, Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable hX (measurableSet_singleton 0)]

/-- The generating function evaluated at `exp s` is the moment-generating function of `X`
viewed as a real random variable. -/
lemma pgf_exp_eq_mgf (s : ℝ) : pgf X μ (exp s) = mgf (fun ω ↦ (X ω : ℝ)) μ s := by
  simp [pgf_eq_integral, mgf, ← Real.exp_natCast_mul, mul_comm s]

/-- For `|t| ≤ 1` the integrand defining `pgf` is integrable with respect to any finite
measure: the generating function of an `ℕ`-valued variable is well-defined on `[-1, 1]`. -/
lemma integrable_pow_pgf [IsFiniteMeasure μ] (hX : AEMeasurable X μ) (ht : |t| ≤ 1) :
    Integrable (fun ω ↦ t ^ X ω) μ := by
  apply (integrable_const 1).mono' (by fun_prop)
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg t) ht

@[gcongr]
lemma pgf_mono_of_integrable (ht : 0 ≤ t) (hts : t ≤ s)
    (hs : Integrable (fun ω ↦ s ^ X ω) μ) : pgf X μ t ≤ pgf X μ s :=
  zTransform_mono (fun _ ↦ pow_nonneg ht _) (fun _ ↦ pow_le_pow_left₀ ht hts _) hs

/-- The generating function is monotone on `[0, 1]`. -/
@[gcongr]
lemma pgf_mono [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) : pgf X μ t ≤ pgf X μ s := by
  apply pgf_mono_of_integrable ht hts
  apply integrable_pow_pgf hX
  rwa [abs_of_nonneg (ht.trans hts)]

lemma abs_pgf_le_one [IsProbabilityMeasure μ] (ht : |t| ≤ 1) : |pgf X μ t| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine norm_zTransform_le_one fun n ↦ ?_
  simpa using pow_le_one₀ (abs_nonneg t) ht

@[bound]
lemma pgf_le_one [IsProbabilityMeasure μ] (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    pgf X μ t ≤ 1 :=
  (le_abs_self _).trans (abs_pgf_le_one (by rwa [abs_of_nonneg ht₀]))

/-- Power-series form of the generating function: the point masses of `X` are the
coefficients of the series summing to `pgf X μ t`. -/
lemma hasSum_pgf [IsFiniteMeasure μ] (hX : AEMeasurable X μ) (ht : |t| ≤ 1) :
    HasSum (fun n ↦ μ.real (X ⁻¹' {n}) * t ^ n) (pgf X μ t) :=
  hasSum_zTransform hX (integrable_pow_pgf hX ht)

/-- Power-series form of the generating function:
`pgf X μ t = ∑' n, μ.real (X ⁻¹' {n}) * t ^ n`. Both sides are `0` when the series does not
converge. -/
lemma pgf_eq_tsum [IsFiniteMeasure μ] (hX : AEMeasurable X μ) :
    pgf X μ t = ∑' n, μ.real (X ⁻¹' {n}) * t ^ n :=
  zTransform_eq_tsum hX

lemma summable_pgf [IsFiniteMeasure μ] (hX : AEMeasurable X μ) (ht : |t| ≤ 1) :
    Summable fun n ↦ μ.real (X ⁻¹' {n}) * t ^ n :=
  (hasSum_pgf hX ht).summable

section Uniqueness

open FormalMultilinearSeries

/-- On the open unit ball, the generating function is the sum of the power series whose
coefficients are the point masses of `X`. -/
lemma hasFPowerSeriesOnBall_pgf [IsFiniteMeasure μ] (hX : AEMeasurable X μ) :
    HasFPowerSeriesOnBall (pgf X μ) (ofScalars ℝ fun n ↦ μ.real (X ⁻¹' {n})) 0 1 where
  r_le := by
    apply (ofScalars ℝ fun n ↦ μ.real (X ⁻¹' {n})).le_radius_of_summable
    simpa [ofScalars_norm] using (summable_pgf hX (t := 1) (by simp)).norm
  r_pos := zero_lt_one
  hasSum {y} hy := by
    have hy : |y| < 1 := by
      rwa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_lt_one] at hy
    simp only [ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hasSum_pgf hX hy.le

/-- **The probability generating function determines the law.** If the generating functions
of two `ℕ`-valued random variables with respect to finite measures agree at points accumulating
at `0`, then the two distributions agree. -/
-- TODO: Prove from a general result about `zTransform`. See Hewitt and Zuckerman.
theorem map_eq_of_pgf_frequently_eq {Ω' : Type*} {m' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {Y : Ω' → ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν)
    (h : ∃ᶠ t in 𝓝[≠] (0 : ℝ), pgf X μ t = pgf Y ν t) :
    μ.map X = ν.map Y := by
  have hpa := (hasFPowerSeriesOnBall_pgf hX).hasFPowerSeriesAt
  have hpb := (hasFPowerSeriesOnBall_pgf hY).hasFPowerSeriesAt
  have h_eq : pgf X μ =ᶠ[𝓝 0] pgf Y ν :=
    (AnalyticAt.frequently_eq_iff_eventually_eq hpa.analyticAt hpb.analyticAt).mp h
  have h_coeff := ofScalars_series_injective ℝ ℝ
    (hpa.eq_formalMultilinearSeries_of_eventually hpb h_eq)
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hX (measurableSet_singleton n),
    Measure.map_apply_of_aemeasurable hY (measurableSet_singleton n)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
    (congrFun h_coeff n)

/-- **The probability generating function determines the law.** If the generating functions
of two `ℕ`-valued random variables with respect to finite measures agree on `(0, c)` for some
`c > 0`, then the two distributions agree. -/
theorem map_eq_of_pgf_eq {Ω' : Type*} {m' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {Y : Ω' → ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν) {c : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → t < c → pgf X μ t = pgf Y ν t) :
    μ.map X = ν.map Y := by
  apply map_eq_of_pgf_frequently_eq hX hY
  refine (Eventually.frequently ?_).filter_mono (nhdsGT_le_nhdsNE 0)
  filter_upwards [Ioo_mem_nhdsGT hc] with t ⟨ht₀, htc⟩ using h t ht₀ htc

end Uniqueness

section IndepFun

/-- This is a trivial application of `IndepFun.comp` but it will come up frequently: if `X`
and `Y` are independent, so are `t ^ X` and `s ^ Y`. -/
theorem IndepFun.pow_nat {Y : Ω → ℕ} (h_indep : X ⟂ᵢ[μ] Y) (t s : ℝ) :
    (fun ω ↦ t ^ X ω) ⟂ᵢ[μ] fun ω ↦ s ^ Y ω :=
  h_indep.comp Measurable.of_discrete Measurable.of_discrete

/-- The generating function of a sum of independent variables is the product of the
generating functions. -/
@[to_fun pgf_fun_add]
theorem IndepFun.pgf_add {Y : Ω → ℕ} (h_indep : X ⟂ᵢ[μ] Y)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    pgf (X + Y) μ t = pgf X μ t * pgf Y μ t :=
  h_indep.zTransform_add hX hY (by fun_prop) (by fun_prop)

/-- The generating function of a sum of finitely many independent variables is the product of
the generating functions. -/
@[to_fun pgf_fun_sum]
theorem iIndepFun.pgf_sum {ι : Type*} {X : ι → Ω → ℕ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ) :
    pgf (∑ i ∈ s, X i) μ t = ∏ i ∈ s, pgf (X i) μ t :=
  h_indep.zTransform_sum h_meas fun _ _ ↦ by fun_prop

end IndepFun

end ProbabilityTheory
