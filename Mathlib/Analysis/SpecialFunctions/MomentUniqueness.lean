/-
Copyright (c) 2026 Loreto Parisi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Loreto Parisi
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Uniqueness for moments on the half-line

If `u : ℝ → E` satisfies `∫₀^∞ ‖u x‖ e^{δ x} dx < ∞` for some `δ > 0` and all its moments
`∫₀^∞ x ^ k • u x dx` vanish, then `u = 0` almost everywhere on `(0, ∞)`.

The exponential integrability condition cannot be dropped: there are nonzero functions on
`(0, ∞)` all of whose moments vanish (Stieltjes).

## Main results

* `MeasureTheory.ae_eq_zero_of_forall_setIntegral_Ioi_pow_smul_eq_zero`: the uniqueness statement.
* `MeasureTheory.setIntegral_Ioi_smul_eq_zero_of_forall_pow_smul_eq_zero`: under the same
  hypotheses, `∫₀^∞ g x • u x dx = 0` for every continuous compactly supported `g`.

## Implementation notes

The proof avoids Fourier and Laplace transforms. Expanding `exp (-δ x / 2)` in its Taylor series
under the integral (dominated by a multiple of `‖u x‖ e^{δ x}`) shows that
`∫₀^∞ x ^ k * exp (-(m δ / 2) x) • u x dx = 0` for all `k m : ℕ`. A continuous compactly
supported `g` is then written as `t * H t` with `t = exp (-δ x / 2) ∈ (0, 1]`, and the Weierstrass
approximation theorem applied to `H` gives `∫ g • u = 0`. Finally a locally integrable function
orthogonal to all smooth compactly supported functions vanishes almost everywhere
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).

This is the argument of `Polynomial.ae_eq_zero_of_forall_integral_mul_genLaguerre_eq_zero`
abstracted from the Laguerre weight.
-/

@[expose] public section

noncomputable section

open Set Finset Real Filter Topology

open scoped Nat

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E} {δ : ℝ}

/-- `x ^ k ≤ k! / d ^ k * exp (d * x)` for `x ≥ 0` and `d > 0`. -/
lemma pow_le_factorial_div_mul_exp {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (k : ℕ) :
    x ^ k ≤ k ! / d ^ k * exp (d * x) := by
  have h := pow_div_factorial_le_exp _ (mul_nonneg hd.le hx) k
  have hk : (0 : ℝ) < k ! := by positivity
  have hdk : 0 < d ^ k := pow_pos hd k
  rw [div_le_iff₀ hk, mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hdk]
  nlinarith

lemma aestronglyMeasurable_of_integrableOn_exp_smul
    (hu : IntegrableOn (fun x ↦ exp (δ * x) • u x) (Ioi 0)) :
    AEStronglyMeasurable u (volume.restrict (Ioi 0)) := by
  have h : AEStronglyMeasurable (fun x ↦ exp (-(δ * x)) • (exp (δ * x) • u x))
      (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ exp (-(δ * x))).aestronglyMeasurable.smul
      hu.aestronglyMeasurable
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]

/-- Under exponential integrability, `x ^ k * exp (c * x) • u x` is integrable for `c < δ`. -/
lemma integrableOn_pow_mul_exp_smul (hu : IntegrableOn (fun x ↦ exp (δ * x) • u x) (Ioi 0))
    (k : ℕ) {c : ℝ} (hc : c < δ) :
    IntegrableOn (fun x ↦ (x ^ k * exp (c * x)) • u x) (Ioi 0) := by
  have hd : 0 < δ - c := by linarith
  refine Integrable.mono' (hu.norm.const_mul (k ! / (δ - c) ^ k))
    ((by fun_prop : Continuous fun x : ℝ ↦ x ^ k * exp (c * x)).aestronglyMeasurable.smul
      (aestronglyMeasurable_of_integrableOn_exp_smul hu)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have h1 := pow_le_factorial_div_mul_exp hx0 hd k
  have h2 : x ^ k * exp (c * x) ≤ k ! / (δ - c) ^ k * exp (δ * x) := by
    calc x ^ k * exp (c * x) ≤ k ! / (δ - c) ^ k * exp ((δ - c) * x) * exp (c * x) := by gcongr
      _ = k ! / (δ - c) ^ k * exp (δ * x) := by rw [mul_assoc, ← exp_add]; ring_nf
  calc x ^ k * exp (c * x) * ‖u x‖ ≤ k ! / (δ - c) ^ k * exp (δ * x) * ‖u x‖ := by gcongr
    _ = _ := by ring

lemma integrableOn_of_integrableOn_exp_smul (hδ : 0 < δ)
    (hu : IntegrableOn (fun x ↦ exp (δ * x) • u x) (Ioi 0)) : IntegrableOn u (Ioi 0) := by
  simpa using integrableOn_pow_mul_exp_smul hu 0 (c := 0) hδ

private lemma hasSum_pow_div_factorial (x : ℝ) : HasSum (fun n ↦ x ^ n / n !) (exp x) := by
  rw [exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Vanishing moments propagate to the functions `x ^ k * exp (-(m * δ / 2) * x)`. -/
lemma setIntegral_Ioi_pow_mul_exp_smul_eq_zero (hδ : 0 < δ)
    (hu : IntegrableOn (fun x ↦ exp (δ * x) • u x) (Ioi 0))
    (h : ∀ k : ℕ, ∫ x in Ioi 0, x ^ k • u x = 0) (m k : ℕ) :
    ∫ x in Ioi 0, (x ^ k * exp (-(m * (δ / 2)) * x)) • u x = 0 := by
  set d := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  have hint : ∀ (m k : ℕ), IntegrableOn (fun x ↦ (x ^ k * exp (-(m * d) * x)) • u x) (Ioi 0) :=
    fun m k ↦ integrableOn_pow_mul_exp_smul hu k (by
      have : (0 : ℝ) ≤ m * d := by positivity
      linarith)
  induction m generalizing k with
  | zero => simpa using h k
  | succ m ih =>
    let F : ℕ → ℝ → E := fun N x ↦
      (x ^ k * exp (-(m * d) * x) * ∑ j ∈ range N, (-d * x) ^ j / j !) • u x
    have hrw : ∀ N x, F N x = ∑ j ∈ range N,
        ((-d) ^ j / j ! : ℝ) • ((x ^ (k + j) * exp (-(m * d) * x)) • u x) := by
      intro N x
      simp only [F, Finset.mul_sum, Finset.sum_smul, smul_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [pow_add, mul_pow]
      ring
    have hF : ∀ N, ∫ x in Ioi 0, F N x = 0 := by
      intro N
      simp_rw [hrw N]
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [integral_smul, ih, smul_zero]
      · intro j _
        exact (hint m (k + j)).smul _
    have hlim : Tendsto (fun N ↦ ∫ x in Ioi 0, F N x) atTop
        (𝓝 (∫ x in Ioi 0, (x ^ k * exp (-(m * d) * x) * exp (-d * x)) • u x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (x ^ k * exp (d * x)) * ‖u x‖) (fun N ↦ ?_) ?_ (fun N ↦ ?_) ?_
      · have hc : Continuous fun x : ℝ ↦
            x ^ k * exp (-(m * d) * x) * ∑ j ∈ range N, (-d * x) ^ j / j ! := by fun_prop
        exact hc.aestronglyMeasurable.smul (aestronglyMeasurable_of_integrableOn_exp_smul hu)
      · refine (integrableOn_pow_mul_exp_smul hu k (c := d) (by linarith)).norm.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : (0 : ℝ) < x := hx
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
        simp only [F, norm_smul, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg (pow_nonneg hx0 k), abs_of_pos (exp_pos _)]
        have hS : |∑ j ∈ range N, (-d * x) ^ j / j !| ≤ exp (d * x) := calc
          |∑ j ∈ range N, (-d * x) ^ j / j !|
              ≤ ∑ j ∈ range N, |(-d * x) ^ j / j !| := abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ range N, (d * x) ^ j / j ! := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_div, abs_pow, neg_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ d * x),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ j !)]
          _ ≤ exp (d * x) := sum_le_exp_of_nonneg (by positivity) N
        have he : exp (-(m * d) * x) ≤ 1 := exp_le_one_iff.2 (by
          have : (0 : ℝ) ≤ m * d := by positivity
          nlinarith)
        have : x ^ k * exp (-(m * d) * x) * |∑ j ∈ range N, (-d * x) ^ j / j !|
            ≤ x ^ k * exp (d * x) := by
          calc x ^ k * exp (-(m * d) * x) * |∑ j ∈ range N, (-d * x) ^ j / j !|
              ≤ x ^ k * 1 * exp (d * x) := by gcongr
            _ = x ^ k * exp (d * x) := by ring
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      · refine ae_of_all _ fun x ↦ ?_
        exact (((hasSum_pow_div_factorial (-d * x)).tendsto_sum_nat.const_mul _).smul_const _)
    have := tendsto_nhds_unique hlim (by simp_rw [hF]; exact tendsto_const_nhds)
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    congr 1
    rw [mul_assoc, ← exp_add]
    push_cast
    ring_nf

/-- Under the hypotheses of moment uniqueness, `u` is orthogonal to every continuous compactly
supported function. -/
theorem setIntegral_Ioi_smul_eq_zero_of_forall_pow_smul_eq_zero (hδ : 0 < δ)
    (hu : IntegrableOn (fun x ↦ exp (δ * x) • u x) (Ioi 0))
    (h : ∀ k : ℕ, ∫ x in Ioi 0, x ^ k • u x = 0) {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    ∫ x in Ioi 0, g x • u x = 0 := by
  set d := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  have hu1 : IntegrableOn u (Ioi 0) := integrableOn_of_integrableOn_exp_smul hδ hu
  have hexp : ∀ m : ℕ, ∫ x in Ioi 0, exp (-(m * d) * x) • u x = 0 := fun m ↦ by
    simpa using setIntegral_Ioi_pow_mul_exp_smul_eq_zero hδ hu h m 0
  have hint : ∀ m : ℕ, IntegrableOn (fun x ↦ exp (-(m * d) * x) • u x) (Ioi 0) := fun m ↦ by
    have : (0 : ℝ) ≤ m * d := by positivity
    simpa using integrableOn_pow_mul_exp_smul hu 0 (c := -(m * d)) (by linarith)
  obtain ⟨R, hR⟩ := hgc.isCompact.bddAbove
  have hgR : ∀ x, R < x → g x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (not_lt.2 (hR hmem)) hx
  -- `H` is `g` read in the variable `t = exp (-d x)`, divided by `t`
  let H : ℝ → ℝ := fun t ↦ if 0 < t then g (-log t / d) / t else 0
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_or_ge 0 t with ht | ht
    · have : ContinuousAt (fun t ↦ g (-log t / d) / t) t :=
        (hg.continuousAt.comp ((continuousAt_log ht.ne').neg.div_const d)).div
          continuousAt_id ht.ne'
      exact this.congr (eventually_of_mem (Ioi_mem_nhds ht) fun v hv ↦ (ite_eq_left hv).symm)
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) t).congr (eventually_of_mem
        (Iio_mem_nhds (lt_of_le_of_lt ht (exp_pos (-(d * R))))) fun v hv ↦ ?_)
      simp only [H]
      split_ifs with hv0
      · rw [hgR, zero_div]
        have : log v < -(d * R) := by
          rw [← log_exp (-(d * R))]
          exact log_lt_log hv0 hv
        rw [lt_div_iff₀ hd0]
        linarith
      · rfl
  have hHx : ∀ x : ℝ, exp (-d * x) * H (exp (-d * x)) = g x := by
    intro x
    simp only [H, exp_pos, ite_true, log_exp]
    rw [mul_div_cancel₀ _ (exp_pos _).ne']
    congr 1
    field_simp
  set M := ∫ x in Ioi 0, ‖u x‖
  have hgu : IntegrableOn (fun x ↦ g x • u x) (Ioi 0) := by
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
    refine Integrable.mono' (hu1.norm.const_mul C)
      (hg.aestronglyMeasurable.smul hu1.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have key : ∀ ε > 0, ‖∫ x in Ioi 0, g x • u x‖ ≤ ε * M := by
    intro ε hε
    obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 H hH.continuousOn ε hε
    let P : ℝ → ℝ := fun x ↦ exp (-d * x) * Q.eval (exp (-d * x))
    have hPexp : ∀ x, P x • u x = ∑ i ∈ range (Q.natDegree + 1),
        Q.coeff i • (exp (-(((i + 1 : ℕ) : ℝ) * d) * x) • u x) := by
      intro x
      simp only [P, Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_smul, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show exp (-(((i + 1 : ℕ) : ℝ) * d) * x) = exp (-d * x) ^ (i + 1) by
        rw [← exp_natCast_mul]; congr 1; push_cast; ring]
      congr 1
      ring
    have hPint : IntegrableOn (fun x ↦ P x • u x) (Ioi 0) := by
      simp_rw [hPexp]
      exact integrable_finsetSum _ fun i _ ↦ by exact (hint (i + 1)).smul _
    have hP : ∫ x in Ioi 0, P x • u x = 0 := by
      simp_rw [hPexp]
      rw [integral_finsetSum]
      · exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_smul, hexp, smul_zero]
      · intro i _
        exact (hint (i + 1)).smul _
    have hbound : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
        ‖g x • u x - P x • u x‖ ≤ ε * ‖u x‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := hx
      have he0 : 0 < exp (-d * x) := exp_pos _
      have he1 : exp (-d * x) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      have hQx := hQ _ ⟨he0.le, he1⟩
      rw [← sub_smul, norm_smul, ← hHx x, Real.norm_eq_abs]
      simp only [P]
      rw [← mul_sub, abs_mul, abs_of_pos he0, abs_sub_comm]
      have : exp (-d * x) * |Polynomial.eval (exp (-d * x)) Q - H (exp (-d * x))| ≤ 1 * ε := by
        gcongr
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc ‖∫ x in Ioi 0, g x • u x‖
        = ‖∫ x in Ioi 0, (g x • u x - P x • u x)‖ := by
          rw [integral_sub hgu hPint, hP, sub_zero]
      _ ≤ ∫ x in Ioi 0, ε * ‖u x‖ :=
          norm_integral_le_of_norm_le (hu1.norm.const_mul ε) hbound
      _ = ε * M := integral_const_mul _ _
  by_contra hI
  have hM : 0 ≤ M := integral_nonneg fun x ↦ norm_nonneg _
  have hIpos : 0 < ‖∫ x in Ioi 0, g x • u x‖ := norm_pos_iff.2 hI
  have := key (‖∫ x in Ioi 0, g x • u x‖ / (2 * (M + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

variable [CompleteSpace E]

/-- **Uniqueness for moments on the half-line.** If `∫₀^∞ e^{δ x} ‖u x‖ dx < ∞` for some `δ > 0`
and every moment `∫₀^∞ x ^ k • u x dx` vanishes, then `u = 0` almost everywhere on `(0, ∞)`. -/
theorem ae_eq_zero_of_forall_setIntegral_Ioi_pow_smul_eq_zero (hδ : 0 < δ)
    (hu : IntegrableOn (fun x ↦ exp (δ * x) • u x) (Ioi 0))
    (h : ∀ k : ℕ, ∫ x in Ioi 0, x ^ k • u x = 0) :
    u =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hu1 : IntegrableOn u (Ioi 0) := integrableOn_of_integrableOn_exp_smul hδ hu
  have h4 := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    hu1.locallyIntegrableOn fun g hg hgc hgU ↦ by
      have h0 : ∀ x ∉ Ioi (0 : ℝ), g x • u x = 0 := fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hgU hmem), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
      exact setIntegral_Ioi_smul_eq_zero_of_forall_pow_smul_eq_zero hδ hu h hg.continuous hgc
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [h4] with x hx hx0
  exact hx hx0

end MeasureTheory
