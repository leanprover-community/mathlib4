/-
Copyright (c) 2026 Quentin Cong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quentin Cong
-/
module

public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Multiplicative Chernoff bounds for sums of independent Bernoulli variables

Let `X i`, `i ∈ s`, be independent random variables with `X i ~ Ber(1, 0, p i)`, and let
`μ = ∑ i ∈ s, p i` be the mean of `S = ∑ i ∈ s, X i`.

## Main results

* `iIndepFun.mgf_sum_bernoulliMeasure`: `mgf S P t = ∏ i ∈ s, (1 - p i + p i * exp t)`.
* `iIndepFun.mgf_sum_bernoulliMeasure_le`: `mgf S P t ≤ exp (μ * (exp t - 1))`.
* `iIndepFun.measureReal_sum_ge_le_exp_mul_bernoulliMeasure`,
  `iIndepFun.measureReal_sum_le_le_exp_mul_bernoulliMeasure`: exponential Markov bounds for a
  fixed `t`.
* `iIndepFun.measureReal_sum_ge_le_bernoulliMeasure`: **multiplicative Chernoff bound**, upper tail:
  for `0 < δ`,
  `P(S ≥ (1 + δ) μ) ≤ exp (-μ * ((1 + δ) * log (1 + δ) - δ))`.
* `iIndepFun.measureReal_sum_le_le_bernoulliMeasure`: **multiplicative Chernoff bound**, lower tail:
  for `0 < δ < 1`,
  `P(S ≤ (1 - δ) μ) ≤ exp (-μ * ((1 - δ) * log (1 - δ) + δ))`.
-/

public section

open MeasureTheory Real Finset unitInterval

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ} {p : ι → I}
  (s : Finset ι)

private lemma one_sub_add_mul_exp_pos (p : I) (t : ℝ) : 0 < 1 - (p : ℝ) + p * exp t := by
  have h1 : 0 ≤ 1 - (p : ℝ) := one_sub_nonneg p
  have h2 : 0 ≤ (p : ℝ) := nonneg p
  have h3 : 0 < exp t := exp_pos t
  nlinarith [mul_nonneg h1 h3.le, mul_nonneg h2 (mul_pos h3 h3).le]

/-- A version of `iIndepFun.mgf_sum₀` that only needs the summands in `s` to be
a.e.-measurable. -/
private lemma iIndepFun.mgf_sum_of_aemeasurable (h_indep : iIndepFun X P)
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) P) (t : ℝ) :
    mgf (∑ i ∈ s, X i) P t = ∏ i ∈ s, mgf (X i) P t := by
  have h := (h_indep.precomp (Subtype.val_injective (p := (· ∈ s)))).mgf_sum₀ (t := t)
    (fun i ↦ h_meas i i.property) univ
  rwa [Finset.sum_coe_sort s X, Finset.prod_coe_sort s (fun i ↦ mgf (X i) P t)] at h

/-- The moment-generating function of a sum of independent Bernoulli random variables. -/
theorem iIndepFun.mgf_sum_bernoulliMeasure (h_indep : iIndepFun X P)
    (h_law : ∀ i ∈ s, HasLaw (X i) Ber(1, 0, p i) P) (t : ℝ) :
    mgf (∑ i ∈ s, X i) P t = ∏ i ∈ s, (1 - (p i : ℝ) + p i * exp t) := by
  rw [h_indep.mgf_sum_of_aemeasurable s (fun i hi ↦ (h_law i hi).aemeasurable)]
  exact prod_congr rfl fun i hi ↦ mgf_bernoulliMeasure (h_law i hi) t

/-- The moment-generating function of a sum of independent Bernoulli random variables is
bounded by `exp (μ * (exp t - 1))`, where `μ` is the mean of the sum. -/
theorem iIndepFun.mgf_sum_bernoulliMeasure_le (h_indep : iIndepFun X P)
    (h_law : ∀ i ∈ s, HasLaw (X i) Ber(1, 0, p i) P) (t : ℝ) :
    mgf (∑ i ∈ s, X i) P t ≤ exp ((∑ i ∈ s, (p i : ℝ)) * (exp t - 1)) := by
  rw [h_indep.mgf_sum_of_aemeasurable s (fun i hi ↦ (h_law i hi).aemeasurable)]
  calc
    ∏ i ∈ s, mgf (X i) P t ≤ ∏ i ∈ s, exp (p i * (exp t - 1)) :=
        prod_le_prod₀ (fun i _ ↦ mgf_nonneg) (fun i hi ↦ mgf_bernoulliMeasure_le (h_law i hi) t)
    _ = exp ((∑ i ∈ s, (p i : ℝ)) * (exp t - 1)) := by rw [← exp_sum, sum_mul]

/-- `exp (t * S)` is integrable: its integral, the moment-generating function, is nonzero. -/
private lemma iIndepFun.integrable_exp_mul_sum_bernoulliMeasure (h_indep : iIndepFun X P)
    (h_law : ∀ i ∈ s, HasLaw (X i) Ber(1, 0, p i) P) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * (∑ i ∈ s, X i) ω)) P := by
  apply Integrable.of_integral_ne_zero
  change mgf (∑ i ∈ s, X i) P t ≠ 0
  rw [h_indep.mgf_sum_bernoulliMeasure s h_law]
  exact (prod_pos fun i _ ↦ one_sub_add_mul_exp_pos (p i) t).ne'

/-- Upper tail bound for a sum of independent Bernoulli random variables, for fixed `t > 0`. -/
theorem iIndepFun.measureReal_sum_ge_le_exp_mul_bernoulliMeasure (h_indep : iIndepFun X P)
    (h_law : ∀ i ∈ s, HasLaw (X i) Ber(1, 0, p i) P) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    P.real {ω | a ≤ ∑ i ∈ s, X i ω} ≤
      exp (-t * a + (∑ i ∈ s, (p i : ℝ)) * (exp t - 1)) := by
  have := h_indep.isProbabilityMeasure
  have h := measure_ge_le_exp_mul_mgf a ht.le
    (h_indep.integrable_exp_mul_sum_bernoulliMeasure s h_law t)
  simp only [Finset.sum_apply] at h
  calc
    _ ≤ exp (-t * a) * mgf (∑ i ∈ s, X i) P t := h
    _ ≤ exp (-t * a) * exp ((∑ i ∈ s, (p i : ℝ)) * (exp t - 1)) :=
        mul_le_mul_of_nonneg_left (h_indep.mgf_sum_bernoulliMeasure_le s h_law t) (exp_pos _).le
    _ = exp (-t * a + (∑ i ∈ s, (p i : ℝ)) * (exp t - 1)) := (exp_add _ _).symm

/-- Lower tail bound for a sum of independent Bernoulli random variables, for fixed `t ≤ 0`. -/
theorem iIndepFun.measureReal_sum_le_le_exp_mul_bernoulliMeasure (h_indep : iIndepFun X P)
    (h_law : ∀ i ∈ s, HasLaw (X i) Ber(1, 0, p i) P) {t : ℝ} (ht : t ≤ 0) (a : ℝ) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ a} ≤
      exp (-t * a + (∑ i ∈ s, (p i : ℝ)) * (exp t - 1)) := by
  have := h_indep.isProbabilityMeasure
  have h := measure_le_le_exp_mul_mgf a ht
    (h_indep.integrable_exp_mul_sum_bernoulliMeasure s h_law t)
  simp only [Finset.sum_apply] at h
  calc
    _ ≤ exp (-t * a) * mgf (∑ i ∈ s, X i) P t := h
    _ ≤ exp (-t * a) * exp ((∑ i ∈ s, (p i : ℝ)) * (exp t - 1)) :=
        mul_le_mul_of_nonneg_left (h_indep.mgf_sum_bernoulliMeasure_le s h_law t) (exp_pos _).le
    _ = exp (-t * a + (∑ i ∈ s, (p i : ℝ)) * (exp t - 1)) := (exp_add _ _).symm

/-- **Multiplicative Chernoff bound**, upper tail: for `0 < δ`,
`P(S ≥ (1 + δ) μ) ≤ exp (-μ * ((1 + δ) * log (1 + δ) - δ))`. -/
theorem iIndepFun.measureReal_sum_ge_le_bernoulliMeasure (h_indep : iIndepFun X P)
    (h_law : ∀ i ∈ s, HasLaw (X i) Ber(1, 0, p i) P) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | (1 + δ) * (∑ i ∈ s, (p i : ℝ)) ≤ ∑ i ∈ s, X i ω} ≤
      exp (-((∑ i ∈ s, (p i : ℝ)) * ((1 + δ) * log (1 + δ) - δ))) := by
  have ht : 0 < log (1 + δ) := log_pos (by linarith)
  have h := h_indep.measureReal_sum_ge_le_exp_mul_bernoulliMeasure s h_law ht
    ((1 + δ) * ∑ i ∈ s, (p i : ℝ))
  rw [exp_log (by linarith)] at h
  have e : -((∑ i ∈ s, (p i : ℝ)) * ((1 + δ) * log (1 + δ) - δ)) =
      -log (1 + δ) * ((1 + δ) * ∑ i ∈ s, (p i : ℝ)) + (∑ i ∈ s, (p i : ℝ)) * (1 + δ - 1) := by
    ring
  rw [e]
  exact h

/-- **Multiplicative Chernoff bound**, lower tail: for `0 < δ < 1`,
`P(S ≤ (1 - δ) μ) ≤ exp (-μ * ((1 - δ) * log (1 - δ) + δ))`. -/
theorem iIndepFun.measureReal_sum_le_le_bernoulliMeasure (h_indep : iIndepFun X P)
    (h_law : ∀ i ∈ s, HasLaw (X i) Ber(1, 0, p i) P) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, (p i : ℝ))} ≤
      exp (-((∑ i ∈ s, (p i : ℝ)) * ((1 - δ) * log (1 - δ) + δ))) := by
  have ht : log (1 - δ) ≤ 0 := log_nonpos (by linarith) (by linarith)
  have h := h_indep.measureReal_sum_le_le_exp_mul_bernoulliMeasure s h_law ht
    ((1 - δ) * ∑ i ∈ s, (p i : ℝ))
  rw [exp_log (by linarith)] at h
  have e : -((∑ i ∈ s, (p i : ℝ)) * ((1 - δ) * log (1 - δ) + δ)) =
      -log (1 - δ) * ((1 - δ) * ∑ i ∈ s, (p i : ℝ)) + (∑ i ∈ s, (p i : ℝ)) * (1 - δ - 1) := by
    ring
  rw [e]
  exact h

end ProbabilityTheory
