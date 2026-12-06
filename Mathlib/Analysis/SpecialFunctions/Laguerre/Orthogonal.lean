/-
Copyright (c) 2026 Loreto Parisi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Loreto Parisi
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Laguerre.Basic

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Cast

/-!
# Orthogonality of the generalized Laguerre polynomials

For real `α > -1`, the generalized Laguerre polynomials `genLaguerre α n` are orthogonal with
respect to the weight `x ^ α * exp (-x)` on `(0, ∞)`:
`∫ x in Ioi 0, x ^ α * exp (-x) * L_m^{(α)}(x) * L_n^{(α)}(x) = δ_{mn} Γ(n + α + 1) / n!`.

## Main definitions

* `Polynomial.laguerreMeasure α`: the measure `x ^ α * exp (-x) dx` on `(0, ∞)`.

## Main results

* `Polynomial.integral_pow_laguerreMeasure`: the moments `∫ x ^ j ∂(laguerreMeasure α)` are
  `Γ(α + j + 1)`.
* `Polynomial.integral_eval_mul_genLaguerre_of_natDegree_lt`: `L_n^{(α)}` is orthogonal to every
  polynomial of degree `< n`.
* `Polynomial.integral_genLaguerre_mul_genLaguerre`: the orthogonality relations, and
  `Polynomial.setIntegral_genLaguerre_mul_genLaguerre`, the same statement written as an integral
  over `Ioi 0` against the weight `x ^ α * exp (-x)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Real

open scoped Nat ENNReal NNReal

namespace Polynomial

/-- The measure `x ^ α * exp (-x) dx` on `(0, ∞)`, with respect to which the generalized Laguerre
polynomials `genLaguerre α n` are orthogonal (for `α > -1`). -/
def laguerreMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x ↦ ((x ^ α * exp (-x)).toNNReal : ℝ≥0∞)

variable {α : ℝ}

lemma measurable_laguerreDensity (α : ℝ) :
    Measurable fun x : ℝ ↦ (x ^ α * exp (-x)).toNNReal := by
  fun_prop

lemma laguerreDensity_smul_eq {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) (c : ℝ) :
    (x ^ α * exp (-x)).toNNReal • c = x ^ α * exp (-x) * c := by
  rw [NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (mul_nonneg (rpow_nonneg (le_of_lt hx) _) (exp_pos _).le)]

theorem integral_laguerreMeasure (α : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂laguerreMeasure α = ∫ x in Ioi 0, x ^ α * exp (-x) * g x := by
  rw [laguerreMeasure, integral_withDensity_eq_integral_smul (measurable_laguerreDensity α)]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ laguerreDensity_smul_eq hx _

theorem integrable_laguerreMeasure_iff {g : ℝ → ℝ} :
    Integrable g (laguerreMeasure α) ↔
      IntegrableOn (fun x ↦ x ^ α * exp (-x) * g x) (Ioi 0) := by
  rw [laguerreMeasure, integrable_withDensity_iff_integrable_smul (measurable_laguerreDensity α)]
  exact integrableOn_congr_fun (fun x hx ↦ laguerreDensity_smul_eq hx _) measurableSet_Ioi

lemma laguerreMeasure_Iic : laguerreMeasure α (Iic 0) = 0 := by
  rw [laguerreMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  simp [Iic_inter_Ioi]

lemma ae_laguerreMeasure_pos : ∀ᵐ x ∂laguerreMeasure α, 0 < x := by
  rw [ae_iff]
  convert laguerreMeasure_Iic (α := α) using 2
  ext x
  simp

lemma laguerreMeasure_absolutelyContinuous :
    laguerreMeasure α ≪ volume.restrict (Ioi 0) :=
  withDensity_absolutelyContinuous _ _

/-- A property holding almost everywhere for `laguerreMeasure α` holds for almost every `x > 0`
with respect to Lebesgue measure. -/
lemma ae_restrict_Ioi_of_ae_laguerreMeasure {p : ℝ → Prop}
    (h : ∀ᵐ x ∂laguerreMeasure α, p x) : ∀ᵐ x ∂volume.restrict (Ioi 0), p x := by
  rw [laguerreMeasure, ae_withDensity_iff (measurable_laguerreDensity α).coe_nnreal_ennreal] at h
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hx0
  refine hx (ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 ?_).ne')
  exact mul_pos (rpow_pos_of_pos hx0 _) (exp_pos _)

lemma integrable_pow_laguerreMeasure (hα : -1 < α) (j : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ j) (laguerreMeasure α) := by
  rw [integrable_laguerreMeasure_iff]
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  refine (GammaIntegral_convergent (s := α + j + 1) (by linarith)).congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show α + j + 1 - 1 = α + j by ring, rpow_add hx, rpow_natCast]
  ring

theorem integral_pow_laguerreMeasure (hα : -1 < α) (j : ℕ) :
    ∫ x, x ^ j ∂laguerreMeasure α = Gamma (α + j + 1) := by
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  rw [integral_laguerreMeasure, Gamma_eq_integral (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [show α + j + 1 - 1 = α + j by ring, rpow_add hx, rpow_natCast]
  ring

lemma isFiniteMeasure_laguerreMeasure (hα : -1 < α) : IsFiniteMeasure (laguerreMeasure α) := by
  have := integrable_pow_laguerreMeasure hα 0
  simp only [pow_zero] at this
  exact (integrable_const_iff.1 this).resolve_left one_ne_zero

theorem integrable_eval_laguerreMeasure (hα : -1 < α) (p : ℝ[X]) :
    Integrable (fun x ↦ p.eval x) (laguerreMeasure α) := by
  simp_rw [eval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ ↦ (integrable_pow_laguerreMeasure hα i).const_mul _

theorem integrable_eval_mul_eval_laguerreMeasure (hα : -1 < α) (p q : ℝ[X]) :
    Integrable (fun x ↦ p.eval x * q.eval x) (laguerreMeasure α) := by
  simpa only [eval_mul] using integrable_eval_laguerreMeasure hα (p * q)

theorem integral_eval_laguerreMeasure (hα : -1 < α) (p : ℝ[X]) :
    ∫ x, p.eval x ∂laguerreMeasure α =
      ∑ i ∈ range (p.natDegree + 1), p.coeff i * Gamma (α + i + 1) := by
  simp_rw [eval_eq_sum_range]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_pow_laguerreMeasure hα i).const_mul _]
  simp_rw [integral_const_mul, integral_pow_laguerreMeasure hα]

/-! ### Alternating binomial sums of rising factorials -/

/-- `Γ(x + i) = x^{(i)} Γ(x)` for `x > 0`. -/
private lemma Gamma_add_nat_eq {x : ℝ} (hx : 0 < x) (i : ℕ) :
    Gamma (x + i) = (ascPochhammer ℝ i).eval x * Gamma x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity), ih, ascPochhammer_succ_eval]
    ring

open fwdDiff in
private lemma alt_sum_eq_fwdDiff (f : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * f (y + k) =
      (-1) ^ n * Δ_[1]^[n] f y := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by have := mem_range.1 hk; omega⟩
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add]
  have : ((-1 : ℝ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(-1 : ℝ) ^ k * (k + d).choose k * f (y + k)) * this

private lemma alt_sum_ascPochhammer_of_lt {i n : ℕ} (h : i < n) (y : ℝ) :
    ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ i).eval (y + k) =
      0 := by
  rw [alt_sum_eq_fwdDiff (ascPochhammer ℝ i).eval n y, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (by rwa [ascPochhammer_natDegree]), Pi.zero_apply, mul_zero]

private lemma alt_sum_ascPochhammer_self (n : ℕ) (y : ℝ) :
    ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ n).eval (y + k) =
      (-1) ^ n * n ! := by
  have h := Polynomial.fwdDiff_iter_degree_eq_factorial (ascPochhammer ℝ n)
  rw [ascPochhammer_natDegree, (monic_ascPochhammer ℝ n).leadingCoeff, one_smul] at h
  rw [alt_sum_eq_fwdDiff (ascPochhammer ℝ n).eval n y, h]
  simp

/-- The moments of `L_n^{(α)}` against the Laguerre measure, as an alternating sum. -/
private lemma coeff_genLaguerre_mul_Gamma (hα : -1 < α) (j k m : ℕ) :
    (genLaguerre α (k + m)).coeff k * Gamma (α + ↑(k + j) + 1) =
      Gamma (α + ↑(k + m) + 1) / ↑(k + m)! *
        ((-1) ^ k * ((k + m).choose k : ℝ) * (ascPochhammer ℝ j).eval (α + 1 + k)) := by
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  have hx : 0 < α + 1 + k := by linarith
  have h1 := Gamma_add_nat_eq hx j
  have h2 := Gamma_add_nat_eq hx m
  rw [coeff_genLaguerre_add, Nat.cast_choose ℝ (Nat.le_add_right k m), Nat.add_sub_cancel_left,
    show α + ↑(k + j) + 1 = α + 1 + k + j by push_cast; ring,
    show α + ↑(k + m) + 1 = α + 1 + k + m by push_cast; ring, h1, h2,
    show α + k + 1 = α + 1 + k by ring]
  have := (k + m).factorial_ne_zero
  have := k.factorial_ne_zero
  have := m.factorial_ne_zero
  field_simp

private lemma sum_coeff_genLaguerre_mul_Gamma (hα : -1 < α) (j n : ℕ) :
    ∑ k ∈ range (n + 1), (genLaguerre α n).coeff k * Gamma (α + ↑(k + j) + 1) =
      Gamma (α + n + 1) / n ! *
        ∑ k ∈ range (n + 1),
          (-1) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ j).eval (α + 1 + k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h := coeff_genLaguerre_mul_Gamma hα j k (n - k)
  rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk))] at h

/-! ### Orthogonality -/

theorem integral_pow_mul_genLaguerre (hα : -1 < α) (j n : ℕ) :
    ∫ x, x ^ j * (genLaguerre α n).eval x ∂laguerreMeasure α =
      Gamma (α + n + 1) / n ! *
        ∑ k ∈ range (n + 1),
          (-1) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ j).eval (α + 1 + k) := by
  rw [← sum_coeff_genLaguerre_mul_Gamma hα]
  simp_rw [eval_eq_sum_range, natDegree_genLaguerre, Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ ↦ ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [show ∀ x : ℝ, x ^ j * ((genLaguerre α n).coeff k * x ^ k) =
      (genLaguerre α n).coeff k * x ^ (k + j) from fun x ↦ by ring]
    rw [integral_const_mul, integral_pow_laguerreMeasure hα]
  · simp_rw [show ∀ x : ℝ, x ^ j * ((genLaguerre α n).coeff k * x ^ k) =
      (genLaguerre α n).coeff k * x ^ (k + j) from fun x ↦ by ring]
    exact (integrable_pow_laguerreMeasure hα _).const_mul _

theorem integral_pow_mul_genLaguerre_of_lt (hα : -1 < α) {j n : ℕ} (h : j < n) :
    ∫ x, x ^ j * (genLaguerre α n).eval x ∂laguerreMeasure α = 0 := by
  rw [integral_pow_mul_genLaguerre hα, alt_sum_ascPochhammer_of_lt h, mul_zero]

theorem integral_pow_mul_genLaguerre_self (hα : -1 < α) (n : ℕ) :
    ∫ x, x ^ n * (genLaguerre α n).eval x ∂laguerreMeasure α = (-1) ^ n * Gamma (α + n + 1) := by
  rw [integral_pow_mul_genLaguerre hα, alt_sum_ascPochhammer_self]
  have := n.factorial_ne_zero
  field_simp

theorem integral_eval_mul_genLaguerre (hα : -1 < α) (p : ℝ[X]) (n : ℕ) :
    ∫ x, p.eval x * (genLaguerre α n).eval x ∂laguerreMeasure α =
      ∑ i ∈ range (p.natDegree + 1),
        p.coeff i * ∫ x, x ^ i * (genLaguerre α n).eval x ∂laguerreMeasure α := by
  simp_rw [eval_eq_sum_range (p := p), Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · simp_rw [integral_const_mul]
  · refine (integrable_eval_laguerreMeasure hα (C (p.coeff i) * X ^ i * genLaguerre α n)).congr
      (ae_of_all _ fun x ↦ ?_)
    simp [mul_assoc]

/-- `L_n^{(α)}` is orthogonal to all polynomials of degree `< n`. -/
theorem integral_eval_mul_genLaguerre_of_natDegree_lt (hα : -1 < α) {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree < n) :
    ∫ x, p.eval x * (genLaguerre α n).eval x ∂laguerreMeasure α = 0 := by
  rw [integral_eval_mul_genLaguerre hα]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [integral_pow_mul_genLaguerre_of_lt hα
    (lt_of_le_of_lt (Nat.lt_succ_iff.1 (mem_range.1 hi)) hp), mul_zero]

theorem integral_genLaguerre_mul_genLaguerre_self (hα : -1 < α) (n : ℕ) :
    ∫ x, (genLaguerre α n).eval x * (genLaguerre α n).eval x ∂laguerreMeasure α =
      Gamma (α + n + 1) / n ! := by
  rw [integral_eval_mul_genLaguerre hα, natDegree_genLaguerre, sum_range_succ,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [integral_pow_mul_genLaguerre_of_lt hα (mem_range.1 hi), mul_zero],
    zero_add, coeff_genLaguerre_self, integral_pow_mul_genLaguerre_self hα]
  have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (Gamma (α + n + 1) / n !) * this

/-- **Orthogonality of the generalized Laguerre polynomials**: for `α > -1`,
`∫ L_m^{(α)} L_n^{(α)} d(x ^ α e ^ {-x} dx) = δ_{mn} Γ(n + α + 1) / n!`. -/
theorem integral_genLaguerre_mul_genLaguerre (hα : -1 < α) (m n : ℕ) :
    ∫ x, (genLaguerre α m).eval x * (genLaguerre α n).eval x ∂laguerreMeasure α =
      if m = n then Gamma (α + n + 1) / n ! else 0 := by
  rcases lt_trichotomy m n with h | rfl | h
  · rw [ite_eq_right h.ne, integral_eval_mul_genLaguerre_of_natDegree_lt hα (by simpa using h)]
  · rw [ite_eq_left rfl, integral_genLaguerre_mul_genLaguerre_self hα]
  · rw [ite_eq_right h.ne']
    simp_rw [mul_comm ((genLaguerre α m).eval _)]
    exact integral_eval_mul_genLaguerre_of_natDegree_lt hα (by simpa using h)

/-- **Orthogonality of the generalized Laguerre polynomials**, as an integral over `(0, ∞)`. -/
theorem setIntegral_genLaguerre_mul_genLaguerre (hα : -1 < α) (m n : ℕ) :
    ∫ x in Ioi 0, x ^ α * exp (-x) * ((genLaguerre α m).eval x * (genLaguerre α n).eval x) =
      if m = n then Gamma (α + n + 1) / n ! else 0 := by
  rw [← integral_laguerreMeasure, integral_genLaguerre_mul_genLaguerre hα]

end Polynomial
