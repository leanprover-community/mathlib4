/-
Copyright (c) 2026 Jonathan Thomas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Thomas
-/
module

public import Mathlib.Probability.BerryEsseen.SteinSolution

set_option doc.verso true
set_option doc.verso.module false
set_option doc.verso.suggestions false

/-!
# The per-summand error term in Stein's method

Let `α` be the law of one summand `ξ` and `ν` the law of the leave-one-out sum `W'`, independent
of `ξ`. If `∫ |y| ∂ν ≤ 1` and `ν` satisfies the concentration bound `ν (a, b] ≤ L (b - a) + D`,
then
`|E ξ² · E f'(ξ + W') - E ξ (f (ξ + W') - f W')| ≤ K (E|ξ| · E ξ² + E|ξ|³ / 2) + D · E ξ²`
with `K = 1 + 627 / 1000 + L` and `f = steinSol z`. This is `stein_term`.

## Main definitions

* `steinConv z ν s = ∫ y, steinSolDeriv z (s + y) ∂ν`.

## Main statements

* `stein_term`: the bound above.
-/

@[expose] public section

namespace ProbabilityTheory.BerryEsseen

open MeasureTheory ProbabilityTheory Set Real Filter Topology Function
open scoped Interval

theorem integral_ite_add_le (ν : Measure ℝ) (z s : ℝ) :
    ∫ y, (if s + y ≤ z then (1 : ℝ) else 0) ∂ν = ν.real (Iic (z - s)) := by
  rw [← integral_indicator_one measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have : (y ≤ z - s) ↔ (s + y ≤ z) := le_sub_iff_add_le'
  by_cases h : s + y ≤ z <;> simp [Set.indicator, h, this]

theorem abs_measureReal_Iic_sub_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (L D : ℝ)
    (hc : ∀ a b, a ≤ b → ν.real (Ioc a b) ≤ L * (b - a) + D) (p q : ℝ) :
    |ν.real (Iic p) - ν.real (Iic q)| ≤ L * |p - q| + D := by
  have key : ∀ q p : ℝ, q ≤ p → ν.real (Iic p) - ν.real (Iic q) = ν.real (Ioc q p) := by
    intro q p h
    rw [← Iic_union_Ioc_eq_Iic h, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
    ring
  rcases le_total q p with h | h
  · rw [key q p h, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (by linarith : 0 ≤ p - q)]
    exact hc q p h
  · rw [abs_sub_comm, key p q h, abs_of_nonneg measureReal_nonneg, abs_sub_comm,
      abs_of_nonneg (by linarith : 0 ≤ q - p)]
    exact hc p q h

/-- `steinConv z ν s = ∫ y, steinSolDeriv z (s + y) ∂ν`: the expectation of the Stein
derivative shifted by `s`, against the law `ν` of the leave-one-out sum. -/
noncomputable def steinConv (z : ℝ) (ν : Measure ℝ) (s : ℝ) : ℝ := ∫ y, steinSolDeriv z (s + y) ∂ν

variable (z : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem measurable_steinSolDeriv_add : Measurable fun p : ℝ × ℝ ↦ steinSolDeriv z (p.1 + p.2) :=
  (measurable_steinSolDeriv z).comp (measurable_fst.add measurable_snd)

theorem measurable_steinConv : Measurable (steinConv z ν) :=
  (StronglyMeasurable.integral_prod_right' (ν := ν)
    (f := fun p : ℝ × ℝ ↦ steinSolDeriv z (p.1 + p.2))
    (measurable_steinSolDeriv_add z).stronglyMeasurable).measurable

theorem abs_steinConv_le (s : ℝ) : |steinConv z ν s| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y ↦ steinSolDeriv z (s + y)) (C := 1)
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_steinSolDeriv_le z (s + y))
  simpa [steinConv, Real.norm_eq_abs] using this

theorem intervalIntegrable_steinConv (a b : ℝ) : IntervalIntegrable (steinConv z ν) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (measurable_steinConv z ν).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_steinConv_le z ν w

/-- If `ν` has `∫ |y| ∂ν ≤ 1` and satisfies `ν (a, b] ≤ L * (b - a) + D` with `0 ≤ L`, then
`|steinConv z ν s - steinConv z ν t| ≤ (1 + 627 / 1000 + L) * (|s| + |t|) + D`. -/
theorem abs_steinConv_sub_le (L D : ℝ) (hL : 0 ≤ L) (hy : Integrable (fun y ↦ |y|) ν)
    (hm : ∫ y, |y| ∂ν ≤ 1) (hc : ∀ a b, a ≤ b → ν.real (Ioc a b) ≤ L * (b - a) + D) (s t : ℝ) :
    |steinConv z ν s - steinConv z ν t| ≤ (1 + 627 / 1000 + L) * (|s| + |t|) + D := by
  set A : ℝ → ℝ := fun y ↦ (s + y) * steinSol z (s + y) - (t + y) * steinSol z (t + y) with hA
  set B : ℝ → ℝ := fun y ↦ (if s + y ≤ z then (1 : ℝ) else 0) - (if t + y ≤ z then 1 else 0)
    with hB
  have hAB : ∀ y, steinSolDeriv z (s + y) - steinSolDeriv z (t + y) = A y + B y := by
    intro y; simp only [hA, hB, steinSolDeriv]; ring
  have hint : ∀ u : ℝ, Integrable (fun y ↦ steinSolDeriv z (u + y)) ν := fun u ↦
    Integrable.of_bound
      ((measurable_steinSolDeriv z).comp (measurable_const.add measurable_id)).aestronglyMeasurable
      1 (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_steinSolDeriv_le z _)
  have hindm : ∀ u : ℝ, Measurable fun y : ℝ ↦ if u + y ≤ z then (1 : ℝ) else 0 := fun u ↦
    (Measurable.ite measurableSet_Iic measurable_const measurable_const :
      Measurable fun w : ℝ ↦ if w ≤ z then (1 : ℝ) else 0).comp (measurable_const.add measurable_id)
  have hindi : ∀ u : ℝ, Integrable (fun y : ℝ ↦ if u + y ≤ z then (1 : ℝ) else 0) ν := fun u ↦
    Integrable.of_bound (hindm u).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by split_ifs <;> norm_num)
  have hBint : Integrable B ν := (hindi s).sub (hindi t)
  have hAeq : A = fun y ↦ (steinSolDeriv z (s + y) - steinSolDeriv z (t + y)) - B y :=
    funext fun y ↦ by rw [hAB]; ring
  have hAint : Integrable A ν := by rw [hAeq]; exact ((hint s).sub (hint t)).sub hBint
  have hsplit : steinConv z ν s - steinConv z ν t = ∫ y, A y ∂ν + ∫ y, B y ∂ν := by
    unfold steinConv
    rw [← integral_sub (hint s) (hint t), ← integral_add hAint hBint]
    exact integral_congr_ae (ae_of_all _ fun y ↦ hAB y)
  have hBval : ∫ y, B y ∂ν = ν.real (Iic (z - s)) - ν.real (Iic (z - t)) := by
    simp only [hB]; rw [integral_sub (hindi s) (hindi t), integral_ite_add_le, integral_ite_add_le]
  have hBb : |∫ y, B y ∂ν| ≤ L * (|s| + |t|) + D := by
    rw [hBval]
    refine (abs_measureReal_Iic_sub_le ν L D hc _ _).trans ?_
    have : |z - s - (z - t)| ≤ |s| + |t| := by
      rw [show z - s - (z - t) = t - s by ring]
      exact (abs_sub _ _).trans (by rw [add_comm])
    linarith [mul_le_mul_of_nonneg_left this hL]
  have hAb : |∫ y, A y ∂ν| ≤ (1 + 627 / 1000) * (|s| + |t|) := by
    have hbd : ∀ y, |A y| ≤ (|y| + 627 / 1000) * (|s| + |t|) := by
      intro y; have := abs_mul_steinSol_sub_mul_steinSol_le z y s t
      simp only [hA]; rwa [add_comm y s, add_comm y t] at this
    have hgi : Integrable (fun y ↦ (|y| + 627 / 1000) * (|s| + |t|)) ν :=
      (hy.add (integrable_const _)).mul_const _
    calc |∫ y, A y ∂ν| ≤ ∫ y, |A y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ y, (|y| + 627 / 1000) * (|s| + |t|) ∂ν := integral_mono hAint.abs hgi hbd
      _ = (∫ y, |y| ∂ν + 627 / 1000) * (|s| + |t|) := by
          rw [integral_mul_const, integral_add hy (integrable_const _)]
          simp
      _ ≤ (1 + 627 / 1000) * (|s| + |t|) := by
          have : 0 ≤ |s| + |t| := by positivity
          nlinarith
  rw [hsplit]
  calc |∫ y, A y ∂ν + ∫ y, B y ∂ν| ≤ |∫ y, A y ∂ν| + |∫ y, B y ∂ν| := abs_add_le _ _
    _ ≤ (1 + 627 / 1000) * (|s| + |t|) + (L * (|s| + |t|) + D) := by linarith
    _ = (1 + 627 / 1000 + L) * (|s| + |t|) + D := by ring

theorem integral_mul_steinSol_sub (x : ℝ) :
    ∫ y, x * (steinSol z (x + y) - steinSol z y) ∂ν = x * ∫ t in (0 : ℝ)..x, steinConv z ν t := by
  have h1 : ∀ y, steinSol z (x + y) - steinSol z y =
      ∫ t in (0 : ℝ)..x, steinSolDeriv z (t + y) := by
    intro y
    rw [steinSol_sub z y (x + y),
      intervalIntegral.integral_comp_add_right (f := steinSolDeriv z) y, zero_add]
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  have : IsFiniteMeasure (volume.restrict (Ι (0 : ℝ) x)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hint : Integrable (uncurry fun t y ↦ steinSolDeriv z (t + y))
      ((volume.restrict (Ι (0 : ℝ) x)).prod ν) :=
    Integrable.of_bound (measurable_steinSolDeriv_add z).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact abs_steinSolDeriv_le z (p.1 + p.2))
  rw [← intervalIntegral_integral_swap hint]
  rfl

/-- The per-summand Stein error, in terms of the law `α` of one summand and the law `ν` of the
leave-one-out sum. -/
theorem stein_term (α : Measure ℝ) [IsProbabilityMeasure α] (L D : ℝ) (hL : 0 ≤ L)
    (hy : Integrable (fun y ↦ |y|) ν) (hm : ∫ y, |y| ∂ν ≤ 1)
    (hc : ∀ a b, a ≤ b → ν.real (Ioc a b) ≤ L * (b - a) + D)
    (hα1 : Integrable (fun x ↦ |x|) α) (hα2 : Integrable (fun x ↦ x ^ 2) α)
    (hα3 : Integrable (fun x ↦ |x| ^ 3) α) :
    |(∫ x, x ^ 2 ∂α) * (∫ x, steinConv z ν x ∂α) -
        ∫ x, x * (∫ t in (0 : ℝ)..x, steinConv z ν t) ∂α| ≤
      (1 + 627 / 1000 + L) * ((∫ x, |x| ∂α) * (∫ x, x ^ 2 ∂α) + (∫ x, |x| ^ 3 ∂α) / 2) +
        D * ∫ x, x ^ 2 ∂α := by
  set K : ℝ := 1 + 627 / 1000 + L with hK
  set c := ∫ x, steinConv z ν x ∂α with hcdef
  set m1 := ∫ x, |x| ∂α with hm1
  have hSi : Integrable (steinConv z ν) α :=
    Integrable.of_bound (measurable_steinConv z ν).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_steinConv_le z ν x)
  have hcb : ∀ t, |c - steinConv z ν t| ≤ K * (m1 + |t|) + D := by
    intro t
    have e : c - steinConv z ν t = ∫ s, (steinConv z ν s - steinConv z ν t) ∂α := by
      rw [integral_sub hSi (integrable_const _)]; simp [hcdef]
    rw [e]
    have hgi : Integrable (fun s ↦ K * (|s| + |t|) + D) α :=
      ((hα1.add (integrable_const _)).const_mul K).add (integrable_const _)
    calc |∫ s, (steinConv z ν s - steinConv z ν t) ∂α|
        ≤ ∫ s, |steinConv z ν s - steinConv z ν t| ∂α := abs_integral_le_integral_abs
      _ ≤ ∫ s, (K * (|s| + |t|) + D) ∂α :=
          integral_mono (hSi.sub (integrable_const _)).abs hgi
            (fun s ↦ abs_steinConv_sub_le z ν L D hL hy hm hc s t)
      _ = K * (m1 + |t|) + D := by
          have i0 : Integrable (fun s : ℝ ↦ |s| + |t|) α := hα1.add (integrable_const _)
          have i1 : Integrable (fun s : ℝ ↦ K * (|s| + |t|)) α := i0.const_mul K
          rw [integral_add i1 (integrable_const _), integral_const_mul,
            integral_add hα1 (integrable_const _)]
          simp [hm1]
  have hprim : ∀ x : ℝ, x * ∫ t in (0 : ℝ)..x, (c - steinConv z ν t) =
      x ^ 2 * c - x * ∫ t in (0 : ℝ)..x, steinConv z ν t := by
    intro x
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_steinConv z ν 0 x), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]; ring
  have hpt : ∀ x : ℝ, |x ^ 2 * c - x * ∫ t in (0 : ℝ)..x, steinConv z ν t| ≤
      K * m1 * x ^ 2 + K / 2 * |x| ^ 3 + D * x ^ 2 := by
    intro x
    rw [← hprim, abs_mul]
    -- integrate the bound `K * (m1 + |t|) + D` over the interval between `0` and `x`
    have hn : |∫ t in (0 : ℝ)..x, (c - steinConv z ν t)| ≤ (K * m1 + D) * |x| + K / 2 * x ^ 2 := by
      rcases le_total 0 x with hx | hx
      · have h := intervalIntegral.norm_integral_le_of_norm_le hx
          (f := fun t ↦ c - steinConv z ν t) (g := fun t ↦ K * m1 + D + K * t)
          (ae_of_all _ fun t ht ↦ by
            change |c - steinConv z ν t| ≤ K * m1 + D + K * t
            have := hcb t
            rw [abs_of_pos ht.1] at this
            linarith)
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)
        have hI : ∫ t in (0 : ℝ)..x, (K * m1 + D + K * t) = (K * m1 + D) * x + K / 2 * x ^ 2 := by
          rw [intervalIntegral.integral_add (f := fun _ ↦ K * m1 + D) (g := fun t ↦ K * t)
              intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
          simp only [sub_zero, smul_eq_mul]
          ring
        rw [Real.norm_eq_abs, hI] at h
        rw [abs_of_nonneg hx]
        exact h
      · rw [intervalIntegral.integral_symm, abs_neg]
        have h := intervalIntegral.norm_integral_le_of_norm_le hx
          (f := fun t ↦ c - steinConv z ν t) (g := fun t ↦ K * m1 + D - K * t)
          (ae_of_all _ fun t ht ↦ by
            change |c - steinConv z ν t| ≤ K * m1 + D - K * t
            have := hcb t
            rw [abs_of_nonpos ht.2] at this
            linarith)
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) x 0)
        have hI : ∫ t in x..0, (K * m1 + D - K * t) = (K * m1 + D) * (-x) + K / 2 * x ^ 2 := by
          rw [intervalIntegral.integral_sub (f := fun _ ↦ K * m1 + D) (g := fun t ↦ K * t)
              intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
          simp only [zero_sub, smul_eq_mul]
          ring
        rw [Real.norm_eq_abs, hI] at h
        rw [abs_of_nonpos hx]
        exact h
    have e1 : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
    have hx3 : |x| ^ 3 = |x| * x ^ 2 := by rw [← e1]; ring
    calc |x| * |∫ t in (0 : ℝ)..x, (c - steinConv z ν t)|
        ≤ |x| * ((K * m1 + D) * |x| + K / 2 * x ^ 2) :=
          mul_le_mul_of_nonneg_left hn (abs_nonneg x)
      _ = K * m1 * x ^ 2 + K / 2 * |x| ^ 3 + D * x ^ 2 := by rw [hx3, ← e1]; ring
  have hcont : Continuous fun x ↦ ∫ t in (0 : ℝ)..x, steinConv z ν t :=
    intervalIntegral.continuous_primitive (intervalIntegrable_steinConv z ν) 0
  have h2i : Integrable (fun x ↦ x * ∫ t in (0 : ℝ)..x, steinConv z ν t) α := by
    refine hα2.mono' (continuous_id.mul hcont).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 1)
      (f := steinConv z ν) (fun t _ ↦ by rw [Real.norm_eq_abs]; exact abs_steinConv_le z ν t)
    rw [Real.norm_eq_abs, sub_zero, one_mul] at hn
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg x)
  have hbi : Integrable (fun x ↦ K * m1 * x ^ 2 + K / 2 * |x| ^ 3 + D * x ^ 2) α :=
    ((hα2.const_mul _).add (hα3.const_mul _)).add (hα2.const_mul _)
  have e : (∫ x, x ^ 2 ∂α) * c - ∫ x, x * (∫ t in (0 : ℝ)..x, steinConv z ν t) ∂α =
      ∫ x, (x ^ 2 * c - x * (∫ t in (0 : ℝ)..x, steinConv z ν t)) ∂α := by
    rw [← integral_mul_const]
    convert (integral_sub (hα2.mul_const c) h2i).symm using 1
  rw [e]
  calc |∫ x, (x ^ 2 * c - x * (∫ t in (0 : ℝ)..x, steinConv z ν t)) ∂α|
      ≤ ∫ x, |x ^ 2 * c - x * ∫ t in (0 : ℝ)..x, steinConv z ν t| ∂α := abs_integral_le_integral_abs
    _ ≤ ∫ x, (K * m1 * x ^ 2 + K / 2 * |x| ^ 3 + D * x ^ 2) ∂α :=
        integral_mono ((hα2.mul_const c).sub h2i).abs hbi hpt
    _ = K * (m1 * ∫ x, x ^ 2 ∂α + (∫ x, |x| ^ 3 ∂α) / 2) + D * ∫ x, x ^ 2 ∂α := by
        have j1 : Integrable (fun x : ℝ ↦ K * m1 * x ^ 2) α := hα2.const_mul _
        have j2 : Integrable (fun x : ℝ ↦ K / 2 * |x| ^ 3) α := hα3.const_mul _
        have j3 : Integrable (fun x : ℝ ↦ D * x ^ 2) α := hα2.const_mul _
        have j12 : Integrable (fun x : ℝ ↦ K * m1 * x ^ 2 + K / 2 * |x| ^ 3) α := j1.add j2
        rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul,
          integral_const_mul, integral_const_mul]
        ring

end ProbabilityTheory.BerryEsseen
