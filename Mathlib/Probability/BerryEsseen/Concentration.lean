/-
Copyright (c) 2026 Jonathan Thomas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Thomas
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Order.Group.Lattice

set_option doc.verso true
set_option doc.verso.module false
set_option doc.verso.suggestions false

/-!
# A concentration inequality for sums of independent random variables

This file contains a concentration inequality in the style of Chen and Shao, used in the proof of
the Berry–Esseen theorem: if `ξ i` are independent, centred, with finite third absolute moments,
`∑ i, E (ξ i)² = 1` and `∑ i, E |ξ i|³ ≤ γ` with `0 < γ ≤ (58 / 125)³`, then for every index `i`,
`P (a ≤ ∑ j ≠ i, ξ j ≤ b) ≤ 941 / 1000 * (b - a) + 397 / 250 * γ`.

## Main definitions

* `ProbabilityTheory.BerryEsseen.Hyp`: the standing hypotheses (measurable, independent,
  centred, finite third absolute moments).

## Main statements

* `ProbabilityTheory.BerryEsseen.concentration_erase`: the concentration inequality.

## References

* [L. H. Y. Chen, Q.-M. Shao, *A non-uniform Berry–Esseen bound via Stein's method*][chenshao2001]
* [L. H. Y. Chen, L. Goldstein, Q.-M. Shao, *Normal Approximation by Stein's Method*][chen2011],
  Chapter 3.
-/

@[expose] public section

namespace ProbabilityTheory.BerryEsseen

open MeasureTheory ProbabilityTheory Set Real Filter Topology Function

/-- Standing hypotheses: independent, measurable, centred, finite third absolute moments. -/
structure Hyp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type*}
    (ξ : ι → Ω → ℝ) : Prop where
  /-- Each summand is measurable. -/
  measurable : ∀ i, Measurable (ξ i)
  /-- The summands are mutually independent. -/
  indep : iIndepFun ξ P
  /-- Each summand has a finite third absolute moment. -/
  integrable_abs_pow_three : ∀ i, Integrable (fun ω ↦ |ξ i ω| ^ 3) P
  /-- Each summand is centred. -/
  integral_eq_zero : ∀ i, ∫ ω, ξ i ω ∂P = 0

theorem abs_le_one_add_abs_pow_three (x : ℝ) : |x| ≤ 1 + |x| ^ 3 := by
  have h := abs_nonneg x
  nlinarith [mul_nonneg h (sq_nonneg (|x| - 1)), sq_nonneg (|x| - 1 / 2)]

theorem sq_le_one_add_abs_pow_three (x : ℝ) : x ^ 2 ≤ 1 + |x| ^ 3 := by
  have h := abs_nonneg x
  rw [← sq_abs]
  nlinarith [mul_nonneg h (sq_nonneg (|x| - 1)), sq_nonneg (|x| - 1 / 2)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} {ξ : ι → Ω → ℝ}

namespace Hyp

theorem integrable_one_add_abs_pow_three (H : Hyp P ξ) (i : ι) :
    Integrable (fun ω ↦ 1 + |ξ i ω| ^ 3) P :=
  (integrable_const 1).add (H.integrable_abs_pow_three i)

theorem integrable_abs (H : Hyp P ξ) (i : ι) : Integrable (fun ω ↦ |ξ i ω|) P :=
  (H.integrable_one_add_abs_pow_three i).mono' (H.measurable i).abs.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact abs_le_one_add_abs_pow_three _)

theorem integrable (H : Hyp P ξ) (i : ι) : Integrable (ξ i) P :=
  (H.integrable_abs i).mono' (H.measurable i).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs])

theorem integrable_sq (H : Hyp P ξ) (i : ι) : Integrable (fun ω ↦ ξ i ω ^ 2) P :=
  (H.integrable_one_add_abs_pow_three i).mono' ((H.measurable i).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_le_one_add_abs_pow_three _)

theorem memLp_two (H : Hyp P ξ) (i : ι) : MemLp (ξ i) 2 P :=
  (memLp_two_iff_integrable_sq (H.measurable i).aestronglyMeasurable).2 (H.integrable_sq i)

end Hyp

omit [IsProbabilityMeasure P] in
/-- Variance additivity for a measurable independent family (pointwise sums). -/
theorem variance_fun_finsetSum (S : Finset ι) (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (h2 : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) P) :
    variance (fun ω ↦ ∑ k ∈ S, X k ω) P = ∑ k ∈ S, variance (X k) P := by
  have := IndepFun.variance_sum (μ := P) (X := X) (s := S)
    (fun i _ ↦ (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).2 (h2 i))
    (fun i _ j _ hij ↦ hind.indepFun hij)
  rwa [Finset.sum_fn] at this

theorem integral_finsetSum_sq (H : Hyp P ξ) (S : Finset ι) :
    ∫ ω, (∑ k ∈ S, ξ k ω) ^ 2 ∂P = ∑ k ∈ S, ∫ ω, ξ k ω ^ 2 ∂P := by
  have hv := variance_fun_finsetSum S ξ H.measurable H.indep H.integrable_sq
  have hmean : ∫ ω, (∑ k ∈ S, ξ k ω) ∂P = 0 := by
    rw [integral_finsetSum S (fun k _ ↦ H.integrable k)]; simp [H.integral_eq_zero]
  rw [variance_eq_integral (Finset.measurable_sum S (fun k _ ↦ H.measurable k)).aemeasurable,
    hmean] at hv
  simp only [sub_zero] at hv
  rw [hv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [variance_eq_integral (H.measurable k).aemeasurable, H.integral_eq_zero k]; simp

omit [IsProbabilityMeasure P] in
/-- Leave-one-out independence: `ξ j` is independent of `∑ k ∈ S.erase j, ξ k`. -/
theorem indepFun_finsetSum_erase [DecidableEq ι] (H : Hyp P ξ) (S : Finset ι) (j : ι) :
    IndepFun (fun ω ↦ ∑ k ∈ S.erase j, ξ k ω) (ξ j) P := by
  have := H.indep.indepFun_finsetSum_of_notMem H.measurable (Finset.notMem_erase j S)
  rwa [Finset.sum_fn] at this

omit [IsProbabilityMeasure P] in
theorem integral_mul_comp_finsetSum_erase [DecidableEq ι] (H : Hyp P ξ) (S : Finset ι) (j : ι)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, ξ j ω * g (∑ k ∈ S.erase j, ξ k ω) ∂P = 0 := by
  have hI := ((indepFun_finsetSum_erase H S j).comp hg measurable_id).symm
  have := hI.integral_mul_eq_mul_integral (H.measurable j).aestronglyMeasurable
    (hg.comp (Finset.measurable_sum _ (fun k _ ↦ H.measurable k))).aestronglyMeasurable
  simp only [Pi.mul_apply, comp_apply, id] at this
  rw [this, H.integral_eq_zero j, zero_mul]

/-! ### The clamp test function -/

/-- `clampAround r c w` is `w - c` clamped to the interval `[-r, r]`. -/
noncomputable def clampAround (r c w : ℝ) : ℝ := max (-r) (min r (w - c))

theorem monotone_clampAround (r c : ℝ) : Monotone (clampAround r c) := fun x y h ↦
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

theorem abs_clampAround_le {r : ℝ} (hr : 0 ≤ r) (c w : ℝ) : |clampAround r c w| ≤ r :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem continuous_clampAround (r c : ℝ) : Continuous (clampAround r c) := by
  unfold clampAround; fun_prop

/-- The pointwise inequality behind the concentration inequality: with `r = (b - a) / 2 + δ`,
`c = (a + b) / 2` and `g = clampAround r c`,
`1{w ∈ [a, b]} * |x| * min |x| δ ≤ x * (g w - g (w - x))`. -/
theorem indicator_mul_le_mul_clampAround_sub {a b δ : ℝ} (hδ : 0 < δ) (w x : ℝ) :
    (Icc a b).indicator 1 w * (|x| * min |x| δ) ≤
      x * (clampAround ((b - a) / 2 + δ) ((a + b) / 2) w -
        clampAround ((b - a) / 2 + δ) ((a + b) / 2) (w - x)) := by
  set r := (b - a) / 2 + δ
  set c := (a + b) / 2
  by_cases hw : w ∈ Icc a b
  · rw [indicator_of_mem hw, Pi.one_apply, one_mul]
    obtain ⟨h1, h2⟩ := hw
    have hgw : clampAround r c w = w - c := by
      unfold clampAround
      rw [min_eq_right (by simp only [r, c]; linarith),
        max_eq_right (by simp only [r, c]; linarith)]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      have : clampAround r c (w - x) ≤ w - c - min x δ := by
        unfold clampAround
        refine max_le ?_ ((min_le_right _ _).trans ?_)
        · have := min_le_right x δ; simp only [r, c]; linarith
        · have := min_le_left x δ; linarith
      rw [hgw]; exact mul_le_mul_of_nonneg_left (by linarith) hx
    · rw [abs_of_nonpos hx]
      have : w - c + min (-x) δ ≤ clampAround r c (w - x) := by
        unfold clampAround
        refine le_trans ?_ (le_max_right _ _)
        refine le_min ?_ ?_
        · have := min_le_right (-x) δ; simp only [r, c]; linarith
        · have := min_le_left (-x) δ; linarith
      rw [hgw]
      nlinarith
  · rw [indicator_of_notMem hw, zero_mul]
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (by linarith [monotone_clampAround r c (by linarith : w - x ≤ w)])
    · exact mul_nonneg_of_nonpos_of_nonpos hx
        (by linarith [monotone_clampAround r c (by linarith : w ≤ w - x)])

theorem sq_sub_le_abs_mul_min {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    x ^ 2 - |x| ^ 3 / (4 * δ) ≤ |x| * min |x| δ := by
  have ha := abs_nonneg x
  have hx2 : x ^ 2 = |x| * |x| := by rw [← sq, sq_abs]
  rcases le_total |x| δ with h | h
  · rw [min_eq_left h, ← hx2]
    have : 0 ≤ |x| ^ 3 / (4 * δ) := by positivity
    linarith
  · rw [min_eq_right h]
    have key : 4 * δ * (x ^ 2 - |x| * δ) ≤ |x| ^ 3 := by
      rw [hx2]; nlinarith [mul_nonneg ha (sq_nonneg (|x| - 2 * δ))]
    have : x ^ 2 - |x| * δ ≤ |x| ^ 3 / (4 * δ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

theorem abs_mul_min_sq_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : (|x| * min |x| δ) ^ 2 ≤ δ * |x| ^ 3 := by
  have ha := abs_nonneg x
  have h1 := min_le_left |x| δ; have h2 := min_le_right |x| δ
  have h0 : 0 ≤ min |x| δ := le_min ha hδ.le
  have : min |x| δ * min |x| δ ≤ |x| * δ := mul_le_mul h1 h2 h0 ha
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg ha ha)]

theorem abs_mul_min_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ |x| * min |x| δ :=
  mul_nonneg (abs_nonneg x) (le_min (abs_nonneg x) hδ.le)

theorem abs_mul_min_le_sq {δ : ℝ} (x : ℝ) : |x| * min |x| δ ≤ x ^ 2 := by
  rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg x)

theorem abs_le_half_add_sq_div {l : ℝ} (hl : 0 < l) (u : ℝ) : |u| ≤ (l + u ^ 2 / l) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have : l * (2 * |u|) ≤ l * (l + u ^ 2 / l) := by
    rw [mul_add, mul_div_cancel₀ _ hl.ne', ← sq_abs u]
    nlinarith [sq_nonneg (|u| - l)]
  nlinarith [le_of_mul_le_mul_left this hl]

theorem abs_mul_min_sq_le_sq {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (|x| * min |x| δ) ^ 2 ≤ δ ^ 2 * x ^ 2 := by
  have h0 : 0 ≤ min |x| δ := le_min (abs_nonneg x) hδ.le
  have h2 : min |x| δ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ h0 (min_le_right _ _) 2
  rw [mul_pow, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg x)

/-- Moment comparisons: `E |ξ| * E ξ ^ 2 ≤ E |ξ| ^ 3` and `σ * σ ^ 2 ≤ E |ξ| ^ 3` where
`σ = √(E ξ ^ 2)` (a form of Lyapunov's inequality). -/
theorem Hyp.moment_bounds (H : Hyp P ξ) (i : ι) :
    (∫ ω, |ξ i ω| ∂P) * (∫ ω, ξ i ω ^ 2 ∂P) ≤ ∫ ω, |ξ i ω| ^ 3 ∂P ∧
      √(∫ ω, ξ i ω ^ 2 ∂P) * (∫ ω, ξ i ω ^ 2 ∂P) ≤ ∫ ω, |ξ i ω| ^ 3 ∂P := by
  set σ2 := ∫ ω, ξ i ω ^ 2 ∂P
  set β := ∫ ω, |ξ i ω| ^ 3 ∂P
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  set s := √σ2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = σ2 := Real.sq_sqrt hσ0
  have hpt : ∀ x : ℝ, 3 * s * x ^ 2 ≤ 2 * |x| ^ 3 + s ^ 3 := fun x ↦ by
    have ha := abs_nonneg x
    rw [← sq_abs x]
    nlinarith [mul_nonneg (sq_nonneg (|x| - s)) (by positivity : 0 ≤ 2 * |x| + s)]
  have hint : 3 * s * σ2 ≤ 2 * β + s ^ 3 := by
    have i1 : Integrable (fun ω ↦ 3 * s * ξ i ω ^ 2) P := (H.integrable_sq i).const_mul _
    have i2 : Integrable (fun ω ↦ 2 * |ξ i ω| ^ 3 + s ^ 3) P :=
      ((H.integrable_abs_pow_three i).const_mul 2).add (integrable_const _)
    have := integral_mono i1 i2 (fun ω ↦ hpt (ξ i ω))
    rw [integral_const_mul, integral_add ((H.integrable_abs_pow_three i).const_mul 2)
      (integrable_const _), integral_const_mul] at this
    simpa using this
  have hsec : s * σ2 ≤ β := by
    have : s ^ 3 = s * σ2 := by rw [← hs2]; ring
    linarith
  refine ⟨?_, hsec⟩
  have hβ0 : 0 ≤ β := integral_nonneg fun _ ↦ by positivity
  rcases hs0.eq_or_lt with h | h
  · have : σ2 = 0 := by rw [← hs2, ← h]; ring
    rw [this, mul_zero]; exact hβ0
  · have hm1 : ∫ ω, |ξ i ω| ∂P ≤ s := by
      have hb : Integrable (fun ω ↦ (s + ξ i ω ^ 2 / s) / 2) P :=
        ((integrable_const s).add ((H.integrable_sq i).div_const s)).div_const 2
      calc ∫ ω, |ξ i ω| ∂P ≤ ∫ ω, (s + ξ i ω ^ 2 / s) / 2 ∂P :=
            integral_mono (H.integrable_abs i) hb (fun ω ↦ abs_le_half_add_sq_div h _)
        _ = (s + σ2 / s) / 2 := by
            rw [integral_div, integral_add (integrable_const s) ((H.integrable_sq i).div_const s),
              integral_div]
            simp [σ2]
        _ = s := by rw [← hs2]; field_simp; ring
    calc (∫ ω, |ξ i ω| ∂P) * σ2 ≤ s * σ2 := mul_le_mul_of_nonneg_right hm1 hσ0
      _ ≤ β := hsec

/-- `E |ξ i| ≤ r` as soon as `E |ξ i| ^ 3 ≤ r ^ 3` (Lyapunov). -/
theorem Hyp.integral_abs_le_of_le_pow_three (H : Hyp P ξ) (i : ι) {r : ℝ} (hr : 0 < r)
    (h : ∫ ω, |ξ i ω| ^ 3 ∂P ≤ r ^ 3) : ∫ ω, |ξ i ω| ∂P ≤ r := by
  have hmb := (H.moment_bounds i).2
  set σ2 := ∫ ω, ξ i ω ^ 2 ∂P
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  set s := √σ2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = σ2 := Real.sq_sqrt hσ0
  have hs3 : s ^ 3 ≤ r ^ 3 := by
    have : s ^ 3 = s * σ2 := by rw [← hs2]; ring
    linarith
  have hs : s ≤ r := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) (by positivity : (0 : ℝ) < s ^ 2 + s * r + r ^ 2)]
  have hσle : σ2 ≤ r ^ 2 := by rw [← hs2]; nlinarith
  have hb : Integrable (fun ω ↦ (r + ξ i ω ^ 2 / r) / 2) P :=
    ((integrable_const _).add ((H.integrable_sq i).div_const _)).div_const 2
  calc ∫ ω, |ξ i ω| ∂P ≤ ∫ ω, (r + ξ i ω ^ 2 / r) / 2 ∂P :=
        integral_mono (H.integrable_abs i) hb (fun ω ↦ abs_le_half_add_sq_div hr _)
    _ = (r + σ2 / r) / 2 := by
        rw [integral_div, integral_add (integrable_const _) ((H.integrable_sq i).div_const _),
          integral_div]
        simp [σ2]
    _ ≤ r := by
        have : σ2 / r ≤ r := by rw [div_le_iff₀ hr]; nlinarith
        linarith

/-- The pointwise inequality `c t - (y - m) ^ 2 / (4 (m - c)) ≤ t y` for `t ∈ [0, 1]`, `c < m`. -/
theorem mul_sub_sq_div_le {t y m c : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hd : c < m) :
    c * t - (y - m) ^ 2 / (4 * (m - c)) ≤ t * y := by
  set q := (y - m) ^ 2 / (4 * (m - c))
  have hq0 : 0 ≤ q := div_nonneg (sq_nonneg _) (by linarith)
  have hk : c - y ≤ q := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (y - m + 2 * (m - c))]
  have := mul_le_mul_of_nonneg_left hk h0
  nlinarith [mul_nonneg (sub_nonneg.2 h1) hq0]

/-- **Cantelli's inequality** (one-sided Chebyshev): if `E Y = 0` and `E Y ^ 2 ≤ 1`, then
`P (x ≤ Y) ≤ 1 / (1 + x ^ 2)` for `0 ≤ x`. -/
theorem measureReal_le_le_one_div_one_add_sq {Y : Ω → ℝ} (hY : Measurable Y)
    (hYi : Integrable Y P) (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P) (h0 : ∫ ω, Y ω ∂P = 0)
    (h1 : ∫ ω, Y ω ^ 2 ∂P ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ Y ω} ≤ 1 / (1 + x ^ 2) := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num
  set t := 1 / x with ht
  have htp : 0 < t := by positivity
  have hxt : 0 < x + t := by linarith
  have hS : MeasurableSet {ω | x ≤ Y ω} := measurableSet_le measurable_const hY
  have hq : Integrable (fun ω ↦ (Y ω ^ 2 + (2 * t * Y ω + t ^ 2)) / (x + t) ^ 2) P :=
    (hY2.add ((hYi.const_mul (2 * t)).add (integrable_const (t ^ 2)))).div_const _
  have hind : Integrable ({ω | x ≤ Y ω}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_indicator_one hS]
  calc ∫ ω, {ω | x ≤ Y ω}.indicator 1 ω ∂P
      ≤ ∫ ω, (Y ω ^ 2 + (2 * t * Y ω + t ^ 2)) / (x + t) ^ 2 ∂P := by
        refine integral_mono hind hq fun ω ↦ ?_
        have e : Y ω ^ 2 + (2 * t * Y ω + t ^ 2) = (Y ω + t) ^ 2 := by ring
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        rw [e]
        split_ifs with h
        · rw [le_div_iff₀ (by positivity)]; nlinarith
        · positivity
    _ = (∫ ω, Y ω ^ 2 ∂P + t ^ 2) / (x + t) ^ 2 := by
        rw [integral_div, integral_add (f := fun ω ↦ Y ω ^ 2) (g := fun ω ↦ 2 * t * Y ω + t ^ 2)
          hY2 ((hYi.const_mul _).add (integrable_const _)),
          integral_add (f := fun ω ↦ 2 * t * Y ω) (g := fun _ ↦ t ^ 2) (hYi.const_mul _)
            (integrable_const _), integral_const_mul, h0]
        simp
    _ ≤ (1 + t ^ 2) / (x + t) ^ 2 := by gcongr
    _ = 1 / (1 + x ^ 2) := by rw [ht]; field_simp; ring

/-! ### The concentration inequality -/

/-- **Concentration inequality** for the leave-one-out sums (after Chen–Shao). If
`∑ j, E (ξ j) ^ 2 = 1` and `∑ j, E |ξ j| ^ 3 ≤ γ` with `0 < γ ≤ (58 / 125) ^ 3`, then
`P (a ≤ ∑ j ≠ i, ξ j ≤ b) ≤ 941 / 1000 * (b - a) + 397 / 250 * γ`. -/
theorem concentration_erase [Fintype ι] [DecidableEq ι] (H : Hyp P ξ)
    (hvar : ∑ j, ∫ ω, ξ j ω ^ 2 ∂P = 1) (i : ι) {γ : ℝ} (hγ : 0 < γ)
    (hγS : ∑ j, ∫ ω, |ξ j ω| ^ 3 ∂P ≤ γ) (hγ0 : γ ≤ (58 / 125) ^ 3) {a b : ℝ} (hab : a ≤ b) :
    P.real {ω | a ≤ ∑ j ∈ Finset.univ.erase i, ξ j ω ∧ ∑ j ∈ Finset.univ.erase i, ξ j ω ≤ b} ≤
      941 / 1000 * (b - a) + 397 / 250 * γ := by
  set S := Finset.univ.erase i with hSdef
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = 33 / 50 * γ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hs2 : ∑ j ∈ S, ∫ ω, ξ j ω ^ 2 ∂P ≤ 1 := by
    rw [← hvar]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun j _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  set r := (b - a) / 2 + δ with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  set c := (a + b) / 2
  set g := clampAround r c with hgdef
  have hgm : Measurable g := (continuous_clampAround r c).measurable
  set W : Ω → ℝ := fun ω ↦ ∑ j ∈ S, ξ j ω with hW
  have hWm : Measurable W := Finset.measurable_sum S (fun j _ ↦ H.measurable j)
  set e : ℝ → ℝ := fun x ↦ |x| * min |x| δ with he
  have hem : Measurable e := by rw [he]; fun_prop
  set ind : Ω → ℝ := fun ω ↦ (Icc a b).indicator 1 (W ω) with hind
  have hindm : Measurable ind :=
    (measurable_one.indicator measurableSet_Icc).comp hWm
  have hind01 : ∀ ω, 0 ≤ ind ω ∧ ind ω ≤ 1 := fun ω ↦ by
    simp only [hind, Set.indicator_apply]; split_ifs <;> simp
  -- integrability facts
  have hie : ∀ j, Integrable (fun ω ↦ e (ξ j ω)) P := fun j ↦
    (H.integrable_sq j).mono' (hem.comp (H.measurable j)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp only [he, Real.norm_eq_abs]
        rw [abs_of_nonneg (abs_mul_min_nonneg hδ _)]; exact abs_mul_min_le_sq _)
  have hiie : ∀ j, Integrable (fun ω ↦ ind ω * e (ξ j ω)) P := fun j ↦
    (hie j).mono' (hindm.mul (hem.comp (H.measurable j))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hind01 ω).1,
          abs_of_nonneg (abs_mul_min_nonneg hδ _)]
        exact mul_le_of_le_one_left (abs_mul_min_nonneg hδ _) (hind01 ω).2)
  have hixg : ∀ j (F : Ω → ℝ), Measurable F →
      Integrable (fun ω ↦ ξ j ω * g (F ω)) P := fun j F hF ↦
    ((H.integrable_abs j).mul_const r).mono'
      ((H.measurable j).mul (hgm.comp hF)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_clampAround_le hr0 c _) (abs_nonneg _))
  -- (U) upper bound
  have hU : ∫ ω, W ω * g (W ω) ∂P ≤ r := by
    have hW2 : ∫ ω, W ω ^ 2 ∂P ≤ 1 := by rw [hW, integral_finsetSum_sq H S]; exact hs2
    have hW2i : Integrable (fun ω ↦ W ω ^ 2) P := by
      have := (memLp_finsetSum' S (fun j _ ↦ H.memLp_two j))
      rw [Finset.sum_fn] at this
      exact (memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).1 this
    have hW2i' : Integrable (fun ω ↦ 1 + W ω ^ 2) P := (integrable_const 1).add hW2i
    have hb : Integrable (fun ω ↦ r * ((1 + W ω ^ 2) / 2)) P :=
      (hW2i'.div_const 2).const_mul r
    have hpt : ∀ ω, |W ω * g (W ω)| ≤ r * ((1 + W ω ^ 2) / 2) := fun ω ↦ by
      have h1 := abs_clampAround_le hr0 c (W ω)
      have h2 := abs_le_half_add_sq_div one_pos (W ω)
      simp only [div_one] at h2
      rw [abs_mul]
      calc |W ω| * |g (W ω)| ≤ ((1 + W ω ^ 2) / 2) * r :=
            mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        _ = r * ((1 + W ω ^ 2) / 2) := by ring
    have hWg : Integrable (fun ω ↦ W ω * g (W ω)) P :=
      hb.mono' (hWm.mul (hgm.comp hWm)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hpt ω)
    calc ∫ ω, W ω * g (W ω) ∂P ≤ ∫ ω, r * ((1 + W ω ^ 2) / 2) ∂P :=
          integral_mono hWg hb (fun ω ↦ (le_abs_self _).trans (hpt ω))
      _ = r * ((1 + ∫ ω, W ω ^ 2 ∂P) / 2) := by
          rw [integral_const_mul, integral_div, integral_add (integrable_const _) hW2i]; simp
      _ ≤ r := by nlinarith
  -- (L) lower bound via the leave-one-out decomposition
  have hL : ∑ j ∈ S, ∫ ω, ind ω * e (ξ j ω) ∂P ≤ ∫ ω, W ω * g (W ω) ∂P := by
    have hsplit : ∫ ω, W ω * g (W ω) ∂P = ∑ j ∈ S, ∫ ω, ξ j ω * g (W ω) ∂P := by
      rw [← integral_finsetSum S (fun j _ ↦ hixg j W hWm)]
      congr 1; ext ω; rw [hW, Finset.sum_mul]
    rw [hsplit]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    set Wj : Ω → ℝ := fun ω ↦ ∑ k ∈ S.erase j, ξ k ω
    have hWjm : Measurable Wj := Finset.measurable_sum _ (fun k _ ↦ H.measurable k)
    have hWsplit : ∀ ω, W ω = ξ j ω + Wj ω := fun ω ↦ (Finset.add_sum_erase S _ hj).symm
    have h0 : ∫ ω, ξ j ω * g (Wj ω) ∂P = 0 := integral_mul_comp_finsetSum_erase H S j hgm
    have hdiff : ∫ ω, ξ j ω * g (W ω) ∂P =
        ∫ ω, ξ j ω * (g (W ω) - g (W ω - ξ j ω)) ∂P := by
      have e1 : ∀ ω, W ω - ξ j ω = Wj ω := fun ω ↦ by rw [hWsplit]; ring
      simp_rw [e1, mul_sub]
      rw [integral_sub (hixg j W hWm) (hixg j Wj hWjm), h0, sub_zero]
    rw [hdiff]
    have hi2 : Integrable (fun ω ↦ ξ j ω * (g (W ω) - g (W ω - ξ j ω))) P := by
      have e1 : ∀ ω, W ω - ξ j ω = Wj ω := fun ω ↦ by rw [hWsplit]; ring
      simp_rw [e1, mul_sub]; exact (hixg j W hWm).sub (hixg j Wj hWjm)
    exact integral_mono (hiie j) hi2 (fun ω ↦ indicator_mul_le_mul_clampAround_sub hδ (W ω) (ξ j ω))
  -- the full truncated sum `η = ∑ j, e (ξ j)` (including the `i`-th term)
  set η : Ω → ℝ := fun ω ↦ ∑ j, e (ξ j ω) with hη
  have hηi : Integrable η P := integrable_finsetSum _ (fun j _ ↦ hie j)
  set m := ∫ ω, η ω ∂P with hm
  have hA : ∫ ω, ind ω ∂P = P.real {ω | a ≤ ∑ j ∈ S, ξ j ω ∧ ∑ j ∈ S, ξ j ω ≤ b} := by
    have : ind = (W ⁻¹' Icc a b).indicator 1 := by
      ext ω; rfl
    rw [this, integral_indicator_one (hWm measurableSet_Icc)]; rfl
  set pA := P.real {ω | a ≤ ∑ j ∈ S, ξ j ω ∧ ∑ j ∈ S, ξ j ω ≤ b}
  have hpA0 : 0 ≤ pA := measureReal_nonneg
  have hindi : Integrable ind P :=
    Integrable.of_bound hindm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hind01 ω).1]; exact (hind01 ω).2)
  have hiη : Integrable (fun ω ↦ ind ω * η ω) P := by
    have : (fun ω ↦ ind ω * η ω) = fun ω ↦ ∑ j, ind ω * e (ξ j ω) := by
      ext ω; rw [hη, Finset.mul_sum]
    rw [this]; exact integrable_finsetSum _ (fun j _ ↦ hiie j)
  -- split off the `i`-th term, which factorizes by independence
  have hsplitη : ∑ j ∈ S, ∫ ω, ind ω * e (ξ j ω) ∂P =
      ∫ ω, ind ω * η ω ∂P - ∫ ω, ind ω * e (ξ i ω) ∂P := by
    have h1 : ∫ ω, ind ω * η ω ∂P = ∑ j, ∫ ω, ind ω * e (ξ j ω) ∂P := by
      rw [← integral_finsetSum _ (fun j _ ↦ hiie j)]
      congr 1; ext ω; rw [hη, Finset.mul_sum]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  have hiterm : ∫ ω, ind ω * e (ξ i ω) ∂P = pA * ∫ ω, e (ξ i ω) ∂P := by
    have hφ : Measurable ((Icc a b).indicator (1 : ℝ → ℝ)) :=
      measurable_one.indicator measurableSet_Icc
    have hI := (indepFun_finsetSum_erase H Finset.univ i).comp hφ hem
    have := hI.integral_mul_eq_mul_integral (hφ.comp hWm).aestronglyMeasurable
      (hem.comp (H.measurable i)).aestronglyMeasurable
    rw [← hA]; exact this
  have hEi : ∫ ω, e (ξ i ω) ∂P ≤ δ * (58 / 125) := by
    have hle : ∀ ω, e (ξ i ω) ≤ δ * |ξ i ω| := fun ω ↦ by
      simp only [he]; rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
    have h1 : ∫ ω, e (ξ i ω) ∂P ≤ δ * ∫ ω, |ξ i ω| ∂P := by
      rw [← integral_const_mul]
      exact integral_mono (hie i) ((H.integrable_abs i).const_mul δ) hle
    have h2 : ∫ ω, |ξ i ω| ∂P ≤ 58 / 125 := H.integral_abs_le_of_le_pow_three i (by norm_num)
      ((Finset.single_le_sum (fun j _ ↦ integral_nonneg fun _ ↦ by positivity)
        (Finset.mem_univ i)).trans (hγS.trans hγ0))
    linarith [mul_le_mul_of_nonneg_left h2 hδ.le]
  -- (E) the mean of η
  have hE : 41 / 66 ≤ m := by
    have hE1 : ∀ j, ∫ ω, ξ j ω ^ 2 ∂P - (∫ ω, |ξ j ω| ^ 3 ∂P) / (4 * δ) ≤
        ∫ ω, e (ξ j ω) ∂P := fun j ↦ by
      rw [← integral_div,
        ← integral_sub (H.integrable_sq j) ((H.integrable_abs_pow_three j).div_const _)]
      exact integral_mono
        ((H.integrable_sq j).sub ((H.integrable_abs_pow_three j).div_const _)) (hie j)
        (fun ω ↦ sq_sub_le_abs_mul_min hδ (ξ j ω))
    have hm' : m = ∑ j, ∫ ω, e (ξ j ω) ∂P := by
      rw [hm, hη, integral_finsetSum _ (fun j _ ↦ hie j)]
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hE1 j
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hvar] at h1
    have h2 : (∑ j, ∫ ω, |ξ j ω| ^ 3 ∂P) / (4 * δ) ≤ 25 / 66 := by
      rw [div_le_iff₀ (by positivity)]; rw [hδdef]; linarith
    rw [hm']; linarith
  -- (V) the variance of η
  have hηm : Measurable η := Finset.measurable_sum _ (fun j _ ↦ hem.comp (H.measurable j))
  have hX2 : ∀ j, Integrable (fun ω ↦ (e ∘ ξ j) ω ^ 2) P := fun j ↦
    ((H.integrable_abs_pow_three j).const_mul δ).mono'
      ((hem.comp (H.measurable j)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact abs_mul_min_sq_le hδ _)
  have hηL : MemLp η 2 P := by
    have := memLp_finsetSum' Finset.univ (fun j _ ↦
      (memLp_two_iff_integrable_sq (hem.comp (H.measurable j)).aestronglyMeasurable).2 (hX2 j))
    rw [Finset.sum_fn] at this; exact this
  have hsq : Integrable (fun ω ↦ (η ω - m) ^ 2) P :=
    (memLp_two_iff_integrable_sq (hηm.sub_const m).aestronglyMeasurable).1
      (hηL.sub (memLp_const m))
  have hV : ∫ ω, (η ω - m) ^ 2 ∂P ≤ δ ^ 2 := by
    have hvar' := variance_fun_finsetSum Finset.univ (fun j ↦ e ∘ ξ j)
      (fun j ↦ hem.comp (H.measurable j)) (H.indep.comp (fun _ ↦ e) (fun _ ↦ hem)) hX2
    have hvη : variance η P ≤ δ ^ 2 := by
      have : variance η P = ∑ j, variance (e ∘ ξ j) P := hvar'
      rw [this]
      calc ∑ j, variance (e ∘ ξ j) P ≤ ∑ j, δ ^ 2 * ∫ ω, ξ j ω ^ 2 ∂P := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            refine (variance_le_expectation_sq
              (hem.comp (H.measurable j)).aestronglyMeasurable).trans ?_
            rw [← integral_const_mul]
            exact integral_mono (hX2 j) ((H.integrable_sq j).const_mul _)
              (fun ω ↦ by simpa using abs_mul_min_sq_le_sq hδ (ξ j ω))
        _ = δ ^ 2 := by rw [← Finset.mul_sum, hvar, mul_one]
    rwa [variance_eq_integral hηm.aemeasurable] at hvη
  -- (M) `ind * η ≥ c * ind - (η - m) ^ 2 / (4 * (m - c))` with `c = 281 / 500`
  set d := m - 281 / 500 with hd
  have hd0 : 977 / 16500 ≤ d := by rw [hd]; linarith
  have hdpos : 0 < d := by linarith
  have hM : 281 / 500 * pA - (∫ ω, (η ω - m) ^ 2 ∂P) / (4 * d) ≤ ∫ ω, ind ω * η ω ∂P := by
    have hb : Integrable (fun ω ↦ 281 / 500 * ind ω - (η ω - m) ^ 2 / (4 * d)) P :=
      (hindi.const_mul _).sub (hsq.div_const _)
    have e1 : ∫ ω, (281 / 500 * ind ω - (η ω - m) ^ 2 / (4 * d)) ∂P =
        281 / 500 * pA - (∫ ω, (η ω - m) ^ 2 ∂P) / (4 * d) := by
      rw [integral_sub (hindi.const_mul _) (hsq.div_const _), integral_const_mul, integral_div,
        hA]
    rw [← e1]
    refine integral_mono hb hiη (fun ω ↦ ?_)
    exact mul_sub_sq_div_le (hind01 ω).1 (hind01 ω).2 (by linarith)
  -- combine
  have hVd : (∫ ω, (η ω - m) ^ 2 ∂P) / (4 * d) ≤ δ ^ 2 * (4125 / 977) := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hd0 (sq_nonneg δ)
    nlinarith
  have hδ2 : δ ^ 2 ≤ (33 / 50) ^ 2 * (58 / 125) ^ 3 * γ := by
    have := mul_le_mul_of_nonneg_right hγ0 hγ.le
    rw [hδdef]; nlinarith
  have f1 : pA * ∫ ω, e (ξ i ω) ∂P ≤ pA * (δ * (58 / 125)) := mul_le_mul_of_nonneg_left hEi hpA0
  have f2 : δ * (58 / 125) ≤ 33 / 50 * (58 / 125) ^ 4 := by rw [hδdef]; nlinarith
  have f3 := mul_le_mul_of_nonneg_left f2 hpA0
  have hchain : ∫ ω, ind ω * η ω ∂P - pA * ∫ ω, e (ξ i ω) ∂P ≤ r := by
    rw [← hiterm, ← hsplitη]; exact hL.trans hU
  rw [hr, hδdef] at hchain
  have : 0 ≤ b - a := by linarith
  linarith

end ProbabilityTheory.BerryEsseen
