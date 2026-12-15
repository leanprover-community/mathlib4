/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# A series for the Riemann zeta function on `0 < re s`

We prove that for `0 < re s` and `s ≠ 1`,
$$\zeta(s) = \frac{1}{s-1} + \sum_{m \ge 1} \left(m^{-s} - \int_m^{m+1} u^{-s}\,du\right),$$
where the integral is written in closed form. The series converges absolutely, since the
`m`-th term is `O(|s| m^{-re s - 1})`. This is the first-order Euler–Maclaurin continuation of
the Dirichlet series and is the standard starting point for bounds on `ζ` in the critical strip.

## Main results

* `RiemannZeta.zetaTerm n s`: the term `(n+1)^{-s} - ∫_{n+1}^{n+2} u^{-s} du`.
* `RiemannZeta.norm_zetaTerm_le`: `‖zetaTerm n s‖ ≤ ‖s‖ * (n + 1) ^ (-re s - 1)`.
* `RiemannZeta.riemannZeta_eq_one_div_sub_one_add_tsum`: the formula above, for `0 < re s`.
-/

@[expose] public section

open Complex Filter Topology Set

namespace RiemannZeta

/-- The `n`-th term `m^{-s} - ∫_m^{m+1} u^{-s} du` (with `m = n + 1`), written in closed form. -/
noncomputable def zetaTerm (n : ℕ) (s : ℂ) : ℂ :=
  1 / ((n : ℂ) + 1) ^ s - (((n : ℂ) + 2) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (1 - s)

private lemma norm_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (z : ℂ) : ‖((x : ℂ)) ^ z‖ = x ^ z.re :=
  norm_cpow_eq_rpow_re_of_pos hx z

/-- Mean-value bound for `u ↦ u^{-s}`. -/
private lemma cpow_neg_sub_le {s : ℂ} (hs : 0 < s.re) {x u : ℝ} (hx : 0 < x) (hxu : x ≤ u) :
    ‖((u : ℂ)) ^ (-s) - ((x : ℂ)) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) * (u - x) := by
  have hs0 : -s ≠ 0 := by
    intro h; have : s = 0 := by simpa using h
    rw [this] at hs; simp at hs
  have hd : ∀ v ∈ Icc x u, HasDerivWithinAt (fun y : ℝ ↦ ((y : ℂ)) ^ (-s))
      ((-s) * ((v : ℂ)) ^ (-s - 1)) (Icc x u) v := by
    intro v hv
    have hv0 : (v : ℝ) ≠ 0 := by linarith [hv.1]
    exact (hasDerivAt_ofReal_cpow_const hv0 hs0).hasDerivWithinAt
  have hb : ∀ v ∈ Ico x u, ‖(-s) * ((v : ℂ)) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    rw [norm_mul, norm_neg, norm_ofReal_cpow_of_pos hv0]
    have : (-s - 1).re = -s.re - 1 := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hv.1 (by linarith))
        (norm_nonneg _)
  exact norm_image_sub_le_of_norm_deriv_le_segment' hd hb u ⟨hxu, le_rfl⟩

lemma norm_zetaTerm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖zetaTerm n s‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  set x : ℝ := (n : ℝ) + 1 with hxdef
  have hx : 0 < x := by positivity
  have hr : -s ≠ -1 := by intro h; apply hs1; simpa using h
  have hden : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  set h : ℝ → ℂ := fun y ↦ ((y : ℂ)) ^ (-s + 1) / (-s + 1) - ((x : ℂ)) ^ (-s) * (y : ℂ) with hh
  have hd : ∀ v ∈ Icc x (x + 1), HasDerivWithinAt h
      (((v : ℂ)) ^ (-s) - ((x : ℂ)) ^ (-s)) (Icc x (x + 1)) v := by
    intro v hv
    have hv0 : (v : ℝ) ≠ 0 := by linarith [hv.1]
    have h1 := hasDerivAt_ofReal_cpow_const' hv0 hr
    have h2 : HasDerivAt (fun y : ℝ ↦ ((x : ℂ)) ^ (-s) * (y : ℂ)) (((x : ℂ)) ^ (-s) * 1) v :=
      (hasDerivAt_id v).ofReal_comp.const_mul _
    have h3 := h1.fun_sub h2
    rw [mul_one] at h3
    exact h3.hasDerivWithinAt
  have hb : ∀ v ∈ Ico x (x + 1), ‖((v : ℂ)) ^ (-s) - ((x : ℂ)) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro v hv
    have := cpow_neg_sub_le hs hx hv.1
    have hpos : 0 ≤ ‖s‖ * x ^ (-s.re - 1) := by positivity
    calc _ ≤ ‖s‖ * x ^ (-s.re - 1) * (v - x) := this
      _ ≤ ‖s‖ * x ^ (-s.re - 1) * 1 := by gcongr; linarith [hv.2]
      _ = _ := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (x + 1) ⟨by linarith, le_rfl⟩
  have e : h (x + 1) - h x = -zetaTerm n s := by
    simp only [hh, zetaTerm, hxdef]
    have e1 : (((n : ℝ) + 1 + 1 : ℝ) : ℂ) = (n : ℂ) + 2 := by push_cast; ring
    have e2 : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
    rw [e1, e2, cpow_neg, show (-s + 1) = 1 - s by ring]
    field_simp
    ring
  rw [e, norm_neg] at key
  simpa using key


private lemma summable_rpow_shift {p : ℝ} (hp : p < -1)
    : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p) := by
  have h := (Real.summable_nat_rpow.mpr hp)
  have := (summable_nat_add_iff 1).mpr h
  simpa using this

lemma summable_zetaTerm {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    : Summable (fun n ↦ zetaTerm n s) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1)) ?_ ?_
  · exact (summable_rpow_shift (by linarith)).mul_left _
  · intro n; exact norm_zetaTerm_le n hs hs1

private lemma tendsto_natCast_add_one_cpow {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun K : ℕ ↦ (((K : ℂ) + 1)) ^ z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have e : ∀ K : ℕ, ‖(((K : ℂ) + 1)) ^ z‖ = ((K : ℝ) + 1) ^ (-(-z.re)) := by
    intro K
    have : ((K : ℂ) + 1) = (((K : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_ofReal_cpow_of_pos (by positivity), neg_neg]
  simp_rw [e]
  have h1 : Tendsto (fun K : ℕ ↦ (K : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop (by linarith)).comp h1

private lemma sum_range_tele (s : ℂ) (K : ℕ) :
    ∑ n ∈ Finset.range K, (((n : ℂ) + 2) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) =
      ((K : ℂ) + 1) ^ (1 - s) - 1 := by
  have := Finset.sum_range_sub (fun n : ℕ ↦ ((n : ℂ) + 1) ^ (1 - s)) K
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_cpow] at this
  rw [← this]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring_nf

lemma riemannZeta_eq_one_div_sub_one_add_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + ∑' n, zetaTerm n s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  set A : ℕ → ℂ := fun n ↦ 1 / ((n : ℂ) + 1) ^ s with hA
  set B : ℕ → ℂ := fun n ↦ (((n : ℂ) + 2) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (1 - s) with hB
  have hAs : Summable A := by
    have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa [hA] using this
  have hG := summable_zetaTerm hs0 hs1
  have hAB : ∀ n, zetaTerm n s = A n - B n := fun n ↦ rfl
  have hBs : Summable B := by
    have : B = fun n ↦ A n - zetaTerm n s := by funext n; rw [hAB]; ring
    rw [this]; exact hAs.sub hG
  have hBsum : ∑' n, B n = -1 / (1 - s) := by
    have ht := hBs.hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, B n) atTop (𝓝 (-1 / (1 - s))) := by
      have e : ∀ K : ℕ, ∑ n ∈ Finset.range K, B n = (((K : ℂ) + 1) ^ (1 - s) - 1) / (1 - s) := by
        intro K; rw [hB, ← Finset.sum_div, sum_range_tele]
      simp_rw [e]
      have hz : (1 - s).re < 0 := by simp; linarith
      have := ((tendsto_natCast_add_one_cpow hz).sub_const 1).div_const (1 - s)
      simpa using this
    exact tendsto_nhds_unique ht ht2
  have hz : riemannZeta s = ∑' n, A n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsum : ∑' n, zetaTerm n s = ∑' n, A n - ∑' n, B n := by
    rw [← hAs.tsum_sub hBs]; exact tsum_congr hAB
  rw [hsum, hBsum, hz]
  have : (s - 1) ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring


/-- The right-hand side of the continuation formula. -/
private noncomputable def zetaRhs (s : ℂ) : ℂ := 1 / (s - 1) + ∑' n, zetaTerm n s

private lemma zetaTerm_eq_fun (n : ℕ) : zetaTerm n = fun s =>
    ((n : ℂ) + 1) ^ (-s) - (((n : ℂ) + 2) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (1 - s) := by
  funext s; simp only [zetaTerm, cpow_neg, one_div]

private lemma differentiableAt_zetaTerm (n : ℕ) {s : ℂ} (hs1 : s ≠ 1)
    : DifferentiableAt ℂ (zetaTerm n) s := by
  have hb1 : ((n : ℂ) + 1) ≠ 0 := by
    have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast Nat.succ_ne_zero n
  have hb2 : ((n : ℂ) + 2) ≠ 0 := by
    have : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : n + 2 ≠ 0)
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [zetaTerm_eq_fun]
  have d1 : DifferentiableAt ℂ (fun s : ℂ ↦ ((n : ℂ) + 1) ^ (-s)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hb1)
  have d2 : DifferentiableAt ℂ (fun s : ℂ ↦ ((n : ℂ) + 2) ^ (1 - s)) s :=
    ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl hb2)
  have d3 : DifferentiableAt ℂ (fun s : ℂ ↦ ((n : ℂ) + 1) ^ (1 - s)) s :=
    ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl hb1)
  have d4 : DifferentiableAt ℂ (fun s : ℂ ↦ (1 : ℂ) - s) s :=
    (differentiableAt_const 1).sub differentiableAt_id
  exact d1.sub ((d2.sub d3).div d4 h1s)

private lemma differentiableAt_zetaRhs {s0 : ℂ} (h0 : 0 < s0.re) (h1 : s0 ≠ 1)
    : DifferentiableAt ℂ zetaRhs s0 := by
  set V : Set ℂ := {s | s0.re / 2 < s.re} ∩ {s | ‖s‖ < ‖s0‖ + 1} ∩ {s | s ≠ 1} with hV
  have hVo : IsOpen V := by
    refine ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)).inter isOpen_ne
  have hs0V : s0 ∈ V := ⟨⟨by simp; linarith, by simp⟩, h1⟩
  have hsum : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n, zetaTerm n w) V := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ ↦ (‖s0‖ + 1) * ((n : ℝ) + 1) ^ (-(s0.re / 2) - 1)) ?_ ?_ hVo ?_
    · exact (summable_rpow_shift (by linarith)).mul_left _
    · intro n w hw; exact (differentiableAt_zetaTerm n hw.2).differentiableWithinAt
    · intro n w hw
      have hwr : 0 < w.re := by have := hw.1.1; simp at this; linarith
      refine (norm_zetaTerm_le n hwr hw.2).trans ?_
      have hw2 : ‖w‖ ≤ ‖s0‖ + 1 := by have := hw.1.2; simp at this; linarith
      have hw3 : s0.re / 2 ≤ w.re := by have := hw.1.1; simp at this; linarith
      have hb : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
      apply mul_le_mul hw2 (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (by positivity)
        (by positivity)
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ ∑' n, zetaTerm n w) s0 :=
    hsum.differentiableAt (hVo.mem_nhds hs0V)
  have hinv : DifferentiableAt ℂ (fun s : ℂ ↦ 1 / (s - 1)) s0 :=
    (differentiableAt_const 1).div (differentiableAt_id.sub (differentiableAt_const 1))
      (sub_ne_zero.mpr h1)
  exact hinv.add hd

private lemma isPreconnected_halfPlane_punctured :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  set S1 : Set ℂ := {s | 0 < s.re} ∩ {s | s.re < 1}
  set S2 : Set ℂ := {s | 1 < s.re}
  set S3 : Set ℂ := {s | 0 < s.re} ∩ {s | 0 < s.im}
  set S4 : Set ℂ := {s | 0 < s.re} ∩ {s | s.im < 0}
  have c1 : IsPreconnected S1 :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have c2 : IsPreconnected S2 := (convex_halfSpace_re_gt 1).isPreconnected
  have c3 : IsPreconnected S3 :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have c4 : IsPreconnected S4 :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have e : {s : ℂ | 0 < s.re ∧ s ≠ 1} = ((S1 ∪ S3) ∪ S2) ∪ S4 := by
    ext s
    simp only [S1, S2, S3, S4, mem_ofPred_eq, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨h0, h1⟩
      rcases lt_trichotomy s.im 0 with hi | hi | hi
      · right; exact ⟨h0, hi⟩
      · rcases lt_trichotomy s.re 1 with hr | hr | hr
        · left; left; left; exact ⟨h0, hr⟩
        · exact absurd (Complex.ext (by simpa using hr) (by simpa using hi)) h1
        · left; right; exact hr
      · left; left; right; exact ⟨h0, hi⟩
    · rintro (((⟨h0, h1⟩ | ⟨h0, h1⟩) | h) | ⟨h0, h1⟩)
      · exact ⟨h0, fun h ↦ by rw [h] at h1; simp at h1⟩
      · exact ⟨h0, fun h ↦ by rw [h] at h1; simp at h1⟩
      · exact ⟨by linarith, fun h' ↦ by rw [h'] at h; simp at h⟩
      · exact ⟨h0, fun h ↦ by rw [h] at h1; simp at h1⟩
  rw [e]
  refine IsPreconnected.union (2 - I) ?_ ?_ ?_ c4
  · exact Or.inr (by simp [S2])
  · simp [S4]
  refine IsPreconnected.union (2 + I) ?_ ?_ ?_ c2
  · exact Or.inr (by simp [S3])
  · simp [S2]
  refine IsPreconnected.union ((1 / 2 : ℂ) + I) ?_ ?_ c1 c3
  · simp [S1]; norm_num
  · simp [S3]

/-- The continuation formula: for `0 < re s`, `s ≠ 1`,
`ζ(s) = 1/(s-1) + ∑_{m ≥ 1} (m^{-s} - ∫_m^{m+1} u^{-s} du)`. -/
private lemma riemannZeta_eq_zetaRhs {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = zetaRhs s := by
  set U : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1}
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hz : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun s hs ↦ (differentiableAt_riemannZeta hs.2).differentiableWithinAt)
        hUo
  have hF : AnalyticOnNhd ℂ zetaRhs U :=
    DifferentiableOn.analyticOnNhd
      (fun s hs ↦ (differentiableAt_zetaRhs hs.1 hs.2).differentiableWithinAt)
        hUo
  have h2 : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] zetaRhs := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)) ?_
    intro s hs; exact riemannZeta_eq_one_div_sub_one_add_tsum_of_one_lt_re hs
  exact hz.eqOn_of_preconnected_of_eventuallyEq hF isPreconnected_halfPlane_punctured
      h2 hev ⟨hs, hs1⟩

theorem riemannZeta_eq_one_div_sub_one_add_tsum {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + ∑' n, zetaTerm n s :=
  riemannZeta_eq_zetaRhs hs hs1

end RiemannZeta
