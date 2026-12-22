/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
module

public import Mathlib.NumberTheory.LSeries.DavenportHeilbronn.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.NumberTheory.DiophantineApproximation.Kronecker
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.Order.IntermediateValue

/-!
# Off-Line Zeros of the Davenport–Heilbronn Function in `Re s > 1`

This file proves the classical 1936 theorem of Davenport and Heilbronn: the entire function
$`f_{\mathrm{DH}}(s)` (and its completed counterpart $`\Lambda_{\mathrm{DH}}(s)`) has infinitely
many zeros in the half-plane $`\operatorname{Re} s > 1`—and consequently, by the symmetric
functional equation $`\Lambda_{\mathrm{DH}}(1 - s) = \Lambda_{\mathrm{DH}}(s)`, also infinitely
many zeros in $`\operatorname{Re} s < 0`.

## Proof strategy

The proof follows Bohr's method via Kronecker's approximation theorem, with two notable
simplifications that keep the entire formalization conceptual and free of numerical tables:

1. **Real sign twist.** Define the completely multiplicative real sign function
   $`\theta : \mathbb{N} \to \{-1, 1\}` by $`\theta(p) = -1` for primes $`p \equiv 2 \pmod 5` and
   $`\theta(p) = 1` for all other primes. On $`\operatorname{Re} s > 1`, the twisted series
   $`g(s) = \sum_{n=1}^\infty a_{\mathrm{DH}}(n)\theta(n) n^{-s}` aligns the imaginary Euler
   factors at $`p \equiv 2, 3 \pmod 5` so that for real $`\sigma > 1`,
   $$`g(\sigma) = e^{R(\sigma)} \big(\cos \Phi(\sigma) - \kappa \sin \Phi(\sigma)\big),
   \qquad \Phi(\sigma) = \sum_{p \equiv 2, 3 \pmod 5} \arctan(p^{-\sigma}).`
2. **Exact phase divergence via the quadratic character.** Using the quadratic character
   $`\chi_5^2 \pmod 5` and the Euler product identity,
   $$`\log \frac{|L(\sigma, \mathbf{1}_5)|}{|L(\sigma, \chi_5^2)|}
     = \sum_{p \equiv 2, 3 \pmod 5} \log \frac{1 + p^{-\sigma}}{1 - p^{-\sigma}}
     \le 6\,\Phi(\sigma).`
   Since $`L(\sigma, \mathbf{1}_5)` has a pole at $`1` and $`L(1, \chi_5^2) \ne 0`, we obtain
   $`\Phi(\sigma) \to +\infty` as $`\sigma \to 1^+`, while $`\Phi(3) \le 1/2 < \pi/4`. By the
   intermediate value theorem, $`g(\sigma_0) = 0` for some real $`\sigma_0 > 1`.
3. **Kronecker approximation and Minimum Modulus Principle.** Because $`g(3) \ne 0`, the zero
   $`\sigma_0` is isolated, so $`|g|` has a positive minimum $`\delta` on a small circle
   $`|z - \sigma_0| = r` inside $`\operatorname{Re} z > 1`. Truncating the tail and applying
   `Complex.exists_norm_natCast_cpow_neg_mul_I_sub_lt` yields arbitrarily large $`t > T` with
   $`|f_{\mathrm{DH}}(z + it) - g(z)| < \delta / 3` on the closed disk $`\overline{B}(\sigma_0, r)`.
   Applying the maximum modulus principle to $`(f_{\mathrm{DH}}(\cdot + it))^{-1}` (the minimum
   modulus principle) produces a zero $`z \in B(\sigma_0, r)` of $`f_{\mathrm{DH}}(z + it)`.

## Main theorems

* `exists_davenportHeilbronn_zero_one_lt_re`: for every `T : ℝ`, there exists `s : ℂ` with
  `1 < s.re`, `T < s.im`, and `davenportHeilbronn s = 0`.
* `exists_completedDavenportHeilbronn_zero_one_lt_re`: the same for `completedDavenportHeilbronn`.
* `infinite_completedDavenportHeilbronn_zeros_one_lt_re`: `completedDavenportHeilbronn` has
  infinitely many zeros in `1 < s.re`.
* `infinite_completedDavenportHeilbronn_zeros_re_lt_zero`: `completedDavenportHeilbronn` has
  infinitely many zeros in `s.re < 0`.

## References

* H. Davenport and H. Heilbronn, *On the zeros of certain Dirichlet series*,
  J. London Math. Soc. 11 (1936), 181–185 and 307–312.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., §10.25.

## Tags

Davenport-Heilbronn function, off-line zeros, Riemann hypothesis counterexample, Kronecker theorem
-/

public section

open Complex Filter Topology
open scoped ComplexConjugate

namespace DavenportHeilbronn

section MinimumModulus

/-- Minimum modulus zero-existence criterion: if `f` is holomorphic on `closedBall z₀ r` (`0 < r`),
`‖f z₀‖ < δ`, and `δ ≤ ‖f z‖` on `sphere z₀ r` (with `0 < δ`), then `f` vanishes at some point
in `ball z₀ r`. -/
private lemma exists_eq_zero_in_ball_of_norm_lt_sphere {f : ℂ → ℂ} {z₀ : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ r))
    (h0 : ‖f z₀‖ < δ) (hsph : ∀ z ∈ Metric.sphere z₀ r, δ ≤ ‖f z‖) :
    ∃ z ∈ Metric.ball z₀ r, f z = 0 := by
  by_contra hno
  push Not at hno
  have hne_cl : ∀ z ∈ Metric.closedBall z₀ r, f z ≠ 0 := by
    intro z hz
    rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hz) with heq | hlt
    · intro hfz
      have hge := hsph z (Metric.mem_sphere.mpr heq)
      rw [hfz, norm_zero] at hge
      linarith
    · exact hno z (Metric.mem_ball.mpr hlt)
  have hcl_eq : closure (Metric.ball z₀ r) = Metric.closedBall z₀ r := closure_ball z₀ hr.ne'
  have hdiff_inv : DiffContOnCl ℂ (fun z ↦ (f z)⁻¹) (Metric.ball z₀ r) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact ((hf z (Metric.ball_subset_closedBall hz)).mono
        Metric.ball_subset_closedBall).inv (hne_cl z (Metric.ball_subset_closedBall hz))
    · rw [hcl_eq]
      exact hf.continuousOn.inv₀ hne_cl
  have hbound : ‖(f z₀)⁻¹‖ ≤ δ⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff_inv ?_ ?_
    · intro z hz
      have hzs : z ∈ Metric.sphere z₀ r := Metric.frontier_ball_subset_sphere hz
      rw [norm_inv]
      exact inv_anti₀ hδ (hsph z hzs)
    · rw [hcl_eq]
      exact Metric.mem_closedBall_self hr.le
  rw [norm_inv] at hbound
  have hfz0_pos : 0 < ‖f z₀‖ := norm_pos_iff.mpr (hne_cl z₀ (Metric.mem_closedBall_self hr.le))
  have hge : δ ≤ ‖f z₀‖ := (inv_le_inv₀ hfz0_pos hδ).mp hbound
  linarith

end MinimumModulus

section SignTwistAndSeries

private def signTwistExp (n : ℕ) : ℕ :=
  n.factorization.sum fun p e ↦ if p % 5 = 2 then e else 0

private lemma signTwistExp_one : signTwistExp 1 = 0 := by
  simp [signTwistExp]

private lemma signTwistExp_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    signTwistExp (m * n) = signTwistExp m + signTwistExp n := by
  unfold signTwistExp
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> rfl)

private lemma signTwistExp_prime {p : ℕ} (hp : p.Prime) :
    signTwistExp p = if p % 5 = 2 then 1 else 0 := by
  unfold signTwistExp
  rw [hp.factorization, Finsupp.sum_single_index (by simp)]

/-- Completely multiplicative real sign twist sending primes `p ≡ 2 (mod 5)` to `-1` and all other
primes to `1`. -/
private noncomputable def signTwist : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else (-1 : ℂ) ^ signTwistExp n
  map_zero' := by simp
  map_one' := by simp [signTwistExp_one]
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    · by_cases hn : n = 0
      · simp [hn]
      · simp [mul_ne_zero hm hn, hm, hn, signTwistExp_mul hm hn, pow_add]

private lemma signTwist_prime {p : ℕ} (hp : p.Prime) :
    signTwist p = if p % 5 = 2 then -1 else 1 := by
  simp only [signTwist, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hp.ne_zero, ↓reduceIte,
    signTwistExp_prime hp]
  split_ifs <;> simp

private lemma norm_signTwist_of_ne_zero {n : ℕ} (hn : n ≠ 0) : ‖signTwist n‖ = 1 := by
  simp [signTwist, hn]

private lemma norm_signTwist_le_one (n : ℕ) : ‖signTwist n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [signTwist, hn]
  · rw [norm_signTwist_of_ne_zero hn]

private lemma conj_signTwist (n : ℕ) : conj (signTwist n) = signTwist n := by
  by_cases hn : n = 0
  · simp [signTwist, hn]
  · simp [signTwist, hn]

private noncomputable def twistedSummandHom (χ : DirichletCharacter ℂ 5) {s : ℂ} (hs : s ≠ 0) :
    ℕ →*₀ ℂ where
  toFun n := χ n * signTwist n * (n : ℂ) ^ (-s)
  map_zero' := by simp [hs]
  map_one' := by simp
  map_mul' m n := by
    simp only [Nat.cast_mul, map_mul, Complex.natCast_mul_cpow]
    ring

private lemma summable_twistedSummand (χ : DirichletCharacter ℂ 5) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n ↦ ‖twistedSummandHom χ (ne_zero_of_one_lt_re hs) n‖ := by
  refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  simp only [twistedSummandHom, riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    norm_mul]
  have h1 : ‖χ n‖ * ‖signTwist n‖ ≤ 1 := by
    nlinarith [χ.norm_le_one n, norm_signTwist_le_one n, norm_nonneg (χ n),
      norm_nonneg (signTwist n)]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

private noncomputable def twistedDH (s : ℂ) : ℂ :=
  LSeries (fun n ↦ seq n * signTwist n) s

private lemma twistedDH_eq_linear_comb {s : ℂ} (hs : 1 < s.re) :
    twistedDH s =
      coeff * (∑' n : ℕ, twistedSummandHom chi5 (ne_zero_of_one_lt_re hs) n) +
      conj coeff * (∑' n : ℕ, twistedSummandHom chi5⁻¹ (ne_zero_of_one_lt_re hs) n) := by
  have hs0 : s ≠ 0 := ne_zero_of_one_lt_re hs
  have hsum1 : Summable (twistedSummandHom chi5 hs0) := (summable_twistedSummand chi5 hs).of_norm
  have hsum2 : Summable (twistedSummandHom chi5⁻¹ hs0) :=
    (summable_twistedSummand chi5⁻¹ hs).of_norm
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hsum1.mul_left coeff) (hsum2.mul_left (conj coeff))]
  unfold twistedDH LSeries
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn, LSeries.term, twistedSummandHom, hs0]
  · simp only [LSeries.term_of_ne_zero hn, twistedSummandHom, MonoidWithZeroHom.coe_mk,
      ZeroHom.coe_mk, cpow_neg, div_eq_mul_inv, seq_def]
    ring

private lemma summable_twistedDH_term {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ LSeries.term (fun k ↦ seq k * signTwist k) s n := by
  refine (summable_riemannZetaSummand hs).of_norm_bounded fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, riemannZetaSummandHom, MonoidWithZeroHom.coe_mk,
      ZeroHom.coe_mk, cpow_neg, div_eq_mul_inv, norm_mul]
    have h1 : ‖seq n‖ * ‖signTwist n‖ ≤ 1 := by
      nlinarith [norm_seq_le_one n, norm_signTwist_le_one n, norm_nonneg (seq n),
        norm_nonneg (signTwist n)]
    exact mul_le_of_le_one_left (norm_nonneg _) h1

private lemma abscissaOfAbsConv_twisted_le_one :
    LSeries.abscissaOfAbsConv (fun n ↦ seq n * signTwist n) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
  have hy1 : (1 : ℝ) < (y : ℂ).re := by simpa using hy
  exact summable_twistedDH_term hy1

private lemma twistedDH_analyticOnNhd :
    AnalyticOnNhd ℂ twistedDH {s : ℂ | 1 < s.re} := by
  refine (LSeries_analyticOnNhd (fun n ↦ seq n * signTwist n)).mono fun s hs ↦ ?_
  have hle : LSeries.abscissaOfAbsConv (fun n ↦ seq n * signTwist n) ≤ (1 : EReal) :=
    abscissaOfAbsConv_twisted_le_one
  exact hle.trans_lt (by exact_mod_cast hs)

/-- Elementary telescoping bound `∑' n : ℕ, ((n + 2 : ℝ) ^ (3 : ℝ))⁻¹ ≤ 1 / 2`. -/
private lemma tsum_nat_add_two_cube_inv_le_half :
    ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹ ≤ 1 / 2 := by
  have htele : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)))
      (1 / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
            (1 / 2 : ℝ) * (1 - 1 / ((N : ℝ) + 1)) := by
        intro N
        rw [← Finset.mul_sum]
        congr 1
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [hpart]
      have hlim : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (1 - 1 / ((N : ℝ) + 1))) atTop
          (𝓝 ((1 / 2 : ℝ) * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat))
      simpa using hlim
    · intro n
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le h1 (by linarith)
      linarith
  have hsum : Summable (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)).comp_injective
      (fun _ _ h ↦ by omega)
  calc ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹
      ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
        refine hsum.tsum_le_tsum (fun n ↦ ?_) htele.summable
        have hpow3 : ((n + 2 : ℕ) : ℝ) ^ (3 : ℝ) = ((n : ℝ) + 2) ^ 3 := by
          push_cast; norm_cast
        rw [hpow3, ← one_div]
        have hrhs : (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
            1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          field_simp; ring
        rw [hrhs]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [sq_nonneg ((n : ℝ) + 1)]
    _ = 1 / 2 := htele.tsum_eq

private lemma twistedDH_three_ne_zero : twistedDH 3 ≠ 0 := by
  have h3_re : (1 : ℝ) < (3 : ℂ).re := by norm_num
  have hsum : Summable (fun n : ℕ ↦ LSeries.term (fun k ↦ seq k * signTwist k) 3 n) :=
    summable_twistedDH_term h3_re
  have hsplit : twistedDH 3 =
      1 + ∑' n : ℕ, LSeries.term (fun k ↦ seq k * signTwist k) 3 (n + 2) := by
    unfold twistedDH LSeries
    rw [hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    have hsum1 : Summable (fun n : ℕ ↦ LSeries.term (fun k ↦ seq k * signTwist k) 3 (n + 1)) :=
      hsum.comp_injective Nat.succ_injective
    rw [hsum1.tsum_eq_zero_add]
    have ht1 : LSeries.term (fun k ↦ seq k * signTwist k) 3 1 = 1 := by
      simp [LSeries.term, seq_one]
    rw [ht1]
  have htail : ‖∑' n : ℕ, LSeries.term (fun k ↦ seq k * signTwist k) 3 (n + 2)‖ ≤ 1 / 2 := by
    have hsum_norm :
        Summable (fun n : ℕ ↦ ‖LSeries.term (fun k ↦ seq k * signTwist k) 3 (n + 2)‖) :=
      hsum.norm.comp_injective (fun _ _ h ↦ by omega)
    have hsum_rpow : Summable (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)).comp_injective
        (fun _ _ h ↦ by omega)
    calc ‖∑' n : ℕ, LSeries.term (fun k ↦ seq k * signTwist k) 3 (n + 2)‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun k ↦ seq k * signTwist k) 3 (n + 2)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹ := by
          refine hsum_norm.tsum_le_tsum (fun n ↦ ?_) hsum_rpow
          rw [LSeries.term_of_ne_zero (by omega : n + 2 ≠ 0), norm_div,
            Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 2)]
          have h3 : (3 : ℂ).re = 3 := by norm_num
          rw [h3, div_eq_mul_inv]
          have hnum : ‖seq (n + 2) * signTwist (n + 2)‖ ≤ 1 := by
            rw [norm_mul]
            nlinarith [norm_seq_le_one (n + 2), norm_signTwist_le_one (n + 2),
              norm_nonneg (seq (n + 2)), norm_nonneg (signTwist (n + 2))]
          exact mul_le_of_le_one_left (by positivity) hnum
      _ ≤ 1 / 2 := tsum_nat_add_two_cube_inv_le_half
  intro h0
  rw [hsplit] at h0
  have hneg : ∑' n : ℕ, LSeries.term (fun k ↦ seq k * signTwist k) 3 (n + 2) = -1 :=
    eq_neg_of_add_eq_zero_right h0
  rw [hneg, norm_neg, norm_one] at htail
  norm_num at htail

end SignTwistAndSeries

section PhaseAndRealZero

private lemma arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : MonotoneOn (fun y ↦ y - Real.arctan y) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_id.sub Real.continuous_arctan).continuousOn
      (differentiable_id.sub Real.differentiable_arctan).differentiableOn fun t _ ↦ by
        have hd : HasDerivAt (fun y ↦ y - Real.arctan y) (1 - 1 / (1 + t ^ 2)) t :=
          (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
        rw [hd.deriv]
        have hle : 1 / (1 + t ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
        linarith
  have h0 := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [sub_zero, Real.arctan_zero] at h0
  linarith

private lemma arg_one_add_mul_I (x : ℝ) : Complex.arg (1 + (x : ℂ) * I) = Real.arctan x := by
  set r : ℝ := Real.sqrt (1 + x ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have heq : (1 : ℂ) + (x : ℂ) * I =
      (r : ℂ) * (Complex.cos (Real.arctan x) + Complex.sin (Real.arctan x) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    apply Complex.ext
    · simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, zero_mul, r]
      field_simp [hr.ne']
    · simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero, zero_add, zero_mul, r]
      field_simp [hr.ne']
  rw [heq]
  have hmem : Real.arctan x ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h := Real.arctan_mem_Ioo x
    exact ⟨by linarith [Real.pi_pos, h.1], by linarith [Real.pi_pos, h.2]⟩
  exact Complex.arg_mul_cos_add_sin_mul_I hr hmem

private lemma im_neg_clog_one_sub_twisted (p : Nat.Primes) {σ : ℝ} (hσ : 1 < σ) :
    (-Complex.log (1 - chi5 (p : ℕ) * signTwist (p : ℕ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))).im =
      -(if (p : ℕ) % 5 = 2 ∨ (p : ℕ) % 5 = 3 then Real.arctan (((p : ℕ) : ℝ) ^ (-σ)) else 0) := by
  have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.property.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℕ) := Nat.cast_le.mpr p.property.two_le
  have hx_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hp_pos (-σ)
  have hx_lt1 : ((p : ℕ) : ℝ) ^ (-σ) < 1 := by
    rw [Real.rpow_neg hp_pos.le, inv_lt_one_iff₀]
    right
    calc (1 : ℝ) < 2 := by norm_num
      _ ≤ (p : ℕ) := hp_ge2
      _ = ((p : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((p : ℕ) : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.le
  have hcpow : ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp_pos.le]
  have hcast : ((p : ℕ) : ZMod 5) = (((p : ℕ) % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod _ 5).symm
  set x : ℝ := ((p : ℕ) : ℝ) ^ (-σ)
  rw [hcpow, signTwist_prime p.property, hcast]
  have hmod : (p : ℕ) % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize (p : ℕ) % 5 = r at hmod ⊢
  interval_cases r
  · simp [chi5_zero]
  · simp only [Nat.cast_one, chi5_one, one_mul, ↓reduceIte, mul_one, Nat.reduceEqDiff, or_self,
      neg_zero]
    rw [neg_im, Complex.log_im, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.arg_ofReal_of_nonneg (by linarith)]
    simp
  · simp only [Nat.cast_ofNat, chi5_two, ↓reduceIte, mul_neg, mul_one, true_or, neg_im,
      Complex.log_im]
    rw [show (1 : ℂ) - -I * (x : ℂ) = 1 + (x : ℂ) * I by ring, arg_one_add_mul_I]
  · simp only [Nat.cast_ofNat, chi5_three, Nat.reduceEqDiff, ↓reduceIte, mul_one, or_true,
      neg_im, Complex.log_im]
    rw [show (1 : ℂ) - -I * (x : ℂ) = 1 + (x : ℂ) * I by ring, arg_one_add_mul_I]
  · simp only [Nat.cast_ofNat, chi5_four, Nat.reduceEqDiff, ↓reduceIte, mul_one,
      neg_mul, one_mul, sub_neg_eq_add, or_self, neg_zero]
    rw [neg_im, Complex.log_im, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.arg_ofReal_of_nonneg (by linarith)]
    simp

/-- The accumulated phase `Φ(σ) = ∑_{p ≡ 2, 3 (mod 5)} arctan (p ^ (-σ))` for real `σ > 1`. -/
private noncomputable def phase (σ : ℝ) : ℝ :=
  ∑' p : Nat.Primes,
    if (p : ℕ) % 5 = 2 ∨ (p : ℕ) % 5 = 3 then Real.arctan (((p : ℕ) : ℝ) ^ (-σ)) else 0

private lemma summable_phase_term {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : Nat.Primes ↦
      if (p : ℕ) % 5 = 2 ∨ (p : ℕ) % 5 = 3 then Real.arctan (((p : ℕ) : ℝ) ^ (-σ)) else 0 := by
  have hdom : Summable fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-σ) := by
    have hnat : Summable fun n : ℕ ↦ (n : ℝ) ^ (-σ) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hσ
    exact hnat.comp_injective Subtype.val_injective
  refine hdom.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · split_ifs
    · exact Real.arctan_nonneg.mpr (by positivity)
    · exact le_rfl
  · split_ifs
    · exact arctan_le_self (by positivity)
    · positivity

private lemma continuousOn_phase : ContinuousOn phase (Set.Ioi 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨σ, hσ⟩ ↦ ?_
  have hσ1 : 1 < σ := Set.mem_Ioi.mp hσ
  let a : ℝ := (1 + σ) / 2
  have ha1 : 1 < a := by simp only [a]; linarith
  have haσ : a < σ := by simp only [a]; linarith
  have hcont_Ici : ContinuousOn phase (Set.Ici a) := by
    have hdom : Summable fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-a) := by
      have hnat : Summable fun n : ℕ ↦ (n : ℝ) ^ (-a) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr ha1
      exact hnat.comp_injective Subtype.val_injective
    refine continuousOn_tsum (fun p ↦ ?_) hdom fun p x hx ↦ ?_
    · split_ifs
      · have hp : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.property.pos
        exact (Real.continuous_arctan.comp
          ((continuous_const.rpow continuous_neg (fun _ ↦ Or.inl hp.ne')))).continuousOn
      · exact continuousOn_const
    · split_ifs
      · have hpos : (0 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (-x) := by positivity
        have hnn : 0 ≤ Real.arctan (((p : ℕ) : ℝ) ^ (-x)) := Real.arctan_nonneg.mpr hpos
        rw [Real.norm_of_nonneg hnn]
        have hpow : ((p : ℕ) : ℝ) ^ (-x) ≤ ((p : ℕ) : ℝ) ^ (-a) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_lt.le)
            (neg_le_neg (Set.mem_Ici.mp hx))
        exact (arctan_le_self hpos).trans hpow
      · simp only [norm_zero]
        positivity
  have hca : ContinuousAt phase σ :=
    hcont_Ici.continuousAt (Ici_mem_nhds haσ)
  exact hca.comp continuous_subtypeVal.continuousAt

/-- Exact real-axis formula for the twisted Davenport–Heilbronn function:
`twistedDH σ = exp(R(σ)) * (cos (phase σ) - kappa * sin (phase σ))` for real `σ > 1`. -/
private lemma twistedDH_ofReal_eq {σ : ℝ} (hσ : 1 < σ) :
    ∃ R : ℝ, twistedDH (σ : ℂ) =
      ((Real.exp R * (Real.cos (phase σ) - kappa * Real.sin (phase σ)) : ℝ) : ℂ) := by
  have hσ_re : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hσ0 : (σ : ℂ) ≠ 0 := ne_zero_of_one_lt_re hσ_re
  let f1 := twistedSummandHom chi5 hσ0
  let f2 := twistedSummandHom chi5⁻¹ hσ0
  have hsum1 : Summable (fun n ↦ ‖f1 n‖) := summable_twistedSummand chi5 hσ_re
  let S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - f1 p)
  have hexp1 : Complex.exp S = ∑' n : ℕ, f1 n :=
    EulerProduct.exp_tsum_primes_log_eq_tsum hsum1
  have hconj_tsum : ∑' n : ℕ, f2 n = conj (∑' n : ℕ, f1 n) := by
    rw [Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [f1, f2, twistedSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, map_mul,
      chi5_inv_apply, conj_signTwist]
    congr 1
    by_cases hn : n = 0
    · simp [hn, hσ0]
    · have harg : ((n : ℂ)).arg ≠ Real.pi := by
        rw [Complex.natCast_arg]
        exact Real.pi_pos.ne
      have hconj_cpow := Complex.cpow_conj (n : ℂ) (-(σ : ℂ)) harg
      simpa [Complex.conj_natCast, Complex.conj_ofReal] using hconj_cpow
  have hsum_log : Summable fun p : Nat.Primes ↦ -Complex.log (1 - f1 p) :=
    hsum1.of_norm.clog_one_sub.neg.subtype Nat.Prime
  have hSim : S.im = -phase σ := by
    have him := Complex.im_tsum hsum_log
    rw [him]
    simp only [phase, ← tsum_neg]
    refine tsum_congr fun p ↦ ?_
    exact im_neg_clog_one_sub_twisted p hσ
  refine ⟨S.re, ?_⟩
  rw [twistedDH_eq_linear_comb hσ_re, hconj_tsum, ← hexp1]
  have htw : coeff * Complex.exp S + conj coeff * conj (Complex.exp S) =
      ((2 * (coeff * Complex.exp S).re : ℝ) : ℂ) := by
    rw [← map_mul, Complex.add_conj]
  rw [htw]
  congr 1
  have hexp_re : (Complex.exp S).re = Real.exp S.re * Real.cos S.im := Complex.exp_re S
  have hexp_im : (Complex.exp S).im = Real.exp S.re * Real.sin S.im := Complex.exp_im S
  rw [Complex.mul_re, coeff_re, coeff_im, hexp_re, hexp_im, hSim, Real.cos_neg, Real.sin_neg]
  ring

private lemma phase_three_le_half : phase 3 ≤ 1 / 2 := by
  have hsum_nat : Summable fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)).comp_injective
      (fun _ _ h ↦ by omega)
  let h : ℕ → ℝ := fun n ↦
    if n.Prime then
      if n % 5 = 2 ∨ n % 5 = 3 then Real.arctan ((n : ℝ) ^ (-(3 : ℝ))) else 0
    else 0
  have hh_le : ∀ n : ℕ, h (n + 2) ≤ (((n + 2 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹ := by
    intro n
    simp only [h]
    split_ifs
    · rw [← Real.rpow_neg (Nat.cast_nonneg _)]
      exact arctan_le_self (by positivity)
    · positivity
    · positivity
  have hh_nn : ∀ n : ℕ, 0 ≤ h n := by
    intro n
    simp only [h]
    split_ifs
    · exact Real.arctan_nonneg.mpr (by positivity)
    · exact le_rfl
    · exact le_rfl
  have hsum_h2 : Summable fun n : ℕ ↦ h (n + 2) :=
    hsum_nat.of_nonneg_of_le (fun n ↦ hh_nn (n + 2)) hh_le
  have hsum_h : Summable h := (summable_nat_add_iff 2).mp hsum_h2
  have hphase_eq : phase 3 = ∑' n : ℕ, h (n + 2) := by
    have hsub : phase 3 = ∑' n : ℕ, h n := by
      have hind := tsum_subtype {n : ℕ | n.Prime}
        (fun n ↦ if n % 5 = 2 ∨ n % 5 = 3 then Real.arctan ((n : ℝ) ^ (-(3 : ℝ))) else 0)
      have hpr : phase 3 =
          ∑' x : ↑{n : ℕ | n.Prime},
            if (x : ℕ) % 5 = 2 ∨ (x : ℕ) % 5 = 3 then
              Real.arctan (((x : ℕ) : ℝ) ^ (-(3 : ℝ)))
            else 0 := rfl
      rw [hpr]
      simpa only [h, Set.indicator, Set.mem_ofPred_eq] using hind
    rw [hsub, hsum_h.tsum_eq_zero_add]
    have hsum_h1 : Summable fun n : ℕ ↦ h (n + 1) := hsum_h.comp_injective Nat.succ_injective
    rw [hsum_h1.tsum_eq_zero_add]
    have h0 : h 0 = 0 := by simp [h]
    have h1 : h 1 = 0 := by simp [h]
    simp [h0, h1]
  rw [hphase_eq]
  exact (hsum_h2.tsum_le_tsum hh_le hsum_nat).trans tsum_nat_add_two_cube_inv_le_half

private lemma log_one_add_div_one_sub_le_six_arctan {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.log ((1 + x) / (1 - x)) ≤ 6 * Real.arctan x := by
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1px_pos : 0 < 1 + x := by linarith
  have hlog : Real.log ((1 + x) / (1 - x)) ≤ 3 * x := by
    have hdiv : (1 + x) / (1 - x) = 1 + 2 * x / (1 - x) := by field_simp; ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos h1px_pos h1mx_pos)
    rw [hdiv, add_sub_cancel_left] at h1
    have h2 : 2 * x / (1 - x) ≤ 4 * x := by
      rw [div_le_iff₀ h1mx_pos]
      nlinarith
    have hlog_add : Real.log (1 + x) ≤ x := by
      simpa using Real.log_le_sub_one_of_pos h1px_pos
    have hlog_inv : -Real.log (1 - x) ≤ 2 * x := by
      rw [← Real.log_inv]
      have h3 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
      have h4 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
      rw [h4] at h3
      have h5 : x / (1 - x) ≤ 2 * x := by
        rw [div_le_iff₀ h1mx_pos]
        nlinarith
      linarith
    rw [Real.log_div h1px_pos.ne' h1mx_pos.ne']
    linarith
  have harc : x / 2 ≤ Real.arctan x := by
    have hmono : MonotoneOn (fun y ↦ Real.arctan y - y / 2) (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (Real.continuous_arctan.sub (continuous_id.div_const 2)).continuousOn
        (Real.differentiable_arctan.sub (differentiable_id.div_const 2)).differentiableOn
        fun t ht ↦ by
          have hd : HasDerivAt (fun y ↦ Real.arctan y - y / 2) (1 / (1 + t ^ 2) - 1 / 2) t :=
            (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).div_const 2)
          rw [hd.deriv]
          have ht_mem : t ∈ Set.Icc 0 x := interior_subset ht
          have ht1 : t ≤ 1 := by linarith [ht_mem.2]
          have ht0 : 0 ≤ t := ht_mem.1
          have hle : 1 + t ^ 2 ≤ 2 := by nlinarith
          have hinv : (1 / 2 : ℝ) ≤ 1 / (1 + t ^ 2) :=
            one_div_le_one_div_of_le (by positivity) hle
          linarith
    have h0 := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    simp only [Real.arctan_zero, zero_div, sub_zero] at h0
    linarith
  linarith

private lemma chi5_sq_ne_one : chi5 ^ 2 ≠ 1 := by
  intro h
  have h2 : (chi5 ^ 2) (2 : ZMod 5) = (1 : DirichletCharacter ℂ 5) (2 : ZMod 5) :=
    congrFun (congrArg DFunLike.coe h) 2
  have hu : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  rw [pow_two, MulChar.mul_apply, chi5_two, Complex.I_mul_I, MulChar.one_apply hu] at h2
  norm_num at h2

private lemma log_ratio_le_six_phase {σ : ℝ} (hσ : 1 < σ) :
    Real.log (‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (σ : ℂ)‖ /
        ‖DirichletCharacter.LFunction (chi5 ^ 2) (σ : ℂ)‖) ≤ 6 * phase σ := by
  have hσ_re : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hL0 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (σ : ℂ) =
      Complex.exp (∑' p : Nat.Primes,
        -Complex.log (1 - (1 : DirichletCharacter ℂ 5) p * (p : ℂ) ^ (-(σ : ℂ)))) := by
    rw [DirichletCharacter.LFunction_eq_LSeries _ hσ_re,
      DirichletCharacter.LSeries_eulerProduct_exp_log _ hσ_re]
  have hLQ : DirichletCharacter.LFunction (chi5 ^ 2) (σ : ℂ) =
      Complex.exp (∑' p : Nat.Primes,
        -Complex.log (1 - (chi5 ^ 2) p * (p : ℂ) ^ (-(σ : ℂ)))) := by
    rw [DirichletCharacter.LFunction_eq_LSeries _ hσ_re,
      DirichletCharacter.LSeries_eulerProduct_exp_log _ hσ_re]
  have hsum0 : Summable fun p : Nat.Primes ↦
      -Complex.log (1 - (1 : DirichletCharacter ℂ 5) p * (p : ℂ) ^ (-(σ : ℂ))) :=
    (summable_dirichletSummand (1 : DirichletCharacter ℂ 5) hσ_re).of_norm.clog_one_sub.neg.subtype
      Nat.Prime
  have hsumQ : Summable fun p : Nat.Primes ↦
      -Complex.log (1 - (chi5 ^ 2) p * (p : ℂ) ^ (-(σ : ℂ))) :=
    (summable_dirichletSummand (chi5 ^ 2) hσ_re).of_norm.clog_one_sub.neg.subtype Nat.Prime
  have hre0 : Summable fun p : Nat.Primes ↦
      (-Complex.log (1 - (1 : DirichletCharacter ℂ 5) p * (p : ℂ) ^ (-(σ : ℂ)))).re :=
    Complex.reCLM.summable hsum0
  have hreQ : Summable fun p : Nat.Primes ↦
      (-Complex.log (1 - (chi5 ^ 2) p * (p : ℂ) ^ (-(σ : ℂ)))).re :=
    Complex.reCLM.summable hsumQ
  rw [hL0, hLQ, Complex.norm_exp, Complex.norm_exp, ← Real.exp_sub, Real.log_exp]
  rw [Complex.re_tsum hsum0, Complex.re_tsum hsumQ, ← hre0.tsum_sub hreQ]
  rw [phase, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun p ↦ ?_) (hre0.sub hreQ) ((summable_phase_term hσ).mul_left 6)
  have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.property.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℕ) := Nat.cast_le.mpr p.property.two_le
  set x : ℝ := ((p : ℕ) : ℝ) ^ (-σ)
  have hx0 : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 / 2 := by
    simp only [x]
    rw [Real.rpow_neg hp_pos.le, one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (2 : ℝ) ≤ (p : ℕ) := hp_ge2
      _ = ((p : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((p : ℕ) : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.le
  have hcpow : ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = (x : ℂ) := by
    simp only [x]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp_pos.le]
  have hcast : ((p : ℕ) : ZMod 5) = (((p : ℕ) % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod _ 5).symm
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hlog_real : ∀ y : ℝ, 0 < y → (Complex.log (y : ℂ)).re = Real.log y := fun y hy ↦ by
    rw [← Complex.ofReal_log hy.le, Complex.ofReal_re]
  have hchi5_sq : ∀ a : ZMod 5, (chi5 ^ 2) a = chi5 a * chi5 a := fun a ↦ by
    rw [pow_two, MulChar.mul_apply]
  rw [hcpow, hcast, hchi5_sq]
  have hmod : (p : ℕ) % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize (p : ℕ) % 5 = r at hmod ⊢
  interval_cases r
  · have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
    have h10 : (1 : DirichletCharacter ℂ 5) (0 : ZMod 5) = 0 :=
      MulChar.map_nonunit (1 : DirichletCharacter ℂ 5) (not_isUnit_zero (M₀ := ZMod 5))
    simp [chi5_zero, h10]
  · have hu : IsUnit (1 : ZMod 5) := isUnit_one
    simp [MulChar.one_apply hu, chi5_one]
  · have hu : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
    simp only [Nat.cast_ofNat, MulChar.one_apply hu, chi5_two, Complex.I_mul_I, one_mul,
      neg_mul, sub_neg_eq_add, neg_re, true_or, ↓reduceIte]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      hlog_real _ h1mx, hlog_real _ h1px]
    have heq : -Real.log (1 - x) + Real.log (1 + x) = Real.log ((1 + x) / (1 - x)) := by
      rw [Real.log_div h1px.ne' h1mx.ne']
      ring
    rw [heq]
    exact log_one_add_div_one_sub_le_six_arctan hx0 hx_le
  · have hu : IsUnit (3 : ZMod 5) := ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
    simp only [Nat.cast_ofNat, MulChar.one_apply hu, chi5_three, mul_neg, neg_mul, neg_neg,
      Complex.I_mul_I, one_mul, sub_neg_eq_add, neg_re, or_true, ↓reduceIte]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      hlog_real _ h1mx, hlog_real _ h1px]
    have heq : -Real.log (1 - x) + Real.log (1 + x) = Real.log ((1 + x) / (1 - x)) := by
      rw [Real.log_div h1px.ne' h1mx.ne']
      ring
    rw [heq]
    exact log_one_add_div_one_sub_le_six_arctan hx0 hx_le
  · have hu : IsUnit (4 : ZMod 5) := ⟨⟨4, 4, by decide, by decide⟩, rfl⟩
    simp [MulChar.one_apply hu, chi5_four]

private lemma exists_phase_ge_pi_div_two : ∃ σ₁ : ℝ, 1 < σ₁ ∧ σ₁ < 3 ∧ Real.pi / 2 ≤ phase σ₁ := by
  have hres := DirichletCharacter.LFunctionTrivChar_residue_one (N := 5)
  have h5pf : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by decide)
  have hres_val : ∏ p ∈ (5 : ℕ).primeFactors, (1 - (p : ℂ)⁻¹) = (4 / 5 : ℂ) := by
    rw [h5pf, Finset.prod_singleton]
    norm_num
  rw [hres_val] at hres
  have hres_real : Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) *
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (σ : ℂ)) (𝓝[>] 1) (𝓝 (4 / 5)) := by
    have hmap : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun σ hσ ↦ by
          simpa using ne_of_gt (Set.mem_Ioi.mp hσ)⟩
    exact hres.comp hmap
  have hnorm_res : Tendsto (fun σ : ℝ ↦
      (σ - 1) * ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (σ : ℂ)‖)
      (𝓝[>] 1) (𝓝 (4 / 5 : ℝ)) := by
    have h1 := hres_real.norm
    have hnorm45 : ‖(4 / 5 : ℂ)‖ = (4 / 5 : ℝ) := by norm_num
    rw [hnorm45] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hpos : 0 < σ - 1 := sub_pos.mpr (Set.mem_Ioi.mp hσ)
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  have hQ_ne : DirichletCharacter.LFunction (chi5 ^ 2) 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (chi5 ^ 2) (.inl chi5_sq_ne_one) (by simp)
  have hQ_cont : Tendsto (fun σ : ℝ ↦ ‖DirichletCharacter.LFunction (chi5 ^ 2) (σ : ℂ)‖)
      (𝓝[>] 1) (𝓝 ‖DirichletCharacter.LFunction (chi5 ^ 2) 1‖) := by
    have hc := (DirichletCharacter.differentiable_LFunction chi5_sq_ne_one).continuous.norm
    exact (hc.comp Complex.continuous_ofReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  set cQ : ℝ := ‖DirichletCharacter.LFunction (chi5 ^ 2) 1‖
  have hcQ_pos : 0 < cQ := norm_pos_iff.mpr hQ_ne
  have hratio_prod : Tendsto (fun σ : ℝ ↦ (σ - 1) *
      (‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (σ : ℂ)‖ /
        ‖DirichletCharacter.LFunction (chi5 ^ 2) (σ : ℂ)‖))
      (𝓝[>] 1) (𝓝 ((4 / 5 : ℝ) / cQ)) := by
    have hd := hnorm_res.div hQ_cont hcQ_pos.ne'
    refine hd.congr fun σ ↦ ?_
    simp only [Pi.div_apply]
    ring
  set L0 : ℝ := (4 / 5 : ℝ) / cQ
  have hL0_pos : 0 < L0 := div_pos (by norm_num) hcQ_pos
  have hev1 : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      L0 / 2 < (σ - 1) *
        (‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (σ : ℂ)‖ /
          ‖DirichletCharacter.LFunction (chi5 ^ 2) (σ : ℂ)‖) :=
    hratio_prod.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      σ < 1 + min 2 ((L0 / 2) / Real.exp (3 * Real.pi)) := by
    have hpos : 0 < min 2 ((L0 / 2) / Real.exp (3 * Real.pi)) :=
      lt_min (by norm_num) (by positivity)
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      σ ∈ Set.Ioi (1 : ℝ) ∧
        L0 / 2 < (σ - 1) *
          (‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (σ : ℂ)‖ /
            ‖DirichletCharacter.LFunction (chi5 ^ 2) (σ : ℂ)‖) ∧
        σ < 1 + min 2 ((L0 / 2) / Real.exp (3 * Real.pi)) :=
    Filter.Eventually.and self_mem_nhdsWithin (hev1.and hev2)
  obtain ⟨σ₁, hσ1_gt, hσ1_prod, hσ1_lt⟩ := hev.exists
  have hσ1_gt' : 1 < σ₁ := Set.mem_Ioi.mp hσ1_gt
  have hσ1_lt3 : σ₁ < 3 := by
    have : min 2 ((L0 / 2) / Real.exp (3 * Real.pi)) ≤ 2 := min_le_left _ _
    linarith
  have hσ1_sub_pos : 0 < σ₁ - 1 := by linarith
  have hσ1_sub_lt : σ₁ - 1 < (L0 / 2) / Real.exp (3 * Real.pi) := by
    have : min 2 ((L0 / 2) / Real.exp (3 * Real.pi)) ≤ (L0 / 2) / Real.exp (3 * Real.pi) :=
      min_le_right _ _
    linarith
  have hexp_lt : Real.exp (3 * Real.pi) <
      ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (σ₁ : ℂ)‖ /
        ‖DirichletCharacter.LFunction (chi5 ^ 2) (σ₁ : ℂ)‖ := by
    have h1 : Real.exp (3 * Real.pi) * (σ₁ - 1) < L0 / 2 := by
      have h := (lt_div_iff₀ (Real.exp_pos (3 * Real.pi))).mp hσ1_sub_lt
      linarith
    have h2 : Real.exp (3 * Real.pi) * (σ₁ - 1) <
        (σ₁ - 1) * (‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (σ₁ : ℂ)‖ /
          ‖DirichletCharacter.LFunction (chi5 ^ 2) (σ₁ : ℂ)‖) := h1.trans hσ1_prod
    nlinarith
  have hlog_gt : 3 * Real.pi <
      Real.log (‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (σ₁ : ℂ)‖ /
        ‖DirichletCharacter.LFunction (chi5 ^ 2) (σ₁ : ℂ)‖) := by
    rw [← Real.log_exp (3 * Real.pi)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hph := log_ratio_le_six_phase hσ1_gt'
  exact ⟨σ₁, hσ1_gt', hσ1_lt3, by linarith⟩

/-- There exists a real `σ₀ > 1` where the twisted Davenport–Heilbronn series vanishes. -/
private lemma exists_twistedDH_real_zero : ∃ σ₀ : ℝ, 1 < σ₀ ∧ twistedDH (σ₀ : ℂ) = 0 := by
  obtain ⟨σ₁, hσ1_gt, hσ1_lt3, hph1⟩ := exists_phase_ge_pi_div_two
  let θ₀ : ℝ := Real.pi / 2 - Real.arctan kappa
  have hκ_pos : 0 < kappa := kappa_pos
  have hκ_lt1 : kappa < 1 := kappa_lt_one
  have harc_pos : 0 < Real.arctan kappa := Real.arctan_pos.mpr hκ_pos
  have harc_lt : Real.arctan kappa < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono hκ_lt1
  have hθ0_gt_half : 1 / 2 < θ₀ := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    simp only [θ₀]
    linarith
  have hθ0_lt_pi2 : θ₀ < Real.pi / 2 := by
    simp only [θ₀]
    linarith
  have hph3 : phase 3 ≤ θ₀ := phase_three_le_half.trans hθ0_gt_half.le
  have hcont : ContinuousOn phase (Set.Icc σ₁ 3) :=
    continuousOn_phase.mono fun x hx ↦ Set.mem_Ioi.mpr (hσ1_gt.trans_le hx.1)
  have hmem : θ₀ ∈ Set.Icc (phase 3) (phase σ₁) := ⟨hph3, hθ0_lt_pi2.le.trans hph1⟩
  obtain ⟨σ₀, hσ0_mem, hσ0_eq⟩ := intermediate_value_Icc' hσ1_lt3.le hcont hmem
  have hσ0_gt1 : 1 < σ₀ := hσ1_gt.trans_le hσ0_mem.1
  obtain ⟨R, hR⟩ := twistedDH_ofReal_eq hσ0_gt1
  refine ⟨σ₀, hσ0_gt1, ?_⟩
  rw [hR, hσ0_eq]
  have htrig : Real.cos θ₀ - kappa * Real.sin θ₀ = 0 := by
    simp only [θ₀, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan,
      Real.cos_arctan]
    ring
  rw [htrig, mul_zero, Complex.ofReal_zero]

end PhaseAndRealZero

section KroneckerApproxAndZeros

private lemma norm_pow_sub_pow_le {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : ℕ) :
    ‖u ^ k - v ^ k‖ ≤ k * ‖u - v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : u ^ (k + 1) - v ^ (k + 1) = u * (u ^ k - v ^ k) + (u - v) * v ^ k := by ring
    calc ‖u ^ (k + 1) - v ^ (k + 1)‖
        = ‖u * (u ^ k - v ^ k) + (u - v) * v ^ k‖ := by rw [hsplit]
      _ ≤ ‖u * (u ^ k - v ^ k)‖ + ‖(u - v) * v ^ k‖ := norm_add_le _ _
      _ = ‖u ^ k - v ^ k‖ + ‖u - v‖ := by
          rw [norm_mul, norm_mul, hu, one_mul, norm_pow, hv, one_pow, mul_one]
      _ ≤ k * ‖u - v‖ + ‖u - v‖ := add_le_add ih le_rfl
      _ = ((k + 1 : ℕ) : ℝ) * ‖u - v‖ := by push_cast; ring

private lemma norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) {u v : ι → ℂ}
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (hv : ∀ i ∈ s, ‖v i‖ = 1) :
    ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖u i - v i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hua : ‖u a‖ = 1 := hu a (Finset.mem_insert_self a s)
    have hvs : ‖∏ i ∈ s, v i‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    have hsplit : u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i =
        u a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) + (u a - v a) * ∏ i ∈ s, v i := by ring
    calc ‖u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i‖
        = ‖u a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) + (u a - v a) * ∏ i ∈ s, v i‖ := by rw [hsplit]
      _ ≤ ‖u a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)‖ + ‖(u a - v a) * ∏ i ∈ s, v i‖ :=
          norm_add_le _ _
      _ = ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ + ‖u a - v a‖ := by
          rw [norm_mul, norm_mul, hua, one_mul, hvs, mul_one]
      _ ≤ ∑ i ∈ s, ‖u i - v i‖ + ‖u a - v a‖ := add_le_add
          (ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))) le_rfl
      _ = ‖u a - v a‖ + ∑ i ∈ s, ‖u i - v i‖ := add_comm _ _

private lemma norm_natCast_cpow_sub_signTwist_le {M : ℕ} {t η : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ p ∈ Nat.primesBelow M, ‖(p : ℂ) ^ (-(t : ℂ) * I) - signTwist p‖ < η)
    {n : ℕ} (hn1 : 1 ≤ n) (hnM : n < M) :
    ‖(n : ℂ) ^ (-(t : ℂ) * I) - signTwist n‖ ≤ (M : ℝ) ^ 2 * η := by
  have hn0 : n ≠ 0 := by omega
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn0
  have hcpow_prod : (n : ℂ) ^ (-(t : ℂ) * I) =
      ∏ p ∈ n.primeFactors, ((p : ℂ) ^ (-(t : ℂ) * I)) ^ n.factorization p := by
    have hmul : ∀ m₁ m₂ : ℕ, ((m₁ * m₂ : ℕ) : ℂ) ^ (-(t : ℂ) * I) =
        (m₁ : ℂ) ^ (-(t : ℂ) * I) * (m₂ : ℂ) ^ (-(t : ℂ) * I) := fun m₁ m₂ ↦ by
      rw [Nat.cast_mul, Complex.natCast_mul_cpow]
    let φ : ℕ →* ℂ :=
      { toFun := fun m ↦ (m : ℂ) ^ (-(t : ℂ) * I)
        map_one' := by simp
        map_mul' := hmul }
    change φ n = ∏ p ∈ n.primeFactors, φ p ^ n.factorization p
    conv_lhs => rw [← hfac]
    rw [map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ map_pow φ p _
  have htwist_prod : signTwist n = ∏ p ∈ n.primeFactors, signTwist p ^ n.factorization p := by
    conv_lhs => rw [← hfac]
    rw [map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ map_pow signTwist p _
  have hnorm_p : ∀ p ∈ n.primeFactors, ‖(p : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Complex.norm_natCast_cpow_of_pos hpp.pos]
    simp
  rw [hcpow_prod, htwist_prod]
  have h1 : ‖∏ p ∈ n.primeFactors, ((p : ℂ) ^ (-(t : ℂ) * I)) ^ n.factorization p -
      ∏ p ∈ n.primeFactors, signTwist p ^ n.factorization p‖ ≤
      ∑ p ∈ n.primeFactors, ‖((p : ℂ) ^ (-(t : ℂ) * I)) ^ n.factorization p -
        signTwist p ^ n.factorization p‖ :=
    norm_prod_sub_prod_le_sum n.primeFactors
      (fun p hp ↦ by rw [norm_pow, hnorm_p p hp, one_pow])
      (fun p hp ↦ by
        rw [norm_pow, norm_signTwist_of_ne_zero (Nat.prime_of_mem_primeFactors hp).ne_zero,
          one_pow])
  have h2 : ∑ p ∈ n.primeFactors, ‖((p : ℂ) ^ (-(t : ℂ) * I)) ^ n.factorization p -
        signTwist p ^ n.factorization p‖ ≤
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * η := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have hp_mem : p ∈ Nat.primesBelow M :=
      Nat.mem_primesBelow.mpr ⟨by omega, hpp⟩
    calc ‖((p : ℂ) ^ (-(t : ℂ) * I)) ^ n.factorization p - signTwist p ^ n.factorization p‖
        ≤ (n.factorization p : ℝ) * ‖(p : ℂ) ^ (-(t : ℂ) * I) - signTwist p‖ :=
          norm_pow_sub_pow_le (hnorm_p p hp) (norm_signTwist_of_ne_zero hpp.ne_zero) _
      _ ≤ (n.factorization p : ℝ) * η :=
          mul_le_mul_of_nonneg_left (happrox p hp_mem).le (Nat.cast_nonneg _)
  have hsum_le : ∑ p ∈ n.primeFactors, n.factorization p ≤ M ^ 2 := by
    have hcard : n.primeFactors.card ≤ M := by
      have hsub : n.primeFactors ⊆ Finset.range M := by
        intro p hp
        rw [Finset.mem_range]
        have hp_le : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    have hterm_le : ∀ p ∈ n.primeFactors, n.factorization p ≤ M := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpow_le : p ^ n.factorization p ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have hlt : n.factorization p < p ^ n.factorization p :=
        Nat.lt_pow_self hpp.one_lt
      omega
    calc ∑ p ∈ n.primeFactors, n.factorization p
        ≤ ∑ _ ∈ n.primeFactors, M := Finset.sum_le_sum hterm_le
      _ = n.primeFactors.card * M := by simp
      _ ≤ M * M := Nat.mul_le_mul_right M hcard
      _ = M ^ 2 := by ring
  have h3 : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * η ≤ (M : ℝ) ^ 2 * η := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hη
    exact_mod_cast hsum_le
  exact h1.trans (h2.trans h3)

/-- There exist `σ₀ > 1`, radius `0 < r < (σ₀ - 1) / 2`, and `δ > 0` such that `twistedDH σ₀ = 0`
and `δ ≤ ‖twistedDH z‖` on `sphere (σ₀ : ℂ) r`. -/
private lemma exists_isolated_zero_sphere :
    ∃ σ₀ r δ : ℝ, 1 < σ₀ ∧ 0 < r ∧ r < (σ₀ - 1) / 2 ∧ 0 < δ ∧
      twistedDH (σ₀ : ℂ) = 0 ∧ ∀ z ∈ Metric.sphere (σ₀ : ℂ) r, δ ≤ ‖twistedDH z‖ := by
  obtain ⟨σ₀, hσ0_gt, hσ0_zero⟩ := exists_twistedDH_real_zero
  have hσ0_mem : (σ₀ : ℂ) ∈ {s : ℂ | 1 < s.re} := by simpa using hσ0_gt
  have h3_mem : (3 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  have han : AnalyticAt ℂ twistedDH (σ₀ : ℂ) := twistedDH_analyticOnNhd (σ₀ : ℂ) hσ0_mem
  have hne_ev : ∀ᶠ z in 𝓝[≠] (σ₀ : ℂ), twistedDH z ≠ 0 := by
    rcases han.eventually_eq_zero_or_eventually_ne_zero with heq0 | hne
    · exfalso
      have hconn : IsPreconnected {s : ℂ | 1 < s.re} :=
        (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected
      have hall := twistedDH_analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hconn hσ0_mem heq0
      exact twistedDH_three_ne_zero (hall h3_mem)
    · exact hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_ev
  obtain ⟨ε, hε_pos, hε⟩ := hne_ev
  set r : ℝ := min (ε / 2) ((σ₀ - 1) / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by linarith)
  have hr_lt_eps : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hr_lt_half : r < (σ₀ - 1) / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hsph_ne : ∀ z ∈ Metric.sphere (σ₀ : ℂ) r, twistedDH z ≠ 0 := by
    intro z hz
    have hdist : dist z (σ₀ : ℂ) = r := Metric.mem_sphere.mp hz
    have hne : z ≠ (σ₀ : ℂ) := by
      intro heq; rw [heq, dist_self] at hdist; linarith
    exact hε (by rw [hdist]; exact hr_lt_eps) hne
  have hsph_sub : Metric.sphere (σ₀ : ℂ) r ⊆ {s : ℂ | 1 < s.re} := by
    intro z hz
    have hre_diff : |(z - (σ₀ : ℂ)).re| ≤ ‖z - (σ₀ : ℂ)‖ := Complex.abs_re_le_norm _
    have hnorm : ‖z - (σ₀ : ℂ)‖ = r := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
    rw [hnorm, sub_re, ofReal_re] at hre_diff
    have := (abs_le.mp hre_diff).1
    change 1 < z.re
    linarith
  have hcont_sph : ContinuousOn (fun z ↦ ‖twistedDH z‖) (Metric.sphere (σ₀ : ℂ) r) :=
    (twistedDH_analyticOnNhd.continuousOn.mono hsph_sub).norm
  have hne_sph : (Metric.sphere (σ₀ : ℂ) r).Nonempty := by
    refine ⟨(σ₀ : ℂ) + (r : ℂ), ?_⟩
    simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_sphere (σ₀ : ℂ) r).exists_isMinOn hne_sph hcont_sph
  set δ : ℝ := ‖twistedDH z_min‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hsph_ne z_min hz_min)
  exact ⟨σ₀, r, δ, hσ0_gt, hr_pos, hr_lt_half, hδ_pos, hσ0_zero, fun z hz ↦ hmin hz⟩

/-- Uniform approximation of `twistedDH` on `closedBall σ₀ r` by vertical translates
`z ↦ davenportHeilbronn (z + t * I)` with arbitrarily large `t`. -/
private lemma exists_vertical_translate_approx {σ₀ r δ : ℝ} (hr : 0 < r)
    (hr_half : r < (σ₀ - 1) / 2) (hδ : 0 < δ) (T : ℝ) :
    ∃ t : ℝ, T + r < t ∧
      ∀ z ∈ Metric.closedBall (σ₀ : ℂ) r,
        ‖davenportHeilbronn (z + (t : ℂ) * I) - twistedDH z‖ < δ / 3 := by
  let σ_min : ℝ := (σ₀ + 1) / 2
  have hσ_min_gt1 : 1 < σ_min := by simp only [σ_min]; linarith
  have hz_re_ge : ∀ z ∈ Metric.closedBall (σ₀ : ℂ) r, σ_min ≤ z.re := by
    intro z hz
    have hnorm : ‖z - (σ₀ : ℂ)‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - (σ₀ : ℂ))).trans hnorm)).1
    simp only [sub_re, ofReal_re] at hre
    simp only [σ_min]
    linarith
  have hsum_rpow : Summable fun n : ℕ ↦ ((n : ℝ) ^ σ_min)⁻¹ :=
    Real.summable_nat_rpow_inv.mpr hσ_min_gt1
  have htail_lim : Tendsto (fun M : ℕ ↦ ∑' n : ℕ, (((n + M : ℕ) : ℝ) ^ σ_min)⁻¹) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n : ℕ ↦ ((n : ℝ) ^ σ_min)⁻¹)
  obtain ⟨M, hM2, hM_tail⟩ :=
    ((eventually_ge_atTop 2).and
      (htail_lim.eventually (gt_mem_nhds (by positivity : 0 < δ / 12)))).exists
  set η : ℝ := δ / (6 * (M : ℝ) ^ 3)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := by positivity
  obtain ⟨t, ht, happrox⟩ := Complex.exists_norm_natCast_cpow_neg_mul_I_sub_lt
    (S := Nat.primesBelow M) (fun p hp ↦ (Nat.mem_primesBelow.mp hp).2)
    (u := signTwist) (fun p hp ↦ norm_signTwist_of_ne_zero (Nat.mem_primesBelow.mp hp).2.ne_zero)
    (T + r) hη_pos
  refine ⟨t, ht, fun z hz ↦ ?_⟩
  have hz1 : 1 < z.re := hσ_min_gt1.trans_le (hz_re_ge z hz)
  have hzt1 : 1 < (z + (t : ℂ) * I).re := by simpa using hz1
  have hdiff_eq : davenportHeilbronn (z + (t : ℂ) * I) - twistedDH z =
      ∑' n : ℕ, LSeries.term (fun k ↦ seq k * ((k : ℂ) ^ (-(t : ℂ) * I) - signTwist k)) z n := by
    rw [davenportHeilbronn_eq_LSeries hzt1]
    unfold twistedDH LSeries
    have hsum_f : Summable fun n : ℕ ↦ LSeries.term seq (z + (t : ℂ) * I) n := by
      refine (summable_riemannZetaSummand hzt1).of_norm_bounded fun n ↦ ?_
      by_cases hn : n = 0
      · simp [hn, LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn, riemannZetaSummandHom, MonoidWithZeroHom.coe_mk,
          ZeroHom.coe_mk, cpow_neg, div_eq_mul_inv, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_seq_le_one n)
    have hsum_g : Summable fun n : ℕ ↦ LSeries.term (fun k ↦ seq k * signTwist k) z n :=
      summable_twistedDH_term hz1
    rw [← hsum_f.tsum_sub hsum_g]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hcpow_add : (n : ℂ) ^ (z + (t : ℂ) * I) = (n : ℂ) ^ z * (n : ℂ) ^ ((t : ℂ) * I) :=
        Complex.cpow_add z ((t : ℂ) * I) hn_ne
      have hcpow_inv : ((n : ℂ) ^ ((t : ℂ) * I))⁻¹ = (n : ℂ) ^ (-(t : ℂ) * I) := by
        rw [← Complex.cpow_neg, neg_mul]
      rw [hcpow_add, div_mul_eq_div_div, div_eq_mul_inv (seq n / (n : ℂ) ^ z), hcpow_inv]
      ring
  let d : ℕ → ℂ := fun n ↦
    LSeries.term (fun k ↦ seq k * ((k : ℂ) ^ (-(t : ℂ) * I) - signTwist k)) z n
  have hd_norm_le : ∀ n : ℕ, ‖d n‖ ≤ 2 * ((n : ℝ) ^ σ_min)⁻¹ := by
    intro n
    by_cases hn : n = 0
    · simp only [d, hn, LSeries.term_zero, norm_zero]
      positivity
    · simp only [d, LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hnum : ‖seq n * ((n : ℂ) ^ (-(t : ℂ) * I) - signTwist n)‖ ≤ 2 := by
        rw [norm_mul]
        have h1 : ‖seq n‖ ≤ 1 := norm_seq_le_one n
        have h2 : ‖(n : ℂ) ^ (-(t : ℂ) * I) - signTwist n‖ ≤ 2 := by
          have ha : ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
            rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]; simp
          calc ‖(n : ℂ) ^ (-(t : ℂ) * I) - signTwist n‖
              ≤ ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ + ‖signTwist n‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add ha.le (norm_signTwist_le_one n)
            _ = 2 := by norm_num
        nlinarith [norm_nonneg (seq n)]
      have hden : (n : ℝ) ^ σ_min ≤ (n : ℝ) ^ z.re :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
          (hz_re_ge z hz)
      have hpos : (0 : ℝ) < (n : ℝ) ^ σ_min :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
      rw [div_eq_mul_inv]
      exact mul_le_mul hnum (inv_anti₀ hpos hden) (by positivity) (by norm_num)
  have hsum_d : Summable d :=
    ((hsum_rpow.mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hd_norm_le).of_norm
  rw [hdiff_eq]
  change ‖∑' n : ℕ, d n‖ < δ / 3
  rw [← hsum_d.sum_add_tsum_nat_add M]
  have hhead : ‖∑ n ∈ Finset.range M, d n‖ ≤ δ / 6 := by
    calc ‖∑ n ∈ Finset.range M, d n‖
        ≤ ∑ n ∈ Finset.range M, ‖d n‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range M, (M : ℝ) ^ 2 * η := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnM : n < M := Finset.mem_range.mp hn
          by_cases hn0 : n = 0
          · simp only [d, hn0, LSeries.term_zero, norm_zero]
            positivity
          · simp only [d, LSeries.term_of_ne_zero hn0, norm_div, norm_mul,
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
            have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ z.re :=
              Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0) (by linarith)
            have h1 : ‖seq n‖ * ‖(n : ℂ) ^ (-(t : ℂ) * I) - signTwist n‖ / (n : ℝ) ^ z.re ≤
                ‖(n : ℂ) ^ (-(t : ℂ) * I) - signTwist n‖ := by
              calc ‖seq n‖ * ‖(n : ℂ) ^ (-(t : ℂ) * I) - signTwist n‖ / (n : ℝ) ^ z.re
                  ≤ 1 * ‖(n : ℂ) ^ (-(t : ℂ) * I) - signTwist n‖ / 1 :=
                    div_le_div₀ (by positivity)
                      (mul_le_mul_of_nonneg_right (norm_seq_le_one n) (norm_nonneg _))
                      zero_lt_one hge1
                _ = ‖(n : ℂ) ^ (-(t : ℂ) * I) - signTwist n‖ := by ring
            exact h1.trans (norm_natCast_cpow_sub_signTwist_le hη_pos.le happrox
              (Nat.one_le_iff_ne_zero.mpr hn0) hnM)
      _ = (M : ℝ) * ((M : ℝ) ^ 2 * η) := by simp
      _ = δ / 6 := by simp only [η]; field_simp [hM_pos.ne']
  have htail_norm : ‖∑' n : ℕ, d (n + M)‖ < δ / 6 := by
    have hsum_tail_norm : Summable fun n : ℕ ↦ ‖d (n + M)‖ :=
      hsum_d.norm.comp_injective (fun _ _ h ↦ by omega)
    have hsum_tail_dom : Summable fun n : ℕ ↦ 2 * (((n + M : ℕ) : ℝ) ^ σ_min)⁻¹ :=
      (hsum_rpow.comp_injective (fun _ _ h ↦ by omega)).mul_left 2
    calc ‖∑' n : ℕ, d (n + M)‖
        ≤ ∑' n : ℕ, ‖d (n + M)‖ := norm_tsum_le_tsum_norm hsum_tail_norm
      _ ≤ ∑' n : ℕ, 2 * (((n + M : ℕ) : ℝ) ^ σ_min)⁻¹ :=
          hsum_tail_norm.tsum_le_tsum (fun n ↦ hd_norm_le (n + M)) hsum_tail_dom
      _ = 2 * ∑' n : ℕ, (((n + M : ℕ) : ℝ) ^ σ_min)⁻¹ := tsum_mul_left
      _ < 2 * (δ / 12) := by linarith
      _ = δ / 6 := by ring
  calc ‖∑ n ∈ Finset.range M, d n + ∑' n : ℕ, d (n + M)‖
      ≤ ‖∑ n ∈ Finset.range M, d n‖ + ‖∑' n : ℕ, d (n + M)‖ := norm_add_le _ _
    _ < δ / 6 + δ / 6 := add_lt_add_of_le_of_lt hhead htail_norm
    _ = δ / 3 := by ring

end KroneckerApproxAndZeros

end DavenportHeilbronn

/-- **Davenport–Heilbronn off-line zeros theorem** (uncompleted form): for every height `T : ℝ`,
the Davenport–Heilbronn function `davenportHeilbronn` has a zero `s` with `1 < s.re` and
`T < s.im`. -/
theorem exists_davenportHeilbronn_zero_one_lt_re (T : ℝ) :
    ∃ s : ℂ, 1 < s.re ∧ T < s.im ∧ davenportHeilbronn s = 0 := by
  obtain ⟨σ₀, r, δ, _, hr, hr_half, hδ, hzero, hsph⟩ :=
    DavenportHeilbronn.exists_isolated_zero_sphere
  obtain ⟨t, ht, happrox⟩ :=
    DavenportHeilbronn.exists_vertical_translate_approx hr hr_half hδ T
  let h : ℂ → ℂ := fun z ↦ davenportHeilbronn (z + (t : ℂ) * I)
  have hdiff : DifferentiableOn ℂ h (Metric.closedBall (σ₀ : ℂ) r) :=
    (differentiable_davenportHeilbronn.comp (differentiable_id.add (differentiable_const _)))
      |>.differentiableOn
  have hcenter : ‖h (σ₀ : ℂ)‖ < δ / 2 := by
    have h1 := happrox (σ₀ : ℂ) (Metric.mem_closedBall_self hr.le)
    rw [hzero, sub_zero] at h1
    linarith
  have hsphere : ∀ z ∈ Metric.sphere (σ₀ : ℂ) r, δ / 2 ≤ ‖h z‖ := by
    intro z hz
    have h1 := happrox z (Metric.sphere_subset_closedBall hz)
    have h2 := hsph z hz
    have htri :
        ‖DavenportHeilbronn.twistedDH z‖ ≤
          ‖h z‖ + ‖h z - DavenportHeilbronn.twistedDH z‖ := by
      have : DavenportHeilbronn.twistedDH z = h z - (h z - DavenportHeilbronn.twistedDH z) := by
        ring
      calc ‖DavenportHeilbronn.twistedDH z‖
          = ‖h z - (h z - DavenportHeilbronn.twistedDH z)‖ := by conv_lhs => rw [this]
        _ ≤ ‖h z‖ + ‖h z - DavenportHeilbronn.twistedDH z‖ := norm_sub_le _ _
    linarith
  obtain ⟨z, hz_ball, hzf⟩ :=
    DavenportHeilbronn.exists_eq_zero_in_ball_of_norm_lt_sphere hr (by positivity) hdiff
      hcenter hsphere
  refine ⟨z + (t : ℂ) * I, ?_, ?_, hzf⟩
  · have hnorm : ‖z - (σ₀ : ℂ)‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz_ball
    have hre := (abs_lt.mp ((Complex.abs_re_le_norm (z - (σ₀ : ℂ))).trans_lt hnorm)).1
    simp only [sub_re, ofReal_re] at hre
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    linarith
  · have hnorm : ‖z - (σ₀ : ℂ)‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz_ball
    have him := (abs_lt.mp ((Complex.abs_im_le_norm (z - (σ₀ : ℂ))).trans_lt hnorm)).1
    simp only [sub_im, ofReal_im, sub_zero] at him
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith

/-- **Davenport–Heilbronn off-line zeros theorem** (completed form): for every height `T : ℝ`,
the completed entire function `completedDavenportHeilbronn` (which satisfies
`Λ_DH(1 - s) = Λ_DH(s)` and `Λ_DH(conj s) = conj (Λ_DH s)`) has a zero `s` with `1 < s.re` and
`T < s.im`. -/
theorem exists_completedDavenportHeilbronn_zero_one_lt_re (T : ℝ) :
    ∃ s : ℂ, 1 < s.re ∧ T < s.im ∧ completedDavenportHeilbronn s = 0 := by
  obtain ⟨s, hre, him, h0⟩ := exists_davenportHeilbronn_zero_one_lt_re T
  refine ⟨s, hre, him, ?_⟩
  rw [completedDavenportHeilbronn_eq_mul_davenportHeilbronn (by linarith), h0, mul_zero]

/-- `completedDavenportHeilbronn` has infinitely many zeros in the half-plane `1 < s.re`. -/
theorem infinite_completedDavenportHeilbronn_zeros_one_lt_re :
    {s : ℂ | 1 < s.re ∧ completedDavenportHeilbronn s = 0}.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := (hfin.image Complex.im).bddAbove
  obtain ⟨s, hre, him, h0⟩ := exists_completedDavenportHeilbronn_zero_one_lt_re M
  have hle : s.im ≤ M := hM ⟨s, ⟨hre, h0⟩, rfl⟩
  linarith

/-- By the functional equation `Λ_DH(1 - s) = Λ_DH(s)`, `completedDavenportHeilbronn` also has
infinitely many zeros in the half-plane `s.re < 0`. -/
theorem infinite_completedDavenportHeilbronn_zeros_re_lt_zero :
    {s : ℂ | s.re < 0 ∧ completedDavenportHeilbronn s = 0}.Infinite := by
  have hinj : Function.Injective (fun s : ℂ ↦ 1 - s) := fun a b h ↦ by
    linear_combination -h
  have hsub : (fun s : ℂ ↦ 1 - s) '' {s : ℂ | 1 < s.re ∧ completedDavenportHeilbronn s = 0} ⊆
      {s : ℂ | s.re < 0 ∧ completedDavenportHeilbronn s = 0} := by
    rintro _ ⟨s, ⟨hre, h0⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [sub_re, one_re]; linarith
    · rw [completedDavenportHeilbronn_one_sub, h0]
  exact (infinite_completedDavenportHeilbronn_zeros_one_lt_re.image hinj.injOn).mono hsub
