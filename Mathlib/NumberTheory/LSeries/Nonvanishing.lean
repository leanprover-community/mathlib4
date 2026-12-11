/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, David Loeffler, Terence Tao, Haruto Chan
-/
module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The L-function of a Dirichlet character does not vanish on Re(s) ≥ 1

The main result in this file is `DirichletCharacter.LFunction_ne_zero_of_one_le_re`:
if `χ` is a Dirichlet character, `s ∈ ℂ` with `1 ≤ s.re`, and either `χ` is nontrivial or `s ≠ 1`,
then the L-function of `χ` does not vanish at `s`.

As a consequence, we have the corresponding statement for the Riemann ζ function:
`riemannZeta_ne_zero_of_one_le_re` (which does not require `s ≠ 1`, since the junk value at `s = 1`
happens to be non-zero).

These results are prerequisites for the **Prime Number Theorem** and
**Dirichlet's Theorem** on primes in arithmetic progressions.

Using the functional equation, these results are extended to the left half-plane in
`LFunction_eq_zero_iff_of_re_nonpos` and `riemannZeta_eq_zero_iff_of_re_nonpos`, excluding negative
integers and negative even integers respectively. Using the alternating Dirichlet eta series, we
also prove that `(ζ x).re < 0` (hence `ζ x ≠ 0`) for real `0 < x < 1`, yielding the complete
real-axis characterization `riemannZeta_eq_zero_iff_of_real`.

As a byproduct of the above analysis, non-vanishing theorems for the root number or Gauss sum
associated to a Dirichlet L-function are also provided.

## Outline of proofs

We split into two cases: first, the special case of (non-trivial) quadratic characters at `s = 1`;
then the remaining case when either `s ≠ 1` or `χ ^ 2 ≠ 1`.

The first case is handled using a positivity argument applied to the series `L χ s * ζ s`: we show
that this function has non-negative Dirichlet coefficients, is strictly positive for `s ≫ 0`, but
vanishes at `s = -2`, so it must have a pole somewhere in between.

The second case is dealt with using the product
`L(χ^0, 1 + x)^3 L(χ, 1 + x + I * y)^4 L(χ^2, 1 + x + 2 * I * y)`, which
we show has absolute value `≥ 1` for all positive `x` and real `y`; if `L(χ, 1 + I * y) = 0` then
this product would have to tend to 0 as `x → 0`, which is a contradiction.
-/

@[expose] public section

/- NB: Many lemmas (and some defs) in this file are private, since they concern properties of
hypothetical objects which we eventually deduce cannot exist. We have only made public the lemmas
whose hypotheses do not turn out to be contradictory.
-/

open Complex Asymptotics Filter
open ArithmeticFunction hiding log

open scoped Topology

-- We use the ordering on `ℂ` given by comparing real parts for fixed imaginary part
open scoped ComplexOrder

variable {N : ℕ}

namespace DirichletCharacter

section quadratic

/-!
### Convolution of a Dirichlet character with ζ

We define `DirichletCharacter.zetaMul χ` to be the arithmetic function obtained by
taking the product (as arithmetic functions = Dirichlet convolution) of the
arithmetic function `ζ` with `χ`.

We then show that for a quadratic character `χ`, this arithmetic function is multiplicative
and takes nonnegative real values.
-/

/-- The complex-valued arithmetic function that is the convolution of the constant
function `1` with `χ`. -/
noncomputable def zetaMul (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  .zeta * toArithmeticFunction (χ ·)

/-- The arithmetic function `zetaMul χ` is multiplicative. -/
lemma isMultiplicative_zetaMul (χ : DirichletCharacter ℂ N) : χ.zetaMul.IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul <| isMultiplicative_toArithmeticFunction χ

lemma LSeriesSummable_zetaMul (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable χ.zetaMul s := by
  refine ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_zeta_iff.mpr hs) <|
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn ↦ ?_) hs
  simpa only [toArithmeticFunction, coe_mk, hn, ↓reduceIte]
  using norm_le_one χ _

set_option backward.isDefEq.respectTransparency.types false in
lemma zetaMul_prime_pow_nonneg {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    0 ≤ zetaMul χ (p ^ k) := by
  simp only [zetaMul, toArithmeticFunction, coe_zeta_mul_apply, coe_mk,
    Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq, false_and, ↓reduceIte,
    Nat.cast_pow, map_pow]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [h, le_refl, pow_nonneg]
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [h, one_pow, zero_le_one]
  · simp only [h, neg_one_geom_sum]
    split_ifs
    exacts [le_rfl, zero_le_one]

/-- `zetaMul χ` takes nonnegative real values when `χ` is a quadratic character. -/
lemma zetaMul_nonneg {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (n : ℕ) :
    0 ≤ zetaMul χ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [ArithmeticFunction.map_zero, le_refl]
  · simpa only [χ.isMultiplicative_zetaMul.multiplicative_factorization _ hn] using!
      Finset.prod_nonneg
        fun p hp ↦ zetaMul_prime_pow_nonneg hχ (Nat.prime_of_mem_primeFactors hp) _

/-
### "Bad" Dirichlet characters

Our goal is to show that `L(χ, 1) ≠ 0` when `χ` is a (nontrivial) quadratic Dirichlet character.
To do that, we package the contradictory properties in a (private) structure
`DirichletCharacter.BadChar` and derive further statements eventually leading to a contradiction.

This entire section is private.
-/

/-- The object we're trying to show doesn't exist: A nontrivial quadratic Dirichlet character
whose L-function vanishes at `s = 1`. -/
private structure BadChar (N : ℕ) [NeZero N] where
  /-- The character we want to show cannot exist. -/
  χ : DirichletCharacter ℂ N
  χ_ne : χ ≠ 1
  χ_sq : χ ^ 2 = 1
  hχ : χ.LFunction 1 = 0

variable [NeZero N]

namespace BadChar

/-- The product of the Riemann zeta function with the L-function of `B.χ`.
We will show that `B.F (-2) = 0` but also that `B.F (-2)` must be positive,
giving the desired contradiction. -/
private noncomputable
def F (B : BadChar N) : ℂ → ℂ :=
  Function.update (fun s : ℂ ↦ riemannZeta s * LFunction B.χ s) 1 (deriv (LFunction B.χ) 1)

private lemma F_differentiableAt_of_ne (B : BadChar N) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ B.F s := by
  apply DifferentiableAt.congr_of_eventuallyEq
  · exact (differentiableAt_riemannZeta hs).mul <| differentiableAt_LFunction B.χ s (.inl hs)
  · filter_upwards [eventually_ne_nhds hs] with t ht using Function.update_of_ne ht ..

/-- `B.F` agrees with the L-series of `zetaMul χ` on `1 < s.re`. -/
private lemma F_eq_LSeries (B : BadChar N) {s : ℂ} (hs : 1 < s.re) :
    B.F s = LSeries B.χ.zetaMul s := by
  rw [F, zetaMul, ← coe_mul, LSeries_convolution']
  · have hs' : s ≠ 1 := fun h ↦ by simp only [h, one_re, lt_self_iff_false] at hs
    simp only [ne_eq, hs', not_false_eq_true, Function.update_of_ne, B.χ.LFunction_eq_LSeries hs]
    congr 1
    · simp_rw [← LSeries_zeta_eq_riemannZeta hs, ← natCoe_apply]
    · exact LSeries_congr B.χ.apply_eq_toArithmeticFunction_apply s
  -- summability side goals from `LSeries_convolution'`
  · exact LSeriesSummable_zeta_iff.mpr hs
  · exact (LSeriesSummable_congr _ fun h ↦ (B.χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
      ZMod.LSeriesSummable_of_one_lt_re B.χ hs

/-- If `χ` is a bad character, then `F` is an entire function. -/
private lemma F_differentiable (B : BadChar N) : Differentiable ℂ B.F := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact B.F_differentiableAt_of_ne hs
  -- now need to deal with `s = 1`
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact B.F_differentiableAt_of_ne ht
  -- now reduced to showing *continuity* at s = 1
  let G := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
  let H := Function.update (fun s ↦ (B.χ.LFunction s - B.χ.LFunction 1) / (s - 1)) 1
    (deriv B.χ.LFunction 1)
  have : B.F = G * H := by
    ext1 t
    rcases eq_or_ne t 1 with rfl | ht
    · simp only [F, G, H, Pi.mul_apply, one_mul, Function.update_self]
    · simp only [F, G, H, Function.update_of_ne ht, mul_comm _ (riemannZeta _), B.hχ, sub_zero,
      Pi.mul_apply, mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr ht)]
  rw [this]
  apply ContinuousAt.mul
  · simpa only [G, continuousAt_update_same] using riemannZeta_residue_one
  · exact (B.χ.differentiableAt_LFunction 1 (.inr B.χ_ne)).hasDerivAt.continuousAt_div

/-- The trivial zero at `s = -2` of the zeta function gives that `F (-2) = 0`.
This is used later to obtain a contradiction. -/
private lemma F_neg_two (B : BadChar N) : B.F (-2 : ℝ) = 0 := by
  have := riemannZeta_neg_two_mul_nat_add_one 0
  rw [Nat.cast_zero, zero_add, mul_one] at this
  rw [F, ofReal_neg, ofReal_ofNat, Function.update_of_ne (mod_cast (by lia : (-2 : ℤ) ≠ 1)),
    this, zero_mul]

end BadChar

/-- If `χ` is a nontrivial quadratic Dirichlet character, then `L(χ, 1) ≠ 0`. This is private
since it is later superseded by `LFunction_apply_one_ne_zero`. -/
private theorem LFunction_apply_one_ne_zero_of_quadratic {χ : DirichletCharacter ℂ N}
    (hχ : χ ^ 2 = 1) (χ_ne : χ ≠ 1) :
    χ.LFunction 1 ≠ 0 := by
  intro hL
  -- construct a "bad character" and put together a contradiction.
  let B : BadChar N := { χ := χ, χ_sq := hχ, hχ := hL, χ_ne := χ_ne }
  refine B.F_neg_two.not_gt ?_
  refine ArithmeticFunction.LSeries_positive_of_differentiable_of_eqOn (zetaMul_nonneg hχ)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one) B.F_differentiable ?_
    (fun _ ↦ B.F_eq_LSeries) _
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun _ a ↦ χ.LSeriesSummable_zetaMul a

end quadratic

section nonvanishing

variable (χ : DirichletCharacter ℂ N)

-- This is the key positivity lemma that is used to show that the L-function
-- of a Dirichlet character `χ` does not vanish for `s.re ≥ 1` (unless `χ^2 = 1` and `s = 1`).
private lemma re_log_comb_nonneg' {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
      0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

-- This is the version of the technical positivity lemma for logarithms of Euler factors.
private lemma re_log_comb_nonneg {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 < x) (y : ℝ) :
    0 ≤ 3 * (-log (1 - (1 : DirichletCharacter ℂ N) n * n ^ (-x : ℂ))).re +
          4 * (-log (1 - χ n * n ^ (-(x + I * y)))).re +
          (-log (1 - (χ n ^ 2) * n ^ (-(x + 2 * I * y)))).re := by
  by_cases hn' : IsUnit (n : ZMod N)
  · have hn : (n : ℝ) ^ (-x) < 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_lt_one_iff₀]
      exact .inr <| Real.one_lt_rpow (mod_cast one_lt_two.trans_le hn) <| zero_lt_one.trans hx
    have hz : ‖χ n * (n : ℂ) ^ (-(I * y))‖ = 1 := by
      rw [norm_mul, ← hn'.unit_spec, DirichletCharacter.unit_norm_eq_one χ hn'.unit,
        ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (mod_cast by lia)]
      simp only [neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
        neg_zero, Real.rpow_zero, one_mul]
    rw [MulChar.one_apply hn', one_mul]
    convert re_log_comb_nonneg' (by positivity) hn hz using 6
    · simp only [ofReal_cpow n.cast_nonneg (-x), ofReal_natCast, ofReal_neg]
    · congr 2
      rw [neg_add, cpow_add _ _ <| mod_cast by lia, ← ofReal_neg, ofReal_cpow n.cast_nonneg (-x),
        ofReal_natCast, mul_left_comm]
    · rw [neg_add, cpow_add _ _ <| mod_cast by lia, ← ofReal_neg, ofReal_cpow n.cast_nonneg (-x),
        ofReal_natCast, show -(2 * I * y) = (2 : ℕ) * -(I * y) by ring, cpow_nat_mul, mul_pow,
        mul_left_comm]
  · simp only [MulChar.map_nonunit _ hn', zero_mul, sub_zero, log_one, neg_zero, zero_re, mul_zero,
      neg_add_rev, add_zero, pow_two, le_refl]

/-- The logarithms of the Euler factors of a Dirichlet L-series form a summable sequence. -/
lemma summable_neg_log_one_sub_mul_prime_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes ↦ -log (1 - χ p * (p : ℂ) ^ (-s)) := by
  have (p : Nat.Primes) : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s).re := by
    simpa only [norm_mul, norm_natCast_cpow_of_re_ne_zero _ <| re_neg_ne_zero_of_one_lt_re hs]
      using mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  refine (Nat.Primes.summable_rpow.mpr ?_).of_nonneg_of_le (fun _ ↦ norm_nonneg _) this
    |>.of_norm.clog_one_sub.neg
  simp only [neg_re, neg_lt_neg_iff, hs]

private lemma one_lt_re_one_add {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 < (1 + x : ℂ).re ∧ 1 < (1 + x + I * y).re ∧ 1 < (1 + x + 2 * I * y).re := by
  simp only [add_re, one_re, ofReal_re, lt_add_iff_pos_right, hx, mul_re, I_re, zero_mul, I_im,
    ofReal_im, mul_zero, sub_self, add_zero, re_ofNat, im_ofNat, mul_one, mul_im, and_self]

open scoped LSeries.notation in
/-- For positive `x` and nonzero `y` and a Dirichlet character `χ` we have
`|L(χ^0, 1 + x)^3 * L(χ, 1 + x + I * y)^4 * L(χ^2, 1 + x + 2 * I * y)| ≥ 1`. -/
lemma norm_LSeries_product_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖L ↗(1 : DirichletCharacter ℂ N) (1 + x) ^ 3 * L ↗χ (1 + x + I * y) ^ 4 *
      L ↗(χ ^ 2 :) (1 + x + 2 * I * y)‖ ≥ 1 := by
  have ⟨h₀, h₁, h₂⟩ := one_lt_re_one_add hx y
  have H₀ := summable_neg_log_one_sub_mul_prime_cpow (N := N) 1 h₀
  have H₁ := summable_neg_log_one_sub_mul_prime_cpow χ h₁
  have H₂ := summable_neg_log_one_sub_mul_prime_cpow (χ ^ 2) h₂
  have hsum₀ := (hasSum_re H₀.hasSum).summable.mul_left 3
  have hsum₁ := (hasSum_re H₁.hasSum).summable.mul_left 4
  have hsum₂ := (hasSum_re H₂.hasSum).summable
  rw [← LSeries_eulerProduct_exp_log _ h₀, ← LSeries_eulerProduct_exp_log χ h₁,
    ← LSeries_eulerProduct_exp_log _ h₂]
  simp only [← exp_natCast_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re, mul_re,
    re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
  rw [re_tsum H₀, re_tsum H₁, re_tsum H₂, ← tsum_mul_left, ← tsum_mul_left,
    ← hsum₀.tsum_add hsum₁, ← (hsum₀.add hsum₁).tsum_add hsum₂]
  simpa only [neg_add_rev, neg_re, mul_neg, χ.pow_apply' two_ne_zero, ge_iff_le, add_re, one_re,
    ofReal_re, ofReal_add, ofReal_one] using
      tsum_nonneg fun (p : Nat.Primes) ↦ χ.re_log_comb_nonneg p.prop.two_le h₀ y

variable [NeZero N]

/-- A variant of `DirichletCharacter.norm_LSeries_product_ge_one` in terms of the L-functions. -/
lemma norm_LFunction_product_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖LFunctionTrivChar N (1 + x) ^ 3 * LFunction χ (1 + x + I * y) ^ 4 *
      LFunction (χ ^ 2) (1 + x + 2 * I * y)‖ ≥ 1 := by
  have ⟨h₀, h₁, h₂⟩ := one_lt_re_one_add hx y
  rw [LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries 1 h₀,
    χ.LFunction_eq_LSeries h₁, (χ ^ 2).LFunction_eq_LSeries h₂]
  exact norm_LSeries_product_ge_one χ hx y

lemma LFunctionTrivChar_isBigO_near_one_horizontal :
    (fun x : ℝ ↦ LFunctionTrivChar N (1 + x)) =O[𝓝[>] 0] fun x ↦ (1 : ℂ) / x := by
  have : (fun w : ℂ ↦ LFunctionTrivChar N (1 + w)) =O[𝓝[≠] 0] (1 / ·) := by
    have H : Tendsto (fun w ↦ w * LFunctionTrivChar N (1 + w)) (𝓝[≠] 0)
        (𝓝 <| ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹)) := by
      convert (LFunctionTrivChar_residue_one (N := N)).comp (f := fun w ↦ 1 + w) ?_ using 1
      · simp only [Function.comp_def, add_sub_cancel_left]
      · simpa only [tendsto_iff_comap, Homeomorph.coe_addLeft, add_zero, map_le_iff_le_comap] using
          ((Homeomorph.addLeft (1 : ℂ)).map_punctured_nhds_eq 0).le
    exact (isBigO_mul_iff_isBigO_div eventually_mem_nhdsWithin).mp <| H.isBigO_one ℂ
  exact (isBigO_comp_ofReal_nhds_ne this).mono <| nhdsGT_le_nhdsNE 0

omit [NeZero N] in
private lemma one_add_I_mul_ne_one_or {y : ℝ} (hy : y ≠ 0 ∨ χ ≠ 1) :
    1 + I * y ≠ 1 ∨ χ ≠ 1 := by
  simpa only [ne_eq, add_eq_left, _root_.mul_eq_zero, I_ne_zero, ofReal_eq_zero, false_or]
    using hy

lemma LFunction_isBigO_horizontal {y : ℝ} (hy : y ≠ 0 ∨ χ ≠ 1) :
    (fun x : ℝ ↦ LFunction χ (1 + x + I * y)) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) := by
  refine IsBigO.mono ?_ nhdsWithin_le_nhds
  simp_rw [add_comm (1 : ℂ), add_assoc]
  have := (χ.differentiableAt_LFunction _ <| one_add_I_mul_ne_one_or χ hy).continuousAt
  rw [← zero_add (1 + _)] at this
  exact this.comp (f := fun x : ℝ ↦ x + (1 + I * y)) (x := 0) (by fun_prop) |>.tendsto.isBigO_one ℂ

private lemma LFunction_isBigO_horizontal_of_eq_zero {y : ℝ} (hy : y ≠ 0 ∨ χ ≠ 1)
    (h : LFunction χ (1 + I * y) = 0) :
    (fun x : ℝ ↦ LFunction χ (1 + x + I * y)) =O[𝓝[>] 0] fun x : ℝ ↦ (x : ℂ) := by
  simp_rw [add_comm (1 : ℂ), add_assoc]
  have := (χ.differentiableAt_LFunction _ <| one_add_I_mul_ne_one_or χ hy).hasDerivAt
  rw [← zero_add (1 + _)] at this
  simpa only [zero_add, h, sub_zero]
    using (Complex.isBigO_comp_ofReal_nhds
      (this.comp_add_const 0 _).differentiableAt.isBigO_sub) |>.mono nhdsWithin_le_nhds

-- intermediate statement, special case of the next theorem
private lemma LFunction_ne_zero_of_not_quadratic_or_ne_one {t : ℝ} (h : χ ^ 2 ≠ 1 ∨ t ≠ 0) :
    LFunction χ (1 + I * t) ≠ 0 := by
  intro Hz
  have hz₁ : t ≠ 0 ∨ χ ≠ 1 := by
    refine h.symm.imp_right (fun h H ↦ ?_)
    simp only [H, one_pow, ne_eq, not_true_eq_false] at h
  have hz₂ : 2 * t ≠ 0 ∨ χ ^ 2 ≠ 1 :=
    h.symm.imp_left <| mul_ne_zero two_ne_zero
  have help (x : ℝ) : ((1 / x) ^ 3 * x ^ 4 * 1 : ℂ) = x := by
    rcases eq_or_ne x 0 with rfl | h
    · rw [ofReal_zero, zero_pow (by lia), mul_zero, mul_one]
    · rw [one_div, inv_pow, pow_succ _ 3, ← mul_assoc,
        inv_mul_cancel₀ <| pow_ne_zero 3 (ofReal_ne_zero.mpr h), one_mul, mul_one]
  -- put together the various `IsBigO` statements and `norm_LFunction_product_ge_one`
  -- to derive a contradiction
  have H₀ : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0]
      fun x ↦ LFunctionTrivChar N (1 + x) ^ 3 * LFunction χ (1 + x + I * t) ^ 4 *
                   LFunction (χ ^ 2) (1 + x + 2 * I * t) :=
    IsBigO.of_bound' <| eventually_nhdsWithin_of_forall
      fun _ hx ↦ (norm_one (α := ℝ)).symm ▸ (χ.norm_LFunction_product_ge_one hx t).le
  have H := (LFunctionTrivChar_isBigO_near_one_horizontal (N := N)).pow 3 |>.mul <|
    (χ.LFunction_isBigO_horizontal_of_eq_zero hz₁ Hz).pow 4 |>.mul <|
    LFunction_isBigO_horizontal _ hz₂
  simp only [ofReal_mul, ofReal_ofNat, mul_left_comm I, ← mul_assoc, help] at H
  -- go via absolute value to translate into a statement over `ℝ`
  replace H := (H₀.trans H).norm_right
  simp only [norm_real] at H
  exact isLittleO_irrefl (.of_forall (fun _ ↦ one_ne_zero)) <|
    H.of_norm_right.trans_isLittleO <| isLittleO_id_one.mono nhdsWithin_le_nhds

/-- If `χ` is a Dirichlet character, then `L(χ, s)` does not vanish when `s.re = 1`
except when `χ` is trivial and `s = 1` (then `L(χ, s)` has a simple pole at `s = 1`). -/
theorem LFunction_ne_zero_of_re_eq_one {s : ℂ} (hs : s.re = 1) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    LFunction χ s ≠ 0 := by
  by_cases h : χ ^ 2 = 1 ∧ s = 1
  · exact h.2 ▸ LFunction_apply_one_ne_zero_of_quadratic h.1 <| hχs.neg_resolve_right h.2
  · have hs' : s = 1 + I * s.im := by
      conv_lhs => rw [← re_add_im s, hs, ofReal_one, mul_comm]
    rw [not_and_or, ← ne_eq, ← ne_eq, hs', add_ne_left] at h
    replace h : χ ^ 2 ≠ 1 ∨ s.im ≠ 0 :=
      h.imp_right (fun H ↦ by exact_mod_cast right_ne_zero_of_mul H)
    exact hs'.symm ▸ χ.LFunction_ne_zero_of_not_quadratic_or_ne_one h

/-- If `χ` is a Dirichlet character, then `L(χ, s)` does not vanish for `s.re ≥ 1`
except when `χ` is trivial and `s = 1` (then `L(χ, s)` has a simple pole at `s = 1`). -/
theorem LFunction_ne_zero_of_one_le_re ⦃s : ℂ⦄ (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) :
    LFunction χ s ≠ 0 :=
  hs.eq_or_lt.casesOn (fun hs ↦ LFunction_ne_zero_of_re_eq_one χ hs.symm hχs)
    fun hs ↦ LFunction_eq_LSeries χ hs ▸ LSeries_ne_zero_of_one_lt_re χ hs

-- Interesting special case:
variable {χ} in
/-- The L-function of a nontrivial Dirichlet character does not vanish at `s = 1`. -/
theorem LFunction_apply_one_ne_zero (hχ : χ ≠ 1) : LFunction χ 1 ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ (.inl hχ) <| one_re ▸ le_rfl

/-- The Riemann Zeta Function does not vanish on the closed half-plane `re s ≥ 1`.
(Note that the value at `s = 1` is a junk value, which happens to be nonzero.) -/
lemma _root_.riemannZeta_ne_zero_of_one_le_re ⦃s : ℂ⦄ (hs : 1 ≤ s.re) :
    riemannZeta s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs₀
  · exact riemannZeta_one_ne_zero
  · exact LFunction_modOne_eq (χ := 1) ▸ LFunction_ne_zero_of_one_le_re _ (.inr hs₀) hs

/-- The completed `L`-function of a Dirichlet character does not vanish for `1 ≤ re s`,
except when `χ` is trivial and `s = 1`. -/
theorem completedLFunction_ne_zero_of_one_le_re ⦃s : ℂ⦄ (hχs : χ ≠ 1 ∨ s ≠ 1)
    (hs : 1 ≤ s.re) : completedLFunction χ s ≠ 0 :=
  fun _ ↦ LFunction_ne_zero_of_one_le_re χ hχs hs
    (by grind [zero_re, LFunction_eq_completed_div_gammaFactor])

variable {χ}

/-- The root numbers of a primitive Dirichlet character and of its inverse multiply to `1`.
-/
theorem rootNumber_mul_rootNumber_inv (hχ : χ.IsPrimitive) :
    rootNumber χ * rootNumber χ⁻¹ = 1 := by
  have : completedLFunction χ 2 ≠ 0 :=
    completedLFunction_ne_zero_of_one_le_re χ (by grind) (by simp)
  have : completedLFunction χ 2
      = (N : ℂ) ^ (-(3 / 2 : ℂ)) * rootNumber χ * completedLFunction χ⁻¹ (-1) := by
    convert hχ.completedLFunction_one_sub (-1) <;> norm_num
  have : completedLFunction χ⁻¹ (-1)
      = (N : ℂ) ^ (3 / 2 : ℂ) * rootNumber χ⁻¹ * completedLFunction χ 2 := by
    convert hχ.inv.completedLFunction_one_sub 2 <;> norm_num
  grind [cpow_neg]

theorem rootNumber_ne_zero (hχ : χ.IsPrimitive) : rootNumber χ ≠ 0 := by
  grind [rootNumber_mul_rootNumber_inv]

theorem norm_gaussSum_inv (ψ : AddChar (ZMod N) ℂ) : ‖gaussSum χ⁻¹ ψ‖ = ‖gaussSum χ ψ‖ := by
  simp [gaussSum_inv_eq_conj]

/-- **The root number of a primitive Dirichlet character has absolute value one.** -/
theorem norm_rootNumber (hχ : χ.IsPrimitive) : ‖rootNumber χ‖ = 1 := by
  have : ‖rootNumber χ‖ = ‖rootNumber χ⁻¹‖ := by simp [rootNumber, -pow_ite, χ.norm_gaussSum_inv]
  have : ‖rootNumber χ‖ * ‖rootNumber χ⁻¹‖ = 1 := by
    simp [← norm_mul, rootNumber_mul_rootNumber_inv hχ]
  nlinarith [norm_nonneg (rootNumber χ)]

/-- **The Gauss sum of a primitive Dirichlet character has absolute value `√N`.** -/
theorem norm_gaussSum_stdAddChar (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = .sqrt N := by
  suffices ‖gaussSum χ ZMod.stdAddChar‖ / .sqrt N = ‖rootNumber χ‖ by grind [norm_rootNumber]
  simp [rootNumber, -pow_ite, norm_natCast_cpow_of_pos, NeZero.pos, Real.sqrt_eq_rpow]

/-- **The zeros of a primitive Dirichlet `L`-function in the closed left half-plane `re s ≤ 0`
are exactly those of its archimedean Gamma factor**, with the sole exception
of `s = 0` for the trivial character. -/
theorem LFunction_eq_zero_iff_of_re_nonpos (hχ : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0) :
    LFunction χ s = 0 ↔ χ.gammaFactor s = 0 ∧ (N ≠ 1 ∨ s ≠ 0):= by
  have := NeZero.ne N
  by_cases hχs : χ = 1 ∧ s = 0
  · rw [hχs.1, hχs.2, ← changeLevel_one (d := 1), LFunction_changeLevel,
      gammaFactor_eq_zero_iff_of_even] <;>
      simp [LFunction_modOne_eq, riemannZeta_zero, this]
  have : s ≠ 0 ∨ N ≠ 1 := by contrapose! hχs; simp_all [level_one']
  suffices completedLFunction χ (1 - (1 - s)) ≠ 0 by grind [LFunction_eq_completed_div_gammaFactor]
  rw [hχ.completedLFunction_one_sub]
  apply_rules (transparency := .reducible) [mul_ne_zero, rootNumber_ne_zero,
    completedLFunction_ne_zero_of_one_le_re]
  <;> grind [cpow_eq_zero_iff, Nat.cast_eq_zero, sub_re, one_re, inv_eq_one, sub_ne_zero]

/-- **The zeros of `ζ` in the closed left half-plane `re s ≤ 0` are exactly the trivial ones**. -/
theorem _root_.riemannZeta_eq_zero_iff_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * (n + 1) := by
  rw [← LFunction_modOne_eq (χ := 1), LFunction_eq_zero_iff_of_re_nonpos
    isPrimitive_one_level_one hs, gammaFactor_eq_zero_iff_of_even (by simp)]
  constructor
  · rintro ⟨⟨n, rfl⟩, _⟩; exact ⟨n - 1, by simp_all; norm_cast; grind⟩
  · rintro ⟨n, rfl⟩; exact ⟨⟨n + 1, by norm_cast⟩, by grind⟩

section real_axis

open MeasureTheory intervalIntegral Filter Topology

private noncomputable def dirichletEtaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)

private lemma norm_dirichletEtaTerm_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖dirichletEtaTerm k s‖ ≤ ‖s‖ * ((k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  let a : ℝ := (2 * k + 1 : ℕ)
  let b : ℝ := (2 * k + 2 : ℕ)
  have hab : a ≤ b := by dsimp [a, b]; norm_cast; omega
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hder : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le ha_pos ht.1).ne'
      (fun h ↦ by rw [neg_eq_zero.mp h] at hs; simp at hs)
  have hint : IntervalIntegrable (fun t : ℝ ↦ -s * (t : ℂ) ^ (-s - 1)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul <| ContinuousOn.cpow_const
      Complex.continuous_ofReal.continuousOn fun t ht ↦
        Or.inl (by simpa using lt_of_lt_of_le ha_pos ht.1))
  have heq : ((2 * k + 2 : ℕ) : ℂ) ^ (-s) - ((2 * k + 1 : ℕ) : ℂ) ^ (-s) =
      ∫ t in a..b, (-s * (t : ℂ) ^ (-s - 1)) := by
    simpa [a, b] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint).symm
  have hbound : ∀ t ∈ Set.Ioc a b, ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans ha_pos ht.1
    have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha_pos ht.1.le (by linarith)) (norm_nonneg s)
  have hnorm : ‖dirichletEtaTerm k s‖ = ‖∫ t in a..b, (-s * (t : ℂ) ^ (-s - 1))‖ := by
    rw [dirichletEtaTerm, ← norm_neg, neg_sub, heq]
  have hba : |b - a| = 1 := by dsimp [a, b]; push_cast; norm_num
  rw [hnorm]
  calc ‖∫ t in a..b, (-s * (t : ℂ) ^ (-s - 1))‖
      ≤ (‖s‖ * a ^ (-(s.re + 1))) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [Set.uIoc_of_le hab] at ht
          exact hbound t ht
    _ = ‖s‖ * a ^ (-(s.re + 1)) := by rw [hba, mul_one]
    _ ≤ ‖s‖ * ((k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp [a]; norm_cast; omega) (by linarith))
        (norm_nonneg s)

private lemma summable_dirichletEtaTerm_bound (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : ℕ ↦ R * ((k + 1 : ℕ) : ℝ) ^ (-(ε + 1))) := by
  have hr := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < ε + 1))
  refine (hr.mul_left R).congr fun k ↦ ?_
  have hneg := Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (ε + 1)
  push_cast at hneg ⊢
  rw [hneg]

private lemma differentiableOn_dirichletEta :
    DifferentiableOn ℂ (fun s ↦ ∑' k : ℕ, dirichletEtaTerm k s) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  change 0 < s₀.re at hs₀
  let ε : ℝ := s₀.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let R : ℝ := ‖s₀‖ + 1
  let U : Set ℂ := {w : ℂ | ε < w.re} ∩ Metric.ball s₀ 1
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hterm : ∀ k : ℕ, DifferentiableOn ℂ (dirichletEtaTerm k) U := fun k w _ ↦
    ((DifferentiableAt.const_cpow (differentiableAt_id.neg)
      (Or.inl (by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)))).sub
      (DifferentiableAt.const_cpow (differentiableAt_id.neg)
        (Or.inl (by exact_mod_cast (by omega : 2 * k + 2 ≠ 0))))).differentiableWithinAt
  have hle : ∀ (k : ℕ) (w : ℂ), w ∈ U →
      ‖dirichletEtaTerm k w‖ ≤ R * ((k + 1 : ℕ) : ℝ) ^ (-(ε + 1)) := by
    intro k w hw
    have hw_re : ε < w.re := hw.1
    have hw_norm : ‖w‖ ≤ R := by
      have hdist : ‖w - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hw.2
      calc ‖w‖ = ‖(w - s₀) + s₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
    calc ‖dirichletEtaTerm k w‖
        ≤ ‖w‖ * ((k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) :=
          norm_dirichletEtaTerm_le k (lt_trans hε hw_re)
      _ ≤ R * ((k + 1 : ℕ) : ℝ) ^ (-(ε + 1)) := by
        refine mul_le_mul hw_norm ?_ (by positivity) (by dsimp [R]; positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)
  have hdiffU := differentiableOn_tsum_of_summable_norm
    (summable_dirichletEtaTerm_bound R hε) hterm hU_open hle
  exact (hdiffU.differentiableAt
    (hU_open.mem_nhds ⟨by change ε < s₀.re; dsimp [ε]; linarith,
      Metric.mem_ball_self zero_lt_one⟩)).differentiableWithinAt

private lemma dirichletEta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ∑' k : ℕ, dirichletEtaTerm k s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsum_eq : ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) = riemannZeta s := by
    rw [hz]
    refine tsum_congr fun n ↦ ?_
    rw [one_div, ← Complex.cpow_neg]
    push_cast; rfl
  have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    refine .of_norm ?_
    have hr := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)
    refine hr.congr fun n ↦ ?_
    conv_rhs =>
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        Complex.neg_re, Real.rpow_neg (by positivity)]
  have hsum_even : Summable (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have hsum_odd : Summable (fun k : ℕ ↦ ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have heven_add_odd :
      (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) + (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) =
        riemannZeta s := by
    have hpart : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) +
          (∑ k ∈ Finset.range N, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) =
          ∑ n ∈ Finset.range (2 * N), ((n + 1 : ℕ) : ℂ) ^ (-s) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, show 2 * (N + 1) = 2 * N + 2 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
        ring
    have h1 := (hsum_even.hasSum.tendsto_sum_nat).add hsum_odd.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (2 * N), ((n + 1 : ℕ) : ℂ) ^ (-s))
        atTop (𝓝 (riemannZeta s)) := by
      rw [← hsum_eq]
      exact hsum.hasSum.tendsto_sum_nat.comp
        (StrictMono.tendsto_atTop fun _ _ h ↦ by omega)
    exact tendsto_nhds_unique (h1.congr hpart) h2
  have hodd_eq : ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    have hterm_eq : ∀ k : ℕ,
        ((2 * k + 2 : ℕ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * ((k + 1 : ℕ) : ℂ) ^ (-s) := by
      intro k
      have hk : ((2 * k + 2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [hk, Complex.ofReal_mul_cpow (by norm_num)]
      norm_num
    simp_rw [hterm_eq, tsum_mul_left, hsum_eq]
  have h2pow : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    conv_lhs => arg 1; rw [← Complex.cpow_one (2 : ℂ)]
    rw [← Complex.cpow_add _ _ (by norm_num), sub_eq_add_neg]
  rw [show (fun k : ℕ ↦ dirichletEtaTerm k s) =
      fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s) from rfl,
    hsum_even.tsum_sub hsum_odd]
  calc (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) - ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)
      = ((∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) + ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) -
          2 * ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s) := by ring
    _ = riemannZeta s - 2 * ((2 : ℂ) ^ (-s) * riemannZeta s) := by rw [heven_add_odd, hodd_eq]
    _ = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by rw [← mul_assoc, h2pow]; ring

/-- **Strict negativity of `ζ x` on `(0, 1)`**: for real `0 < x < 1`, `(riemannZeta x).re < 0`. -/
theorem _root_.riemannZeta_re_neg_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (riemannZeta x).re < 0 := by
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf_diff :
      DifferentiableOn ℂ (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta₁ s) U := by
    intro s _
    refine (((differentiableAt_const _).sub
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow
        (Or.inl (by norm_num)))).mul (differentiable_riemannZeta₁ s)).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ (fun s : ℂ ↦ (s - 1) * ∑' k : ℕ, dirichletEtaTerm k s) U :=
    (differentiable_id.sub_const 1).differentiableOn.mul differentiableOn_dirichletEta
  have heq_on : Set.EqOn
      (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta₁ s)
      (fun s : ℂ ↦ (s - 1) * ∑' k : ℕ, dirichletEtaTerm k s) U := by
    refine (hf_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hg_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected
      (by change (0 : ℝ) < (2 : ℂ).re; norm_num) ?_
    refine eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (1 : ℝ) < (2 : ℂ).re))
      fun s hs ↦ ?_
    have hs_ne : s ≠ 1 := fun h ↦ by simp [h] at hs
    rw [dirichletEta_eq_of_one_lt_re hs, riemannZeta_eq_inv_sub_mul hs_ne]
    field_simp [sub_ne_zero.mpr hs_ne]
  have hx_ne1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  have heq_x : (1 - (2 : ℂ) ^ (1 - (x : ℂ))) * riemannZeta x =
      ∑' k : ℕ, dirichletEtaTerm k x := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr hx_ne1) ?_
    have h := heq_on (by change (0 : ℝ) < (x : ℂ).re; simpa using hx0)
    dsimp only at h
    have hz1 : riemannZeta₁ (x : ℂ) = ((x : ℂ) - 1) * riemannZeta x := by
      rw [riemannZeta_eq_inv_sub_mul hx_ne1, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hx_ne1), one_mul]
    rw [hz1] at h
    linear_combination h
  have hsum_x : Summable (fun k : ℕ ↦ dirichletEtaTerm k x) :=
    Summable.of_norm_bounded (summable_dirichletEtaTerm_bound ‖(x : ℂ)‖ hx0) fun k ↦
      norm_dirichletEtaTerm_le k (by simpa using hx0)
  have hterm_re : ∀ k : ℕ, (dirichletEtaTerm k x).re =
      ((2 * k + 1 : ℕ) : ℝ) ^ (-x) - ((2 * k + 2 : ℕ) : ℝ) ^ (-x) := by
    intro k
    have hcp : ∀ n : ℕ,
        ((n : ℕ) : ℂ) ^ (-(x : ℂ)) = (((((n : ℕ) : ℝ) ^ (-x) : ℝ)) : ℂ) := by
      intro n
      rw [show ((n : ℕ) : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast,
        show (-(x : ℂ)) = ((-x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity)]
    simp only [dirichletEtaTerm, hcp (2 * k + 1), hcp (2 * k + 2),
      Complex.sub_re, Complex.ofReal_re]
  have heq_re : (1 - (2 : ℝ) ^ (1 - x)) * (riemannZeta x).re =
      ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (-x) - ((2 * k + 2 : ℕ) : ℝ) ^ (-x)) := by
    have h2r : (2 : ℂ) ^ (1 - (x : ℂ)) = (((2 : ℝ) ^ (1 - x) : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
        show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by norm_num)]
    have h1 : ((1 - (2 : ℂ) ^ (1 - (x : ℂ))) * riemannZeta x).re =
        (1 - (2 : ℝ) ^ (1 - x)) * (riemannZeta x).re := by
      rw [h2r, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
    have h2 : (∑' k : ℕ, dirichletEtaTerm k x).re =
        ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (-x) - ((2 * k + 2 : ℕ) : ℝ) ^ (-x)) := by
      have hmap := Complex.reCLM.map_tsum hsum_x
      simp only [Complex.reCLM_apply] at hmap
      rw [hmap]
      exact tsum_congr hterm_re
    rw [← h1, ← h2, heq_x]
  have hpos_sum :
      0 < ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (-x) - ((2 * k + 2 : ℕ) : ℝ) ^ (-x)) := by
    have hsumm_re : Summable
        (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) ^ (-x) - ((2 * k + 2 : ℕ) : ℝ) ^ (-x)) :=
      Summable.of_norm_bounded (summable_dirichletEtaTerm_bound ‖(x : ℂ)‖ hx0) fun k ↦ by
        rw [← hterm_re k]
        exact le_trans (Complex.abs_re_le_norm _) (norm_dirichletEtaTerm_le k (by simpa using hx0))
    refine hsumm_re.tsum_pos (fun k ↦ sub_nonneg.mpr ?_) 0 (sub_pos.mpr ?_)
    · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by norm_cast; omega) (by linarith)
    · norm_num
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hneg_factor : 1 - (2 : ℝ) ^ (1 - x) < 0 :=
    sub_neg.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith))
  by_contra h
  have h1 : 0 ≤ (riemannZeta x).re := not_lt.mp h
  exact (not_le.mpr hpos_sum) (heq_re ▸ mul_nonpos_of_nonpos_of_nonneg hneg_factor.le h1)

/-- The Riemann zeta function does not vanish on the open unit interval `(0, 1)`. -/
theorem _root_.riemannZeta_ne_zero_of_real_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta x ≠ 0 := by
  intro hz
  have hre := riemannZeta_re_neg_of_pos_lt_one hx0 hx1
  rw [hz, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- **The real zeros of `ζ` are exactly the negative even integers `-2 (n + 1)`**. -/
theorem _root_.riemannZeta_eq_zero_iff_of_real {x : ℝ} :
    riemannZeta x = 0 ↔ ∃ n : ℕ, x = -2 * (n + 1) := by
  constructor
  · intro hz
    rcases le_or_gt x 0 with hx | hx
    · obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (by simpa using hx)).mp hz
      refine ⟨n, ?_⟩
      exact_mod_cast hn
    · rcases lt_or_ge x 1 with hx1 | hx1
      · exact False.elim (riemannZeta_ne_zero_of_real_pos_lt_one hx hx1 hz)
      · exact False.elim (riemannZeta_ne_zero_of_one_le_re (by simpa using hx1) hz)
  · rintro ⟨n, rfl⟩
    have : ((-2 * (n + 1) : ℝ) : ℂ) = -2 * ((n : ℂ) + 1) := by push_cast; ring
    rw [this]
    exact riemannZeta_neg_two_mul_nat_add_one n

/-- The Riemann zeta function does not vanish at any real number outside `-2 (n + 1)`. -/
theorem _root_.riemannZeta_ne_zero_of_real {x : ℝ} (hx : ∀ n : ℕ, x ≠ -2 * (n + 1)) :
    riemannZeta x ≠ 0 := by
  rwa [ne_eq, riemannZeta_eq_zero_iff_of_real, not_exists]

end real_axis

end nonvanishing

end DirichletCharacter
