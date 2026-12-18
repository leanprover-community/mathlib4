/-
Copyright (c) 2026 Joshua Elfers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Elfers
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Common

/-!
# Complex zero coordinates and logarithmic invariants

For the stabilized alternating Dirichlet expressions of
`Mathlib/NumberTheory/SynchronizedCollatz.lean`, the second-factor roots in
the three terminal phases are the rational numbers `A / C`, `B / A`, `C / B`.
Writing a root as `z = 2^{-s}`, its real coordinate is `σ = -log₂ |z|`. The
three coordinates sum to zero; none of them equals `1 / 2`, since that would
force a nonzero integer ratio to have absolute value `1 / √2`; and for a
sequence of such expressions, the coordinates tend to `1 / 2` if and only if
the coefficient ratios tend to `√2`.

AI assistance disclosure: the Lean formalization in this file was produced
with substantial AI assistance (Muse, by Meta) from the author's manuscript,
and was reviewed and verified by the author before submission.
-/

@[expose] public section

namespace SynchronizedCollatz

/-- The sum of the logarithmic real coordinates of the three second-factor
roots is zero: `log₂ |C / A| + log₂ |A / B| + log₂ |B / C| = 0`. -/
theorem sigma_sum_zero {A B C : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    Real.logb 2 |(C : ℝ) / (A : ℝ)| + Real.logb 2 |(A : ℝ) / (B : ℝ)|
      + Real.logb 2 |(B : ℝ) / (C : ℝ)| = 0 := by
  have hprod : |(C : ℝ) / (A : ℝ)| * |(A : ℝ) / (B : ℝ)| * |(B : ℝ) / (C : ℝ)| = 1 := by
    rw [← abs_mul, ← abs_mul]
    have hmul : (C : ℝ) / (A : ℝ) * ((A : ℝ) / (B : ℝ)) * ((B : ℝ) / (C : ℝ)) = 1 := by
      field_simp
    rw [hmul]; norm_num
  have h1 : |(C : ℝ) / (A : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (div_ne_zero (Int.cast_ne_zero.mpr hC) (Int.cast_ne_zero.mpr hA))
  have h2 : |(A : ℝ) / (B : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (div_ne_zero (Int.cast_ne_zero.mpr hA) (Int.cast_ne_zero.mpr hB))
  have h3 : |(B : ℝ) / (C : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (div_ne_zero (Int.cast_ne_zero.mpr hB) (Int.cast_ne_zero.mpr hC))
  have hsum : Real.logb 2 (|(C : ℝ) / (A : ℝ)| * |(A : ℝ) / (B : ℝ)| * |(B : ℝ) / (C : ℝ)|)
      = Real.logb 2 |(C : ℝ) / (A : ℝ)| + Real.logb 2 |(A : ℝ) / (B : ℝ)|
        + Real.logb 2 |(B : ℝ) / (C : ℝ)| := by
    rw [Real.logb_mul (mul_ne_zero h1 h2) h3, Real.logb_mul h1 h2]
  rw [← hsum, hprod]; simp [Real.logb]

/-- No ratio of nonzero integers has absolute value `1 / √2`; equivalently, no
second-factor root of a stabilized expression has real coordinate `1 / 2`. -/
theorem no_ratio_inv_sqrt_two {A C : ℤ} (_hA : A ≠ 0) (_hC : C ≠ 0) :
    |(A : ℝ) / (C : ℝ)| ≠ 1 / Real.sqrt 2 := by
  intro h
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hval : |(C : ℝ) / (A : ℝ)| = Real.sqrt 2 := by
    have hinv : |(C : ℝ) / (A : ℝ)| = (|(A : ℝ) / (C : ℝ)|)⁻¹ := by
      rw [abs_div, abs_div, inv_div]
    rw [hinv, h, one_div, inv_inv]
  have hrat : ((|C| / |A| : ℚ) : ℝ) = |(C : ℝ) / (A : ℝ)| := by
    simp only [abs_div, Rat.cast_div, Rat.cast_abs, Rat.cast_intCast, Int.cast_abs]
  exact irrational_sqrt_two ⟨_, by rw [hrat, hval]⟩

/-- For a sequence of stabilized expressions with nonzero coefficients, the
real coordinate `log₂ |Cⱼ / Aⱼ|` tends to `1 / 2` if and only if the
coefficient ratio `|Cⱼ / Aⱼ|` tends to `√2`. -/
theorem sigma_tendsto_iff {A C : ℕ → ℤ} (hA : ∀ j, A j ≠ 0) (hC : ∀ j, C j ≠ 0) :
    Filter.Tendsto (fun j => Real.logb 2 |(C j : ℝ) / (A j : ℝ)|) Filter.atTop
        (nhds (1 / 2))
      ↔ Filter.Tendsto (fun j => |(C j : ℝ) / (A j : ℝ)|) Filter.atTop
        (nhds (Real.sqrt 2)) := by
  constructor
  · intro h
    have hcont : ContinuousAt (fun x : ℝ => (2 : ℝ) ^ x) (1 / 2 : ℝ) :=
      (Real.continuous_const_rpow (show (2 : ℝ) ≠ 0 by norm_num)).continuousAt
    have hcomp := hcont.tendsto.comp h
    have hpow : ∀ j, (2 : ℝ) ^ (Real.logb 2 |(C j : ℝ) / (A j : ℝ)|)
        = |(C j : ℝ) / (A j : ℝ)| := fun j =>
      Real.rpow_logb (by norm_num) (by norm_num)
        (abs_pos.mpr (div_ne_zero (Int.cast_ne_zero.mpr (hC j)) (Int.cast_ne_zero.mpr (hA j))))
    simp only [Function.comp_def, hpow] at hcomp
    have hsqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := by
      rw [← Real.sqrt_eq_rpow]
    rwa [hsqrt] at hcomp
  · intro h
    have hlog : Filter.Tendsto (fun x : ℝ => Real.logb 2 x)
        (nhds (Real.sqrt 2)) (nhds (Real.logb 2 (Real.sqrt 2))) :=
      (Real.continuousAt_logb (show Real.sqrt 2 ≠ 0 by positivity)).tendsto
    have hcomp := hlog.comp h
    have hval : Real.logb 2 (Real.sqrt 2) = 1 / 2 := by
      have h1 : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
      rw [h1]
      exact Real.logb_rpow (by norm_num) (by norm_num)
    rwa [hval] at hcomp

end SynchronizedCollatz
