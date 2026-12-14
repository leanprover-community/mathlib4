/-
Copyright (c) 2023 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Limits of `P(x) / e ^ x` for a polynomial `P`

In this file we record the limits of a polynomial times an exponential at both ends of the real
line.

## Main statements

* `Polynomial.tendsto_div_exp_atTop`: $`\lim_{x\to\infty}P(x)/e^x=0`.
* `Polynomial.tendsto_mul_exp_atBot`: $`\lim_{x\to-\infty}P(x)e^x=0`.
* `Polynomial.tendsto_mul_exp_neg_mul_atTop`: $`\lim_{x\to\infty}P(x)e^{-cx}=0` for $`c>0`.

## Tags

polynomial, limit, exponential
-/

public section

open Filter Real

open scoped Topology

namespace Polynomial

/-- The function `p.eval x / exp x` tends to `0` at `+∞`, for any polynomial `p`. -/
theorem tendsto_div_exp_atTop (p : ℝ[X]) : Tendsto (fun x ↦ p.eval x / exp x) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | monomial n c => simpa [exp_neg, div_eq_mul_inv, mul_assoc]
    using tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  | add p q hp hq => simpa [add_div] using hp.add hq

/-- The function `p.eval x * exp x` tends to `0` at `-∞`. -/
theorem tendsto_mul_exp_atBot (p : ℝ[X]) : Tendsto (fun x ↦ p.eval x * exp x) atBot (𝓝 0) := by
  simpa [Function.comp_def, exp_neg] using
    (tendsto_div_exp_atTop (p.comp (-X))).comp tendsto_neg_atBot_atTop

/-- The function `p.eval x * exp (-(b * x))` tends to `0` at `+∞`, for `b > 0`. -/
theorem tendsto_mul_exp_neg_mul_atTop (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x ↦ p.eval x * exp (-(b * x))) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | monomial n c => simpa [mul_assoc]
    using tendsto_const_nhds.mul (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n b hb)
  | add p q hp hq => simpa [add_mul] using hp.add hq

end Polynomial
