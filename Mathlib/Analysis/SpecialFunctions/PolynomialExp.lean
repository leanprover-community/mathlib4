/-
Copyright (c) 2023 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Limits of `P(x) / e ^ x` for a polynomial `P`

In this file we record the limits of a polynomial times an exponential at both ends of the real
line.

## Main statements

* `Polynomial.tendsto_div_exp_atTop`: $`\lim_{x\to\infty}P(x)/e^x=0`.
* `Polynomial.tendsto_mul_exp_atBot`: $`\lim_{x\to-\infty}P(x)e^x=0`.
* `Polynomial.tendsto_div_exp_mul_atTop`: for $`b>0`, $`\lim_{x\to\infty}P(x)/e^{bx}=0`.
* `Polynomial.tendsto_mul_exp_neg_mul_atTop`: for $`b>0`, $`\lim_{x\to\infty}P(x)e^{-bx}=0`.
* `Polynomial.tendsto_mul_exp_mul_atBot`: for $`b>0`, $`\lim_{x\to-\infty}P(x)e^{bx}=0`.
* `Polynomial.tendsto_div_exp_neg_mul_atBot`: for $`b>0`, $`\lim_{x\to-\infty}P(x)/e^{-bx}=0`.

## Tags

polynomial, limit, exponential
-/

public section

open Filter Real

open scoped Topology

namespace Polynomial

theorem tendsto_div_exp_atTop (p : ℝ[X]) : Tendsto (fun x ↦ p.eval x / exp x) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | monomial n c => simpa [exp_neg, div_eq_mul_inv, mul_assoc]
    using tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  | add p q hp hq => simpa [add_div] using hp.add hq

theorem tendsto_mul_exp_neg_mul_atTop (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x ↦ p.eval x * exp (-(b * x))) atTop (𝓝 0) := by
  convert (tendsto_div_exp_atTop (p.comp (C b⁻¹ * X))).comp (tendsto_id.const_mul_atTop hb)
  simp [inv_mul_cancel_left₀ hb.ne', exp_neg, div_eq_mul_inv]

theorem tendsto_mul_exp_mul_atBot (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x ↦ p.eval x * exp (b * x)) atBot (𝓝 0) := by
  convert (tendsto_mul_exp_neg_mul_atTop (p.comp (-X)) hb).comp tendsto_neg_atBot_atTop
  simp

theorem tendsto_div_exp_mul_atTop (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x ↦ p.eval x / exp (b * x)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv, exp_neg] using tendsto_mul_exp_neg_mul_atTop p hb

theorem tendsto_div_exp_neg_mul_atBot (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x ↦ p.eval x / exp (-(b * x))) atBot (𝓝 0) := by
  simpa [div_eq_mul_inv, exp_neg] using tendsto_mul_exp_mul_atBot p hb

theorem tendsto_mul_exp_atBot (p : ℝ[X]) : Tendsto (fun x ↦ p.eval x * exp x) atBot (𝓝 0) := by
  simpa using tendsto_mul_exp_mul_atBot p (b := 1)

end Polynomial
