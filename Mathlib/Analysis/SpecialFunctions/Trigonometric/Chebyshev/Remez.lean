/-
Copyright (c) 2026 Vinícius Marques Pimenta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vinícius Marques Pimenta
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

import Mathlib.LinearAlgebra.Lagrange

/-!
# A discrete Remez inequality

Let `tᵢ = node n i = cos (i π / n)`, `i ≤ n`, be the extremal points of the Chebyshev polynomial
`T_n` on `[-1, 1]`. If real points `x₀, …, xₙ` are at least as spread out as the nodes scaled
by `c > 0`, and a point `y` satisfies `|y - xᵢ| ≤ c * (Y - tᵢ)` for all `i`, then every real
polynomial `P` of degree at most `n` with `|P (xᵢ)| ≤ 1` for all `i` satisfies `|P y| ≤ T_n (Y)`.

This is the comparison step in Bojanov's proof of the Remez inequality [bojanov1993], where the
points `xᵢ` are chosen in a set `E ⊆ [a, b]` at prescribed values of the measure of `E ∩ [a, xᵢ]`.

## Main statements

* `Polynomial.Chebyshev.eval_T_real_eq_sum_node`: Lagrange interpolation of `T_n` at the nodes,
  written with positive denominators.
* `Polynomial.Chebyshev.abs_eval_le_eval_T_real_of_separated`: the discrete Remez inequality.

## References

* [B. Bojanov, *Elementary proof of the Remez inequality*][bojanov1993]
-/

public section

namespace Polynomial.Chebyshev

open Finset

/-- Lagrange interpolation of `T_n` at the nodes `node n i`. The denominator of the `i`-th term
has the sign `(-1) ^ i` of `T_n (node n i)`, so all terms carry positive denominators. -/
theorem eval_T_real_eq_sum_node (n : ℕ) (x : ℝ) :
    (T ℝ n).eval x = ∑ i ∈ range (n + 1),
      (∏ j ∈ (range (n + 1)).erase i, (x - node n j)) /
        |∏ j ∈ (range (n + 1)).erase i, (node n i - node n j)| := by
  have hdeg : (T ℝ n).degree < #(range (n + 1)) := by
    rw [degree_T, Int.natAbs_natCast, card_range]
    exact_mod_cast n.lt_succ_self
  conv_lhs => rw [Lagrange.eq_interpolate (strictAntiOn_node n).injOn hdeg,
    Lagrange.interpolate_eq_sum]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  refine sum_congr rfl fun i hi => ?_
  have hpos := zero_lt_prod_node_sub_node (mem_range_succ_iff.mp hi)
  have hne : ∏ j ∈ (range (n + 1)).erase i, (node n i - node n j) ≠ 0 := fun h => by
    simp [h] at hpos
  have habs : |∏ j ∈ (range (n + 1)).erase i, (node n i - node n j)| =
      (-1) ^ i * ∏ j ∈ (range (n + 1)).erase i, (node n i - node n j) := by
    rw [← abs_of_pos hpos, abs_mul, abs_neg_one_pow, one_mul]
  have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [pow_right_comm, neg_one_sq, one_pow]
  rw [eval_T_real_node (mem_Iic.mpr (mem_range_succ_iff.mp hi)), habs, div_mul_eq_mul_div,
    div_eq_div_iff hne (mul_ne_zero (pow_ne_zero _ (by norm_num)) hne)]
  linear_combination (∏ j ∈ (range (n + 1)).erase i, (x - node n j)) *
    (∏ j ∈ (range (n + 1)).erase i, (node n i - node n j)) * hsq

/-- **Discrete Remez inequality.** Let `x i`, `i ≤ n`, be points at least as spread out as the
nodes `node n i` scaled by `c > 0`, and let `y` satisfy `|y - x i| ≤ c * (Y - node n i)` for all
`i ≤ n`. If `P` has degree at most `n` and `|P (x i)| ≤ 1` for all `i ≤ n`, then
`|P y| ≤ T_n (Y)`. -/
theorem abs_eval_le_eval_T_real_of_separated {n : ℕ} {P : ℝ[X]} (hPdeg : P.degree ≤ n)
    {x : ℕ → ℝ} {c y Y : ℝ} (hc : 0 < c)
    (hsep : ∀ i ≤ n, ∀ j ≤ n, c * |node n i - node n j| ≤ |x i - x j|)
    (hy : ∀ i ≤ n, |y - x i| ≤ c * (Y - node n i))
    (hPbnd : ∀ i ≤ n, |P.eval (x i)| ≤ 1) :
    |P.eval y| ≤ (T ℝ n).eval Y := by
  have hnode {i j : ℕ} (hi : i ∈ range (n + 1)) (hj : j ∈ range (n + 1)) (hij : i ≠ j) :
      0 < |node n i - node n j| :=
    abs_pos.mpr (sub_ne_zero.mpr fun h => hij ((strictAntiOn_node n).injOn hi hj h))
  have hinj : Set.InjOn x (range (n + 1)) := by
    intro i hi j hj h
    by_contra hij
    have := hsep i (mem_range_succ_iff.mp hi) j (mem_range_succ_iff.mp hj)
    rw [h, sub_self, abs_zero] at this
    exact this.not_gt (mul_pos hc (hnode hi hj hij))
  have hdeg : P.degree < #(range (n + 1)) := by
    refine hPdeg.trans_lt ?_
    rw [card_range]
    exact_mod_cast n.lt_succ_self
  rw [Lagrange.eq_interpolate hinj hdeg, Lagrange.interpolate_eq_sum, eval_T_real_eq_sum_node]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hi' := mem_range_succ_iff.mp hi
  calc |(P.eval (x i) / ∏ j ∈ (range (n + 1)).erase i, (x i - x j)) *
        ∏ j ∈ (range (n + 1)).erase i, (y - x j)|
      = |P.eval (x i)| * ∏ j ∈ (range (n + 1)).erase i, (|y - x j| / |x i - x j|) := by
        rw [abs_mul, abs_div, abs_prod, abs_prod, prod_div_distrib]
        ring
    _ ≤ 1 * ∏ j ∈ (range (n + 1)).erase i, ((Y - node n j) / |node n i - node n j|) := by
      refine mul_le_mul (hPbnd i hi') (prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_)
        (by positivity) zero_le_one
      obtain ⟨hji, hj⟩ := mem_erase.mp hj
      have hj' := mem_range_succ_iff.mp hj
      calc |y - x j| / |x i - x j|
          ≤ c * (Y - node n j) / (c * |node n i - node n j|) :=
            div_le_div₀ ((abs_nonneg _).trans (hy j hj')) (hy j hj')
              (mul_pos hc (hnode hi hj hji.symm)) (hsep i hi' j hj')
        _ = (Y - node n j) / |node n i - node n j| := mul_div_mul_left _ _ hc.ne'
    _ = (∏ j ∈ (range (n + 1)).erase i, (Y - node n j)) /
        |∏ j ∈ (range (n + 1)).erase i, (node n i - node n j)| := by
      rw [one_mul, abs_prod, prod_div_distrib]

end Polynomial.Chebyshev
