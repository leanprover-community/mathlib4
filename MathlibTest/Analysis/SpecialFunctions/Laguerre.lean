module

public import Mathlib.Analysis.SpecialFunctions.Laguerre.Complete

/-! Tests for `Mathlib.Analysis.SpecialFunctions.Laguerre`. -/

open Polynomial MeasureTheory Set Real

open scoped Nat

/-! ### Moments -/

example : ∫ x, x ^ 2 ∂laguerreMeasure 0 = 2 := by
  rw [integral_pow_laguerreMeasure (by norm_num)]
  norm_num [show (3 : ℝ) = 2 + 1 by norm_num, Gamma_nat_eq_factorial]

example (α : ℝ) (hα : -1 < α) : ∫ x, x ^ 3 ∂laguerreMeasure α = Gamma (α + 4) := by
  rw [integral_pow_laguerreMeasure hα]
  norm_num [add_assoc]

/-! ### Orthogonality -/

example : ∫ x, (genLaguerre (0 : ℝ) 1).eval x * (genLaguerre 0 2).eval x ∂laguerreMeasure 0 = 0 := by
  rw [integral_genLaguerre_mul_genLaguerre (by norm_num)]
  simp

example : ∫ x, (laguerre ℝ 3).eval x * (laguerre ℝ 3).eval x ∂laguerreMeasure 0 = 1 := by
  rw [laguerre_eq_genLaguerre, integral_genLaguerre_mul_genLaguerre (by norm_num)]
  norm_num [show (3 : ℝ) + 1 = (3 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]

example (α : ℝ) (hα : -1 < α) :
    ∫ x in Ioi 0, x ^ α * exp (-x) * ((genLaguerre α 2).eval x * (genLaguerre α 2).eval x) =
      Gamma (α + 3) / 2 := by
  rw [setIntegral_genLaguerre_mul_genLaguerre hα]
  norm_num [add_assoc]

example (α : ℝ) (hα : -1 < α) (p : ℝ[X]) (hp : p.natDegree < 4) :
    ∫ x, p.eval x * (genLaguerre α 4).eval x ∂laguerreMeasure α = 0 :=
  integral_eval_mul_genLaguerre_of_natDegree_lt hα hp

/-! ### Completeness and the Hilbert basis -/

example (α : ℝ) (hα : -1 < α) (f : ℝ → ℝ) (hf : MemLp f 2 (laguerreMeasure α))
    (h : ∀ n, ∫ x, f x * (genLaguerre α n).eval x ∂laguerreMeasure α = 0) :
    ∫ x, f x ^ 2 ∂laguerreMeasure α = 0 := by
  have h0 := ae_eq_zero_of_forall_integral_mul_genLaguerre_eq_zero hα hf h
  rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (h0.mono fun x hx ↦ by simp [hx]), integral_zero]

example (α : ℝ) (hα : -1 < α) (n : ℕ) : genLaguerreHilbertBasis hα n = genLaguerreLp hα n := by
  simp

example (α : ℝ) (hα : -1 < α) (m n : ℕ) (h : m ≠ n) :
    inner ℝ (genLaguerreHilbertBasis hα m) (genLaguerreHilbertBasis hα n) = 0 := by
  simp [inner_genLaguerreLp, h]
