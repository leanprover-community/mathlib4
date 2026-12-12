module

public import Mathlib.Analysis.SpecialFunctions.Laguerre.Functions

/-! Tests for `Mathlib.Analysis.SpecialFunctions.MomentUniqueness` and
`Mathlib.Analysis.SpecialFunctions.Laguerre.Functions`. -/

open Polynomial MeasureTheory Set Real

open scoped Nat

/-! ### Moment uniqueness -/

example {u : ℝ → ℂ} (hu : IntegrableOn (fun x ↦ exp (x / 3) • u x) (Ioi 0))
    (h : ∀ k : ℕ, ∫ x in Ioi 0, x ^ k • u x = 0) : u =ᵐ[volume.restrict (Ioi 0)] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_Ioi_pow_smul_eq_zero (δ := 1 / 3) (by norm_num) ?_ h
  simpa [div_eq_inv_mul, mul_comm] using hu

/-- The form used in `riemann-test-py`: an `L²` function with `∫ ‖u‖ e^{δx} < ∞`. -/
example {u : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun x ↦ ‖u x‖ * exp (δ * x)) (volume.restrict (Ioi 0)))
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hmom : ∀ k : ℕ, ∫ x in Ioi 0, ((x ^ k : ℝ) : ℂ) * u x = 0) :
    u =ᵐ[volume.restrict (Ioi 0)] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_Ioi_pow_smul_eq_zero hδ ?_ fun k ↦ ?_
  · refine hint.congr' ((by fun_prop : Continuous fun x : ℝ ↦ exp (δ * x)).aestronglyMeasurable.smul
      hu) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (by positivity),
      mul_comm]
  · simpa [Complex.real_smul] using hmom k

/-! ### Spanning -/

example (p : ℚ[X]) : p ∈ Submodule.span ℚ (Set.range (genLaguerre (1 / 2 : ℚ))) :=
  mem_span_range_genLaguerre _ p

example : Submodule.span ℝ (Set.range (genLaguerre (-1 / 3 : ℝ))) = ⊤ :=
  span_range_genLaguerre _

/-! ### Laguerre functions -/

example (x : ℝ) : laguerreFunction 0 0 x = exp (-x / 2) := by
  simp [laguerreFunction]

example (α : ℝ) (n : ℕ) : scaledLaguerreFunction α 1 n = laguerreFunction α n := by
  simp

example (α : ℝ) (hα : -1 < α) :
    ∫ x in Ioi 0, laguerreFunction α 2 x * laguerreFunction α 5 x = 0 := by
  rw [integral_laguerreFunction_mul hα]
  simp

example : ∫ x in Ioi 0, scaledLaguerreFunction (1 / 2) 2 3 x * scaledLaguerreFunction (1 / 2) 2 3 x
    = 1 := by
  rw [integral_scaledLaguerreFunction_mul (by norm_num) (by norm_num)]
  simp

/-! ### Hilbert bases of `L²((0, ∞))` -/

noncomputable example (α : ℝ) (hα : -1 < α) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  laguerreFunctionHilbertBasis ℂ hα one_pos

example (α : ℝ) (hα : -1 < α) (n : ℕ) :
    laguerreFunctionHilbertBasis ℝ hα (two_pos) n = laguerreFunctionLp ℝ hα two_pos n := by
  simp

/-- Majorana's levels in `riemann-test-py` (`a = 2α - 1`, dilation `c = 2`) are, up to the
normalization of `lag`, the vectors `laguerreFunctionLp ℂ ha two_pos n`. -/
example (a : ℝ) (n : ℕ) (x : ℝ) :
    scaledLaguerreFunction a 2 n x =
      √2 * √(n ! / Gamma (a + n + 1)) * (2 * x) ^ (a / 2) * exp (-x) *
        (genLaguerre a n).eval (2 * x) := by
  simp only [scaledLaguerreFunction, laguerreFunction]
  rw [show -(2 * x) / 2 = -x by ring]
  ring

example (α : ℝ) (hα : -1 < α) (c : ℝ) (hc : 0 < c) {v : ℝ → ℂ}
    (hv : MemLp v 2 (volume.restrict (Ioi 0)))
    (h : ∀ n, ∫ x in Ioi 0, (scaledLaguerreFunction α c n x : ℂ) * v x = 0) :
    v =ᵐ[volume.restrict (Ioi 0)] 0 :=
  ae_eq_zero_of_forall_integral_scaledLaguerreFunction_mul_eq_zero ℂ hα hc hv h
