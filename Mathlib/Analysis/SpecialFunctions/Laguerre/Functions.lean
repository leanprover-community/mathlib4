/-
Copyright (c) 2026 Loreto Parisi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Loreto Parisi
-/
module

public import Mathlib.Analysis.SpecialFunctions.Laguerre.Complete
public import Mathlib.Analysis.SpecialFunctions.MomentUniqueness

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Laguerre functions

For real `α > -1` the *Laguerre functions*
`ℓ_n^{(α)}(x) = √(n! / Γ(α + n + 1)) * x ^ (α / 2) * exp (-x / 2) * L_n^{(α)}(x)`
form a Hilbert basis of `L²((0, ∞), dx)`. More generally, for every scale `c > 0`, the dilated
functions `√c * ℓ_n^{(α)}(c x)` form a Hilbert basis of `L²((0, ∞), dx)`, over `ℝ` or `ℂ`
(any `RCLike` field).

## Main definitions

* `Polynomial.laguerreFunction α n`: the Laguerre function `ℓ_n^{(α)}`.
* `Polynomial.scaledLaguerreFunction α c n x = √c * ℓ_n^{(α)}(c x)`.
* `Polynomial.laguerreFunctionLp 𝕜 hα hc n`: `scaledLaguerreFunction α c n` as an element of
  `Lp 𝕜 2 (volume.restrict (Ioi 0))`.
* `Polynomial.laguerreFunctionHilbertBasis 𝕜 hα hc`: the corresponding `HilbertBasis ℕ 𝕜 _`.

## Main results

* `Polynomial.span_range_genLaguerre`: the `L_n^{(α)}` span `R[X]`.
* `Polynomial.integral_scaledLaguerreFunction_mul`: orthonormality on `(0, ∞)`.
* `Polynomial.ae_eq_zero_of_forall_integral_scaledLaguerreFunction_mul_eq_zero`: completeness.
* `Polynomial.orthonormal_laguerreFunctionLp`, `Polynomial.orthogonal_span_laguerreFunctionLp`,
  `Polynomial.coe_laguerreFunctionHilbertBasis`.

## Implementation notes

Completeness is deduced from uniqueness for moments on the half-line
(`MeasureTheory.ae_eq_zero_of_forall_setIntegral_Ioi_pow_smul_eq_zero`): if `v ∈ L²(0, ∞)` is
orthogonal to every `√c ℓ_n^{(α)}(c x)`, then `u = (c x) ^ (α / 2) * exp (-c x / 2) * v` has all
moments zero, and `∫ ‖u‖ e^{c x / 4} < ∞` by Cauchy–Schwarz, so `u = 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter

open scoped Nat ENNReal

namespace Polynomial

/-! ### The Laguerre polynomials span all polynomials -/

section Span

variable {R : Type*} [Field R] [CharZero R]

theorem mem_span_range_genLaguerre (α : R) (p : R[X]) :
    p ∈ Submodule.span R (Set.range (genLaguerre α)) := by
  suffices H : ∀ n, ∀ p : R[X], p.natDegree ≤ n → p ∈ Submodule.span R (Set.range (genLaguerre α))
    from H _ p le_rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    rw [eq_C_of_natDegree_le_zero hp, ← mul_one (C (p.coeff 0)), ← smul_eq_C_mul,
      ← genLaguerre_zero α]
    exact (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
  | succ n ih =>
    intro p hp
    set a : R := p.coeff (n + 1) / (genLaguerre α (n + 1)).coeff (n + 1)
    have hlc : (genLaguerre α (n + 1)).coeff (n + 1) ≠ 0 := by
      rw [coeff_genLaguerre_self]
      exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (by exact_mod_cast
        (n + 1).factorial_ne_zero)
    have hq : (p - a • genLaguerre α (n + 1)).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
      · rw [← h, div_mul_cancel₀ _ hlc, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h),
          coeff_genLaguerre_of_lt _ h, mul_zero, sub_zero]
    have := Submodule.add_mem _ (ih _ hq)
      (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self (n + 1))))
    rwa [sub_add_cancel] at this

theorem span_range_genLaguerre (α : R) :
    Submodule.span R (Set.range (genLaguerre α)) = ⊤ :=
  eq_top_iff.2 fun p _ ↦ mem_span_range_genLaguerre α p

end Span

/-! ### Laguerre functions -/

variable {α c : ℝ}

/-- The Laguerre function
`ℓ_n^{(α)}(x) = √(n! / Γ(α + n + 1)) * x ^ (α / 2) * exp (-x / 2) * L_n^{(α)}(x)`. -/
def laguerreFunction (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(n ! / Gamma (α + n + 1)) * x ^ (α / 2) * exp (-x / 2) * (genLaguerre α n).eval x

/-- The dilated Laguerre function `√c * ℓ_n^{(α)}(c x)`. -/
def scaledLaguerreFunction (α c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √c * laguerreFunction α n (c * x)

@[simp]
lemma scaledLaguerreFunction_one (α : ℝ) (n : ℕ) :
    scaledLaguerreFunction α 1 n = laguerreFunction α n := by
  ext x
  simp [scaledLaguerreFunction]

lemma laguerreFunction_eq (α : ℝ) (n : ℕ) (x : ℝ) :
    laguerreFunction α n x = x ^ (α / 2) * exp (-x / 2) * normalizedGenLaguerre α n x := by
  simp only [laguerreFunction, normalizedGenLaguerre]
  ring

lemma rpow_half_mul_exp_sq (α : ℝ) {x : ℝ} (hx : 0 < x) :
    (x ^ (α / 2) * exp (-x / 2)) ^ 2 = x ^ α * exp (-x) := by
  rw [mul_pow, ← rpow_natCast, ← rpow_mul hx.le, ← exp_natCast_mul]
  push_cast
  ring_nf

lemma measurable_laguerreFunction (α : ℝ) (n : ℕ) : Measurable (laguerreFunction α n) := by
  have := Polynomial.continuous (genLaguerre α n)
  unfold laguerreFunction
  fun_prop

lemma measurable_scaledLaguerreFunction (α c : ℝ) (n : ℕ) :
    Measurable (scaledLaguerreFunction α c n) :=
  measurable_const.mul ((measurable_laguerreFunction α n).comp (measurable_const_mul c))

theorem integral_laguerreFunction_mul (hα : -1 < α) (m n : ℕ) :
    ∫ x in Ioi 0, laguerreFunction α m x * laguerreFunction α n x = if m = n then 1 else 0 := by
  rw [← integral_normalizedGenLaguerre_mul hα, integral_laguerreMeasure]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [laguerreFunction_eq, laguerreFunction_eq, ← rpow_half_mul_exp_sq α hx]
  ring

/-- **Orthonormality of the dilated Laguerre functions** on `(0, ∞)`. -/
theorem integral_scaledLaguerreFunction_mul (hα : -1 < α) (hc : 0 < c) (m n : ℕ) :
    ∫ x in Ioi 0, scaledLaguerreFunction α c m x * scaledLaguerreFunction α c n x =
      if m = n then 1 else 0 := by
  have h : ∀ x, scaledLaguerreFunction α c m x * scaledLaguerreFunction α c n x =
      c * (fun y ↦ laguerreFunction α m y * laguerreFunction α n y) (c * x) := fun x ↦ by
    simp only [scaledLaguerreFunction]
    rw [show √c * laguerreFunction α m (c * x) * (√c * laguerreFunction α n (c * x)) =
      (√c * √c) * (laguerreFunction α m (c * x) * laguerreFunction α n (c * x)) by ring,
      mul_self_sqrt hc.le]
  simp_rw [h]
  have h2 := integral_comp_mul_left_Ioi
    (fun y ↦ laguerreFunction α m y * laguerreFunction α n y) 0 hc
  rw [integral_const_mul, h2, mul_zero, smul_eq_mul, integral_laguerreFunction_mul hα,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

lemma integrableOn_laguerreFunction_sq (hα : -1 < α) (n : ℕ) :
    IntegrableOn (fun x ↦ laguerreFunction α n x ^ 2) (Ioi 0) := by
  have h := integrable_laguerreMeasure_iff.1 ((memLp_normalizedGenLaguerre hα n).integrable_sq)
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  rw [laguerreFunction_eq, mul_pow, rpow_half_mul_exp_sq α hx]

theorem memLp_scaledLaguerreFunction (hα : -1 < α) (hc : 0 < c) (n : ℕ) :
    MemLp (scaledLaguerreFunction α c n) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq (measurable_scaledLaguerreFunction α c n).aestronglyMeasurable]
  have h := ((integrableOn_Ioi_comp_mul_left_iff
    (fun x ↦ laguerreFunction α n x ^ 2) 0 hc).2 (by
      rw [mul_zero]; exact integrableOn_laguerreFunction_sq hα n)).const_mul c
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [scaledLaguerreFunction, mul_pow, sq_sqrt hc.le]

/-! ### Completeness -/

/-- The weight `(c x) ^ (α / 2) * exp (-(c x) / 2)`. -/
private def lw (α c : ℝ) (x : ℝ) : ℝ := (c * x) ^ (α / 2) * exp (-(c * x) / 2)

private lemma measurable_lw (α c : ℝ) : Measurable (lw α c) := by
  unfold lw
  fun_prop

private lemma lw_pos (hc : 0 < c) {x : ℝ} (hx : 0 < x) : 0 < lw α c x := by
  unfold lw
  have := mul_pos hc hx
  positivity

/-- `x ↦ p (c x) * (c x) ^ (α / 2) * exp (-(c x) / 2)` is in `L²(0, ∞)`. -/
private lemma memLp_eval_mul_lw (hα : -1 < α) (hc : 0 < c) (p : ℝ[X]) :
    MemLp (fun x ↦ p.eval (c * x) * lw α c x) 2 (volume.restrict (Ioi 0)) := by
  have hp := Polynomial.continuous p
  rw [memLp_two_iff_integrable_sq (by unfold lw; fun_prop)]
  have h0 := integrable_laguerreMeasure_iff.1 ((memLp_eval_laguerreMeasure hα p).integrable_sq)
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun x ↦ x ^ α * exp (-x) * p.eval x ^ 2) 0 hc).2 (by rwa [mul_zero])
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hcx : 0 < c * x := mul_pos hc hx
  simp only [lw]
  rw [show (p.eval (c * x) * ((c * x) ^ (α / 2) * exp (-(c * x) / 2))) ^ 2 =
    ((c * x) ^ (α / 2) * exp (-(c * x) / 2)) ^ 2 * p.eval (c * x) ^ 2 by ring,
    rpow_half_mul_exp_sq α hcx]

/-- `x ↦ (c x) ^ (α / 2) * exp (-(c x) / 4)` is in `L²(0, ∞)`. -/
private lemma memLp_exp_mul_lw (hα : -1 < α) (hc : 0 < c) :
    MemLp (fun x ↦ exp (c / 4 * x) * lw α c x) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq (by unfold lw; fun_prop)]
  have h0 : IntegrableOn (fun y : ℝ ↦ y ^ α * exp (-(1 / 2) * y ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hα one_pos (by norm_num)
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun y : ℝ ↦ y ^ α * exp (-(1 / 2) * y ^ (1 : ℝ))) 0 hc).2 (by rwa [mul_zero])
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hcx : 0 < c * x := mul_pos hc hx
  simp only [lw, rpow_one]
  rw [show (exp (c / 4 * x) * ((c * x) ^ (α / 2) * exp (-(c * x) / 2))) ^ 2 =
    ((c * x) ^ (α / 2) * exp (-(c * x) / 2)) ^ 2 * exp (c / 4 * x) ^ 2 by ring,
    rpow_half_mul_exp_sq α hcx, ← exp_natCast_mul, mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Completeness of the dilated Laguerre functions**: for `α > -1` and `c > 0`, a function in
`L²((0, ∞), dx)` orthogonal to every `√c * ℓ_n^{(α)}(c x)` vanishes almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_scaledLaguerreFunction_mul_eq_zero (hα : -1 < α)
    (hc : 0 < c) {v : ℝ → 𝕜} (hv : MemLp v 2 (volume.restrict (Ioi 0)))
    (h : ∀ n, ∫ x in Ioi 0, (scaledLaguerreFunction α c n x : 𝕜) * v x = 0) :
    v =ᵐ[volume.restrict (Ioi 0)] 0 := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ[X] → 𝕜 := fun p ↦ ∫ x in Ioi 0, ((p.eval (c * x) * lw α c x : ℝ) : 𝕜) * v x
  have hint : ∀ p : ℝ[X], Integrable (fun x ↦ ((p.eval (c * x) * lw α c x : ℝ) : 𝕜) * v x) μ :=
    fun p ↦ (memLp_eval_mul_lw hα hc p).ofReal.integrable_mul hv
  have hL : ∀ n, Φ (genLaguerre α n) = 0 := by
    intro n
    have hne : (√c * √(n ! / Gamma (α + n + 1)) : ℝ) ≠ 0 := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      have := Gamma_pos_of_pos (by linarith : 0 < α + n + 1)
      have := n.factorial_pos
      positivity
    have h' := h n
    have hrw : ∀ x, (scaledLaguerreFunction α c n x : 𝕜) * v x =
        ((√c * √(n ! / Gamma (α + n + 1)) : ℝ) : 𝕜) *
          (((genLaguerre α n).eval (c * x) * lw α c x : ℝ) * v x) := fun x ↦ by
      simp only [scaledLaguerreFunction, laguerreFunction, lw]
      push_cast
      ring
    simp_rw [hrw] at h'
    rw [integral_const_mul] at h'
    exact (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hne)
  have hΦ : ∀ p, Φ p = 0 := by
    intro p
    induction mem_span_range_genLaguerre α p using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact hL n
    | zero => simp [Φ]
    | add p q _ _ hp hq =>
      have : ∀ x, (((p + q).eval (c * x) * lw α c x : ℝ) : 𝕜) * v x =
          ((p.eval (c * x) * lw α c x : ℝ) : 𝕜) * v x +
            ((q.eval (c * x) * lw α c x : ℝ) : 𝕜) * v x := fun x ↦ by
        simp only [eval_add]
        push_cast
        ring
      simp only [Φ] at hp hq ⊢
      simp_rw [this]
      rw [integral_add (hint p) (hint q), hp, hq, add_zero]
    | smul a p _ hp =>
      have : ∀ x, (((a • p).eval (c * x) * lw α c x : ℝ) : 𝕜) * v x =
          (a : 𝕜) * (((p.eval (c * x) * lw α c x : ℝ) : 𝕜) * v x) := fun x ↦ by
        simp only [eval_smul, smul_eq_mul]
        push_cast
        ring
      simp only [Φ] at hp ⊢
      simp_rw [this]
      rw [integral_const_mul, hp, mul_zero]
  -- `u = lw • v` has vanishing moments and exponential integrability
  set u : ℝ → 𝕜 := fun x ↦ (lw α c x : 𝕜) * v x
  have hmom : ∀ k : ℕ, ∫ x in Ioi 0, x ^ k • u x = 0 := by
    intro k
    have h0 := hΦ (X ^ k)
    simp only [Φ, eval_pow, eval_X, mul_pow] at h0
    have : ∀ x, ((c ^ k * x ^ k * lw α c x : ℝ) : 𝕜) * v x = ((c ^ k : ℝ) : 𝕜) * (x ^ k • u x) :=
      fun x ↦ by
        simp only [u, RCLike.real_smul_eq_coe_mul]
        push_cast
        ring
    simp_rw [this] at h0
    rw [integral_const_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast pow_ne_zero k hc.ne')
  have hexp : IntegrableOn (fun x ↦ exp (c / 4 * x) • u x) (Ioi 0) := by
    refine ((memLp_exp_mul_lw hα hc).ofReal.integrable_mul hv).congr (ae_of_all _ fun x ↦ ?_)
    simp only [u, RCLike.real_smul_eq_coe_mul, Pi.mul_apply]
    push_cast
    ring
  have hu := MeasureTheory.ae_eq_zero_of_forall_setIntegral_Ioi_pow_smul_eq_zero
    (by positivity : 0 < c / 4) hexp hmom
  filter_upwards [hu, ae_restrict_mem measurableSet_Ioi] with x hx hx0
  have : (lw α c x : 𝕜) ≠ 0 := by exact_mod_cast (lw_pos hc hx0).ne'
  exact (mul_eq_zero.1 hx).resolve_left this

/-! ### The Laguerre-function Hilbert basis of `L²((0, ∞))` -/

/-- `√c * ℓ_n^{(α)}(c x)` as an element of `L²((0, ∞); 𝕜)`. -/
def laguerreFunctionLp (hα : -1 < α) (hc : 0 < c) (n : ℕ) :
    Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_scaledLaguerreFunction hα hc n).ofReal.toLp _

lemma coeFn_laguerreFunctionLp (hα : -1 < α) (hc : 0 < c) (n : ℕ) :
    laguerreFunctionLp 𝕜 hα hc n =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (scaledLaguerreFunction α c n x : 𝕜) :=
  MemLp.coeFn_toLp _

theorem inner_laguerreFunctionLp (hα : -1 < α) (hc : 0 < c) (m n : ℕ) :
    inner 𝕜 (laguerreFunctionLp 𝕜 hα hc m) (laguerreFunctionLp 𝕜 hα hc n) =
      if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have : ∫ x in Ioi 0, inner 𝕜 ((laguerreFunctionLp 𝕜 hα hc m) x)
      ((laguerreFunctionLp 𝕜 hα hc n) x) =
      ∫ x in Ioi 0, ((scaledLaguerreFunction α c m x * scaledLaguerreFunction α c n x : ℝ) : 𝕜) :=
    integral_congr_ae (by
      filter_upwards [coeFn_laguerreFunctionLp 𝕜 hα hc m, coeFn_laguerreFunctionLp 𝕜 hα hc n]
        with x hm hn
      rw [hm, hn, RCLike.inner_apply, RCLike.conj_ofReal]
      push_cast
      ring)
  rw [this, integral_ofReal, integral_scaledLaguerreFunction_mul hα hc]
  split_ifs <;> simp

theorem orthonormal_laguerreFunctionLp (hα : -1 < α) (hc : 0 < c) :
    Orthonormal 𝕜 (laguerreFunctionLp 𝕜 hα hc) :=
  orthonormal_iff_ite.2 (inner_laguerreFunctionLp 𝕜 hα hc)

theorem orthogonal_span_laguerreFunctionLp (hα : -1 < α) (hc : 0 < c) :
    (Submodule.span 𝕜 (Set.range (laguerreFunctionLp 𝕜 hα hc)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  refine Lp.eq_zero_iff_ae_eq_zero.2
    (ae_eq_zero_of_forall_integral_scaledLaguerreFunction_mul_eq_zero 𝕜 hα hc (Lp.memLp v)
      fun n ↦ ?_)
  have h0 := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self n)) hv
  rw [L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_laguerreFunctionLp 𝕜 hα hc n] with x hx
  rw [hx, RCLike.inner_apply, RCLike.conj_ofReal]
  ring

/-- **The Laguerre-function Hilbert basis**: for `α > -1` and `c > 0`, the functions
`√c * ℓ_n^{(α)}(c x)` form a Hilbert basis of `L²((0, ∞), dx)` over any `RCLike` field. -/
def laguerreFunctionHilbertBasis (hα : -1 < α) (hc : 0 < c) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_laguerreFunctionLp 𝕜 hα hc)
    (orthogonal_span_laguerreFunctionLp 𝕜 hα hc)

@[simp]
theorem coe_laguerreFunctionHilbertBasis (hα : -1 < α) (hc : 0 < c) :
    ⇑(laguerreFunctionHilbertBasis 𝕜 hα hc) = laguerreFunctionLp 𝕜 hα hc :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end Polynomial
