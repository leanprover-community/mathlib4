/-
Copyright (c) 2026 Loreto Parisi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Loreto Parisi
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Laguerre.Orthogonal
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Completeness of the generalized Laguerre polynomials

For real `α > -1`, the generalized Laguerre polynomials `genLaguerre α n` are complete in
`L²((0, ∞), x ^ α * exp (-x) dx)`: a square-integrable function orthogonal to all of them vanishes
almost everywhere. Consequently the normalized polynomials `√(n! / Γ(α + n + 1)) L_n^{(α)}` form a
Hilbert basis of this space.

## Main definitions

* `Polynomial.genLaguerreLp hα n`: the normalized Laguerre polynomial as an element of
  `Lp ℝ 2 (laguerreMeasure α)`.
* `Polynomial.genLaguerreHilbertBasis hα`: the corresponding `HilbertBasis ℕ ℝ _`.

## Main results

* `Polynomial.ae_eq_zero_of_forall_integral_mul_genLaguerre_eq_zero`: completeness, stated for
  `f` in `L²(laguerreMeasure α)`.
* `Polynomial.ae_eq_zero_of_forall_setIntegral_mul_genLaguerre_eq_zero`: the same statement
  written with integrals over `Ioi 0` against the weight `x ^ α * exp (-x)`.
* `Polynomial.orthonormal_genLaguerreLp`, `Polynomial.orthogonal_span_genLaguerreLp`,
  `Polynomial.coe_genLaguerreHilbertBasis`.

## Implementation notes

The proof avoids Fourier or Laplace transforms. If `f ∈ L²` is orthogonal to all polynomials,
then by dominated convergence (expanding `exp (-x / 4)` in its Taylor series, which converges in
`L²` against functions already known to be orthogonal to `f`) it is orthogonal to
`x ^ k * exp (-(m / 4) * x)` for all `k m : ℕ`. Writing a continuous compactly supported `g` as
`u * H u` with `u = exp (-x / 4) ∈ (0, 1]`, the Weierstrass approximation theorem applied to `H`
shows that `f` is orthogonal to `g`. Finally a locally integrable function orthogonal to all
smooth compactly supported functions vanishes almost everywhere
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Real Filter Topology

open scoped Nat ENNReal NNReal

namespace Polynomial

variable {α : ℝ}

/-! ### Integrability of `x ^ k * exp (c * x)` -/

lemma integrable_pow_mul_exp_laguerreMeasure (hα : -1 < α) (k : ℕ) {c : ℝ} (hc : c < 1) :
    Integrable (fun x : ℝ ↦ x ^ k * exp (c * x)) (laguerreMeasure α) := by
  rw [integrable_laguerreMeasure_iff]
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := α + k) (p := 1) (b := 1 - c)
    (by linarith) one_pos (by linarith)).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [rpow_one, rpow_add hx, rpow_natCast, show -(1 - c) * x = -x + c * x by ring, exp_add]
  ring

lemma memLp_pow_mul_exp_laguerreMeasure (hα : -1 < α) (k : ℕ) {c : ℝ} (hc : c < 1 / 2) :
    MemLp (fun x : ℝ ↦ x ^ k * exp (c * x)) 2 (laguerreMeasure α) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine (integrable_pow_mul_exp_laguerreMeasure hα (2 * k) (c := 2 * c) (by linarith)).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [mul_pow, ← pow_mul, ← exp_natCast_mul]
  push_cast
  ring_nf

lemma memLp_eval_laguerreMeasure (hα : -1 < α) (p : ℝ[X]) :
    MemLp (fun x ↦ p.eval x) 2 (laguerreMeasure α) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  exact (integrable_eval_laguerreMeasure hα (p ^ 2)).congr (ae_of_all _ fun x ↦ by simp)

variable {f : ℝ → ℝ}

lemma integrable_mul_pow_mul_exp (hα : -1 < α) (hf : MemLp f 2 (laguerreMeasure α)) (k : ℕ)
    {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x ↦ f x * (x ^ k * exp (c * x))) (laguerreMeasure α) :=
  hf.integrable_mul (memLp_pow_mul_exp_laguerreMeasure hα k hc)

lemma integrable_mul_eval (hα : -1 < α) (hf : MemLp f 2 (laguerreMeasure α)) (p : ℝ[X]) :
    Integrable (fun x ↦ f x * p.eval x) (laguerreMeasure α) :=
  hf.integrable_mul (memLp_eval_laguerreMeasure hα p)

/-! ### Step 1: orthogonality to all polynomials -/

lemma integral_mul_eval_eq_zero (hα : -1 < α) (hf : MemLp f 2 (laguerreMeasure α))
    (h : ∀ n, ∫ x, f x * (genLaguerre α n).eval x ∂laguerreMeasure α = 0) (p : ℝ[X]) :
    ∫ x, f x * p.eval x ∂laguerreMeasure α = 0 := by
  suffices H : ∀ d, ∀ p : ℝ[X], (∀ N, d ≤ N → p.coeff N = 0) →
      ∫ x, f x * p.eval x ∂laguerreMeasure α = 0 from
    H _ p fun N hN ↦ coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hN)
  intro d
  induction d with
  | zero =>
    intro p hp
    have : p = 0 := by
      ext N
      simpa using hp N (Nat.zero_le N)
    simp [this]
  | succ d ih =>
    intro p hp
    set c := p.coeff d / (genLaguerre α d).coeff d
    have hL : (genLaguerre α d).coeff d ≠ 0 := by
      rw [coeff_genLaguerre_self]
      exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast d.factorial_ne_zero)
    have hq : ∀ N, d ≤ N → (p - C c * genLaguerre α d).coeff N = 0 := by
      intro N hN
      rw [coeff_sub, coeff_C_mul]
      rcases hN.lt_or_eq with hN | rfl
      · rw [hp N hN, coeff_genLaguerre_of_lt _ hN, mul_zero, sub_zero]
      · simp only [c]
        rw [div_mul_cancel₀ _ hL, sub_self]
    have h1 := ih _ hq
    have hsplit : ∀ x, f x * p.eval x =
        f x * (p - C c * genLaguerre α d).eval x + c * (f x * (genLaguerre α d).eval x) := by
      intro x
      simp only [eval_sub, eval_mul, eval_C]
      ring
    simp_rw [hsplit]
    rw [integral_add (integrable_mul_eval hα hf _) ((integrable_mul_eval hα hf _).const_mul c),
      integral_const_mul, h1, h d, mul_zero, add_zero]

/-! ### Step 2: orthogonality to `x ^ k * exp (-(m / 4) * x)` -/

private lemma hasSum_pow_div_factorial (x : ℝ) : HasSum (fun n ↦ x ^ n / n !) (exp x) := by
  rw [exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma integral_mul_pow_mul_exp_eq_zero (hα : -1 < α) (hf : MemLp f 2 (laguerreMeasure α))
    (h : ∀ n, ∫ x, f x * (genLaguerre α n).eval x ∂laguerreMeasure α = 0) (m k : ℕ) :
    ∫ x, f x * (x ^ k * exp (-(m / 4) * x)) ∂laguerreMeasure α = 0 := by
  induction m generalizing k with
  | zero =>
    simpa using integral_mul_eval_eq_zero hα hf h (X ^ k)
  | succ m ih =>
    set c : ℝ := m / 4
    have hc : 0 ≤ c := by positivity
    -- partial sums of `exp (-x / 4)`
    let F : ℕ → ℝ → ℝ := fun N x ↦
      f x * (x ^ k * exp (-c * x) * ∑ j ∈ range N, (-x / 4) ^ j / j !)
    have hF : ∀ N, ∫ x, F N x ∂laguerreMeasure α = 0 := by
      intro N
      have hrw : ∀ x, F N x = ∑ j ∈ range N,
          ((-1 / 4) ^ j / j ! : ℝ) * (f x * (x ^ (k + j) * exp (-c * x))) := by
        intro x
        simp only [F, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add, show -x / 4 = (-1 / 4) * x by ring, mul_pow]
        ring
      simp_rw [hrw]
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_mul_pow_mul_exp hα hf (k + j) (by linarith)).const_mul _]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul, show -c = -(m / 4 : ℝ) from rfl, ih, mul_zero]
    have hlim : Tendsto (fun N ↦ ∫ x, F N x ∂laguerreMeasure α) atTop
        (𝓝 (∫ x, f x * (x ^ k * exp (-c * x) * exp (-x / 4)) ∂laguerreMeasure α)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ |f x| * (x ^ k * exp ((1 / 4) * x))) (fun N ↦ ?_) ?_ (fun N ↦ ?_) ?_
      · exact (hf.aestronglyMeasurable.mul (by fun_prop))
      · exact hf.abs.integrable_mul (memLp_pow_mul_exp_laguerreMeasure hα k (by norm_num))
      · filter_upwards [ae_laguerreMeasure_pos] with x hx
        simp only [F, norm_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg (pow_nonneg hx.le k), abs_of_pos (exp_pos _)]
        have hS : |∑ j ∈ range N, (-x / 4) ^ j / j !| ≤ exp (1 / 4 * x) := calc
          |∑ j ∈ range N, (-x / 4) ^ j / j !|
              ≤ ∑ j ∈ range N, |(-x / 4) ^ j / j !| := abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ range N, (x / 4) ^ j / j ! := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_div, abs_pow, neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ x / 4),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ j !)]
          _ ≤ exp (x / 4) := sum_le_exp_of_nonneg (by positivity) N
          _ = exp (1 / 4 * x) := by ring_nf
        have he : exp (-c * x) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc x ^ k * exp (-c * x) * |∑ j ∈ range N, (-x / 4) ^ j / j !|
            ≤ x ^ k * 1 * exp (1 / 4 * x) := by gcongr
          _ = x ^ k * exp (1 / 4 * x) := by ring
      · refine ae_of_all _ fun x ↦ ?_
        exact ((hasSum_pow_div_factorial (-x / 4)).tendsto_sum_nat.const_mul _).const_mul _
    have := tendsto_nhds_unique hlim (by simp_rw [hF]; exact tendsto_const_nhds)
    convert this using 3 with x
    rw [mul_assoc, ← exp_add, show c = (m : ℝ) / 4 from rfl]
    push_cast
    ring_nf

/-! ### Step 3: orthogonality to continuous compactly supported functions -/

lemma integral_mul_eq_zero_of_hasCompactSupport (hα : -1 < α)
    (hf : MemLp f 2 (laguerreMeasure α))
    (h : ∀ n, ∫ x, f x * (genLaguerre α n).eval x ∂laguerreMeasure α = 0) {g : ℝ → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, f x * g x ∂laguerreMeasure α = 0 := by
  have := isFiniteMeasure_laguerreMeasure hα
  have hexp : ∀ m : ℕ, ∫ x, f x * exp (-(m / 4) * x) ∂laguerreMeasure α = 0 := fun m ↦ by
    simpa using integral_mul_pow_mul_exp_eq_zero hα hf h m 0
  have hint : ∀ m : ℕ, Integrable (fun x ↦ f x * exp (-(m / 4) * x)) (laguerreMeasure α) :=
    fun m ↦ by
      have : (0 : ℝ) ≤ m / 4 := by positivity
      simpa using integrable_mul_pow_mul_exp hα hf 0 (c := -(m / 4)) (by linarith)
  obtain ⟨R, hR⟩ := hgc.isCompact.bddAbove
  have hgR : ∀ x, R < x → g x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (not_lt.2 (hR hmem)) hx
  -- `H` is `g` read in the variable `u = exp (-x / 4)`, divided by `u`
  let H : ℝ → ℝ := fun u ↦ if 0 < u then g (-4 * log u) / u else 0
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro u
    rcases lt_or_ge 0 u with hu | hu
    · have : ContinuousAt (fun u ↦ g (-4 * log u) / u) u :=
        (hg.continuousAt.comp (continuousAt_const.mul (continuousAt_log hu.ne'))).div
          continuousAt_id hu.ne'
      exact this.congr (eventually_of_mem (Ioi_mem_nhds hu) fun v hv ↦ (ite_eq_left hv).symm)
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) u).congr (eventually_of_mem
        (Iio_mem_nhds (lt_of_le_of_lt hu (exp_pos (-R / 4)))) fun v hv ↦ ?_)
      simp only [H]
      split_ifs with hv0
      · rw [hgR, zero_div]
        have : log v < -R / 4 := by
          rw [← log_exp (-R / 4)]
          exact log_lt_log hv0 hv
        linarith
      · rfl
  have hHx : ∀ x : ℝ, exp (-(1 / 4) * x) * H (exp (-(1 / 4) * x)) = g x := by
    intro x
    simp only [H, exp_pos, ite_true, log_exp]
    rw [mul_div_cancel₀ _ (exp_pos _).ne']
    congr 1
    ring
  set M := ∫ x, |f x| * exp (-(1 / 4) * x) ∂laguerreMeasure α
  have hMint : Integrable (fun x ↦ |f x| * exp (-(1 / 4) * x)) (laguerreMeasure α) := by
    simpa using integrable_mul_pow_mul_exp hα hf.abs 0 (c := -(1 / 4)) (by norm_num)
  have hfg : Integrable (fun x ↦ f x * g x) (laguerreMeasure α) :=
    (hf.integrable one_le_two).mul_of_top_left (hg.memLp_top_of_hasCompactSupport hgc _)
  have key : ∀ ε > 0, |∫ x, f x * g x ∂laguerreMeasure α| ≤ ε * M := by
    intro ε hε
    obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 H hH.continuousOn ε hε
    let P : ℝ → ℝ := fun x ↦ exp (-(1 / 4) * x) * Q.eval (exp (-(1 / 4) * x))
    have hPexp : ∀ x, f x * P x = ∑ i ∈ range (Q.natDegree + 1),
        Q.coeff i * (f x * exp (-(((i + 1 : ℕ) : ℝ) / 4) * x)) := by
      intro x
      simp only [P, eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show exp (-(((i + 1 : ℕ) : ℝ) / 4) * x) = exp (-(1 / 4) * x) ^ (i + 1) by
        rw [← exp_natCast_mul]; congr 1; push_cast; ring]
      ring
    have hPint : Integrable (fun x ↦ f x * P x) (laguerreMeasure α) := by
      simp_rw [hPexp]
      exact integrable_finsetSum _ fun i _ ↦ (hint (i + 1)).const_mul _
    have hP : ∫ x, f x * P x ∂laguerreMeasure α = 0 := by
      simp_rw [hPexp]
      rw [integral_finsetSum _ fun i _ ↦ (hint (i + 1)).const_mul _]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hexp, mul_zero]
    have hbound : ∀ᵐ x ∂laguerreMeasure α,
        ‖f x * g x - f x * P x‖ ≤ ε * (|f x| * exp (-(1 / 4) * x)) := by
      filter_upwards [ae_laguerreMeasure_pos] with x hx
      have he0 : 0 < exp (-(1 / 4) * x) := exp_pos _
      have he1 : exp (-(1 / 4) * x) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have hQx := hQ _ ⟨he0.le, he1⟩
      rw [← hHx x, Real.norm_eq_abs, ← mul_sub, abs_mul]
      simp only [P]
      rw [← mul_sub, abs_mul, abs_of_pos he0, abs_sub_comm]
      have : |f x| * (exp (-(1 / 4) * x) * |eval (exp (-(1 / 4) * x)) Q - H (exp (-(1 / 4) * x))|)
          ≤ |f x| * (exp (-(1 / 4) * x) * ε) := by gcongr
      linarith
    calc |∫ x, f x * g x ∂laguerreMeasure α|
        = ‖∫ x, (f x * g x - f x * P x) ∂laguerreMeasure α‖ := by
          rw [integral_sub hfg hPint, hP, sub_zero, Real.norm_eq_abs]
      _ ≤ ∫ x, ε * (|f x| * exp (-(1 / 4) * x)) ∂laguerreMeasure α :=
          norm_integral_le_of_norm_le (hMint.const_mul ε) hbound
      _ = ε * M := integral_const_mul _ _
  by_contra hI
  have hM : 0 ≤ M := integral_nonneg fun x ↦ by positivity
  have hIpos : 0 < |∫ x, f x * g x ∂laguerreMeasure α| := abs_pos.2 hI
  have := key (|∫ x, f x * g x ∂laguerreMeasure α| / (2 * (M + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

/-! ### Completeness -/

/-- **Completeness of the generalized Laguerre polynomials**: for `α > -1`, a function in
`L²((0, ∞), x ^ α * exp (-x) dx)` which is orthogonal to every `L_n^{(α)}` vanishes almost
everywhere. -/
theorem ae_eq_zero_of_forall_integral_mul_genLaguerre_eq_zero (hα : -1 < α)
    (hf : MemLp f 2 (laguerreMeasure α))
    (h : ∀ n, ∫ x, f x * (genLaguerre α n).eval x ∂laguerreMeasure α = 0) :
    f =ᵐ[laguerreMeasure α] 0 := by
  have hF : IntegrableOn (fun x ↦ x ^ α * exp (-x) * f x) (Ioi 0) :=
    integrable_laguerreMeasure_iff.1 (haveI := isFiniteMeasure_laguerreMeasure hα;
      hf.integrable one_le_two)
  have h4 := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    hF.locallyIntegrableOn fun g hg hgc hgU ↦ by
      have h0 : ∀ x ∉ Ioi (0 : ℝ), g x • (x ^ α * exp (-x) * f x) = 0 := fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hgU hmem), zero_smul]
      have h1 := integral_mul_eq_zero_of_hasCompactSupport hα hf h hg.continuous hgc
      rw [integral_laguerreMeasure] at h1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
      refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans h1
      rw [smul_eq_mul]
      ring
  have hac : laguerreMeasure α ≪ volume :=
    laguerreMeasure_absolutelyContinuous.trans
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_le_self (μ := volume) (s := Ioi (0 : ℝ))))
  filter_upwards [hac.ae_le h4, ae_laguerreMeasure_pos] with x h1 h2
  exact (mul_eq_zero.1 (h1 h2)).resolve_left (by positivity)

/-- **Completeness of the generalized Laguerre polynomials**, with integrals over `(0, ∞)`: for
`α > -1`, if `∫₀^∞ x ^ α * exp (-x) * f x ^ 2 < ∞` and
`∫₀^∞ x ^ α * exp (-x) * f x * L_n^{(α)}(x) = 0` for all `n`, then `f = 0` almost everywhere
on `(0, ∞)`. -/
theorem ae_eq_zero_of_forall_setIntegral_mul_genLaguerre_eq_zero (hα : -1 < α)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf2 : IntegrableOn (fun x ↦ x ^ α * exp (-x) * f x ^ 2) (Ioi 0))
    (h : ∀ n, ∫ x in Ioi 0, x ^ α * exp (-x) * (f x * (genLaguerre α n).eval x) = 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hf : MemLp f 2 (laguerreMeasure α) :=
    (memLp_two_iff_integrable_sq (hfm.mono_ac laguerreMeasure_absolutelyContinuous)).2
      (integrable_laguerreMeasure_iff.2 hf2)
  exact ae_restrict_Ioi_of_ae_laguerreMeasure
    (ae_eq_zero_of_forall_integral_mul_genLaguerre_eq_zero hα hf fun n ↦ by
      rw [integral_laguerreMeasure]
      exact h n)

/-! ### The Laguerre Hilbert basis of `L²((0, ∞), x ^ α * exp (-x) dx)` -/

/-- The normalized generalized Laguerre polynomial `√(n! / Γ(α + n + 1)) * L_n^{(α)}`. -/
def normalizedGenLaguerre (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(n ! / Gamma (α + n + 1)) * (genLaguerre α n).eval x

lemma memLp_normalizedGenLaguerre (hα : -1 < α) (n : ℕ) :
    MemLp (normalizedGenLaguerre α n) 2 (laguerreMeasure α) :=
  (memLp_eval_laguerreMeasure hα _).const_mul _

/-- The normalized generalized Laguerre polynomials, orthonormal in
`L²((0, ∞), x ^ α * exp (-x) dx)` (see `Polynomial.orthonormal_genLaguerreLp`). -/
def genLaguerreLp (hα : -1 < α) (n : ℕ) : Lp ℝ 2 (laguerreMeasure α) :=
  (memLp_normalizedGenLaguerre hα n).toLp _

lemma coeFn_genLaguerreLp (hα : -1 < α) (n : ℕ) :
    genLaguerreLp hα n =ᵐ[laguerreMeasure α] normalizedGenLaguerre α n :=
  MemLp.coeFn_toLp _

private lemma sqrt_factorial_div_Gamma_ne_zero (hα : -1 < α) (n : ℕ) :
    √(n ! / Gamma (α + n + 1)) ≠ 0 := by
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have := Gamma_pos_of_pos (by linarith : 0 < α + n + 1)
  positivity

theorem integral_normalizedGenLaguerre_mul (hα : -1 < α) (m n : ℕ) :
    ∫ x, normalizedGenLaguerre α m x * normalizedGenLaguerre α n x ∂laguerreMeasure α =
      if m = n then 1 else 0 := by
  have hrw : ∀ x, normalizedGenLaguerre α m x * normalizedGenLaguerre α n x =
      (√(m ! / Gamma (α + m + 1)) * √(n ! / Gamma (α + n + 1))) *
        ((genLaguerre α m).eval x * (genLaguerre α n).eval x) := fun x ↦ by
    simp only [normalizedGenLaguerre]
    ring
  simp_rw [hrw]
  rw [integral_const_mul, integral_genLaguerre_mul_genLaguerre hα]
  split_ifs with h
  · subst h
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    have hG := Gamma_pos_of_pos (by linarith : 0 < α + m + 1)
    rw [Real.mul_self_sqrt (by positivity)]
    have := m.factorial_ne_zero
    field_simp
  · rw [mul_zero]

theorem inner_genLaguerreLp (hα : -1 < α) (m n : ℕ) :
    inner ℝ (genLaguerreLp hα m) (genLaguerreLp hα n) = if m = n then 1 else 0 := by
  rw [L2.inner_def, ← integral_normalizedGenLaguerre_mul hα]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_genLaguerreLp hα m, coeFn_genLaguerreLp hα n] with x hm hn
  simp [hm, hn, mul_comm]

theorem orthonormal_genLaguerreLp (hα : -1 < α) : Orthonormal ℝ (genLaguerreLp hα) :=
  orthonormal_iff_ite.2 (inner_genLaguerreLp hα)

theorem orthogonal_span_genLaguerreLp (hα : -1 < α) :
    (Submodule.span ℝ (Set.range (genLaguerreLp hα)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  refine Lp.eq_zero_iff_ae_eq_zero.2
    (ae_eq_zero_of_forall_integral_mul_genLaguerre_eq_zero hα (Lp.memLp v) fun n ↦ ?_)
  have h0 := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self n)) hv
  rw [L2.inner_def] at h0
  have h1 : ∫ x, inner ℝ ((genLaguerreLp hα n) x) (v x) ∂laguerreMeasure α =
      √(n ! / Gamma (α + n + 1)) * ∫ x, v x * (genLaguerre α n).eval x ∂laguerreMeasure α := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_genLaguerreLp hα n] with x hx
    simp only [hx, normalizedGenLaguerre, RCLike.inner_apply, conj_trivial]
    ring
  rw [h1] at h0
  exact (mul_eq_zero.1 h0).resolve_left (sqrt_factorial_div_Gamma_ne_zero hα n)

/-- **The Laguerre Hilbert basis**: for `α > -1`, the normalized generalized Laguerre polynomials
`√(n! / Γ(α + n + 1)) L_n^{(α)}` form a Hilbert basis of `L²((0, ∞), x ^ α * exp (-x) dx)`. -/
def genLaguerreHilbertBasis (hα : -1 < α) : HilbertBasis ℕ ℝ (Lp ℝ 2 (laguerreMeasure α)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_genLaguerreLp hα) (orthogonal_span_genLaguerreLp hα)

@[simp]
theorem coe_genLaguerreHilbertBasis (hα : -1 < α) :
    ⇑(genLaguerreHilbertBasis hα) = genLaguerreLp hα :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end Polynomial
