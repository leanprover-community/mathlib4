/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.Analysis.Meromorphic.Complex
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

set_option doc.verso.suggestions false

/-!
# The digamma function

This file defines the (real and complex) digamma function as the logarithmic derivative of the
Gamma function and proves some basic properties.

## Main definitions

* `Real.digamma`: The digamma function of a real variable.
* `Complex.digamma`: The digamma function of a complex variable.

## Main statements

* `Real.digamma_apply_add_one`, `Complex.digamma_apply_add_one`: The digamma function satisfies
the functional equation `digamma (s + 1) = digamma s + s⁻¹`.
* `Real.digamma_apply_add_nat`, `Complex.digamma_apply_add_nat`: The iterated recurrence
  `digamma (s + n) = digamma s + ∑ k ∈ Finset.range n, (s + k)⁻¹`.
* `Real.digamma_nat_add_one`, `Complex.digamma_nat_add_one`: The digamma function at positive
integers, in terms of harmonic numbers: `digamma (n + 1) = harmonic n - eulerMascheroniConstant`.
* `Real.digamma_one_sub`, `Complex.digamma_one_sub`: Euler's reflection formula
  `digamma (1 - s) = digamma s + π * cot (π * s)`.
* `Real.digamma_two_mul`,`Complex.digamma_two_mul`: The duplication formula
  `digamma (2 * s) = (1 / 2) * (digamma s + digamma (s + 1 / 2)) + log 2`.
* `Complex.meromorphic_digamma`, `Complex.differentiableOn_digamma`: The digamma function
is meromorphic, and analytic away from non-positive integers.
* `Real.digamma_eq_gaussSeries`, `Complex.digamma_eq_gaussSeries`: Gauss' series for the digamma
function:
  `digamma s = -γ + ∑ n, (1/(n+1) - 1/(s+n))` for `s` not a non-positive integer.
* `Real.monotoneOn_digamma`: The digamma function is monotone on the positive reals.
* `Real.abs_digamma_sub_log_le`: The digamma function is asymptotic to the logarithm on the
  positive reals: `|digamma x - log x| ≤ 1 / x`.

-/

@[expose] public section

namespace Real

/-- The real digamma function, defined as the logarithmic derivative of the real
Gamma function. -/
noncomputable def digamma : ℝ → ℝ := logDeriv Gamma

theorem digamma_def : digamma = logDeriv Gamma := rfl

end Real

namespace Complex

open scoped Real

/-- The complex digamma function, defined as the logarithmic derivative of the complex Gamma
function. -/
noncomputable def digamma : ℂ → ℂ := logDeriv Gamma

theorem digamma_def : digamma = logDeriv Gamma := rfl

@[simp]
theorem digamma_zero : digamma 0 = 0 :=
  logDeriv_eq_zero_of_not_differentiableAt Gamma 0 not_differentiableAt_Gamma_zero

theorem digamma_one : digamma 1 = - Real.eulerMascheroniConstant := by
  rw [digamma_def, logDeriv_apply, hasDerivAt_Gamma_one.deriv, Gamma_one, div_one]

theorem digamma_one_half : digamma (1 / 2) = - 2 * log 2 - Real.eulerMascheroniConstant := by
  rw [digamma_def, logDeriv_apply, hasDerivAt_Gamma_one_half.deriv, add_comm, Gamma_one_half_eq,
    neg_mul, ← mul_neg, neg_add', Real.sqrt_eq_rpow, ofReal_cpow Real.pi_nonneg]
  simp

theorem digamma_apply_add_one (s : ℂ) (hs : ∀ m : ℕ, s ≠ - m) :
    digamma (s + 1) = digamma s + s⁻¹ := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  rw [digamma_def, logDeriv_apply, logDeriv_apply, deriv_Gamma_add_one s hs0, Gamma_add_one s hs0,
    add_div, div_mul_cancel_right₀ (Gamma_ne_zero hs), mul_div_mul_left _ _ hs0, add_comm]

/-- **The iterated digamma recurrence** `ψ(s + n) = ψ(s) + ∑_{k < n} 1 / (s + k)`, for
`s ∉ {0, -1, -2, …}`. Proved by induction from `digamma_apply_add_one`. -/
theorem digamma_apply_add_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) :
    digamma (s + n) = digamma s + ∑ k ∈ .range n, (s + k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn (m : ℕ) : s + (n : ℂ) ≠ -(m : ℂ) := fun h ↦
      hs (m + n) (by push_cast at h ⊢; linear_combination h)
    rw [show s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 by push_cast; ring,
      digamma_apply_add_one _ hsn, ih, Finset.sum_range_succ]
    ring

open scoped ComplexOrder in
/-- The digamma function at a positive integer, in terms of harmonic numbers. -/
theorem digamma_nat_add_one (n : ℕ) :
    digamma (n + 1) = harmonic n - Real.eulerMascheroniConstant := by
  rw [add_comm _ 1, digamma_apply_add_nat (by grind) n, digamma_one, harmonic]
  push_cast [add_comm (1 : ℂ)]
  ring

open scoped Real in
/-- **Euler's reflection formula for the digamma function**:
`ψ (1 - s) = ψ s + π * cot (π * s)` for `s` not an integer. -/
theorem digamma_one_sub {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    digamma (1 - s) = digamma s + π * cot (π * s) := by
  -- The idea is to apply `logDeriv` to both sides of `Gamma_mul_Gamma_one_sub`. This produces
  -- side conditions, which the two `have`s below allow the `<;> try ...` line to discharge.
  have (m : ℕ) : s ≠ -m := by simpa using hs (-m)
  have (m : ℕ) : 1 - s ≠ -m := fun _ ↦ hs (1 + m) (by push_cast; grind)
  have := congr(logDeriv $(funext Gamma_mul_Gamma_one_sub) s)
  rw [logDeriv_fun_mul, logDeriv_fun_div, ← Function.comp_def Gamma, ← Function.comp_def sin,
    logDeriv_comp, logDeriv_comp] at this <;>
    try first | fun_prop | grind [sin_eq_zero_iff, ofReal_ne_zero, Real.pi_ne_zero]
  simp [digamma_def] at this ⊢
  grind

@[fun_prop]
theorem meromorphic_digamma : Meromorphic digamma :=
  Meromorphic.Gamma.logDeriv

/-- If `g` has derivative `a` at `s`, then the logarithmic derivative of `Gamma ∘ g` at `s` is
`a * digamma (g s)`. -/
theorem _root_.HasDerivAt.logDeriv_Gamma {g : ℂ → ℂ} {a s : ℂ} (hg : HasDerivAt g a s)
    (h : ∀ m : ℕ, g s ≠ -(m : ℂ)) :
    logDeriv (fun z ↦ Gamma (g z)) s = a * digamma (g s) := by
  rw [show (fun z ↦ Gamma (g z)) = Gamma ∘ g from rfl,
    logDeriv_comp (differentiableAt_Gamma _ h) hg.differentiableAt, hg.deriv, digamma_def]
  exact mul_comm _ _

/-- **The digamma duplication formula** `ψ(2s) = ½(ψ(s) + ψ(s + ½)) + log 2`, for
`2s ∉ {0, -1, -2, …}`, which is equivalent to `s` and `s + ½` both avoiding the poles of `ψ`.
Proved from Legendre's doubling `Complex.Gamma_mul_Gamma_add_half` by taking logarithmic
derivatives. -/
theorem digamma_two_mul {s : ℂ} (hs : ∀ m : ℕ, 2 * s ≠ -(m : ℂ)) :
    digamma (2 * s) = (1 / 2) * (digamma s + digamma (s + 1 / 2)) + log 2 := by
  have hs₀ (m : ℕ) : s ≠ -(m : ℂ) := fun h ↦
    hs (2 * m) (by push_cast; linear_combination 2 * h)
  have hs₁ (m : ℕ) : s + 1 / 2 ≠ -(m : ℂ) := fun h ↦
    hs (2 * m + 1) (by push_cast; linear_combination 2 * h)
  have hpow : (2 : ℂ) ^ (1 - 2 * s) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hd2 := hasDerivAt_id' s |>.const_mul 2 |>.const_sub 1 |>.const_cpow <|
    .inl (by norm_num : (2 : ℂ) ≠ 0)
  -- take logarithmic derivatives of Legendre's formula `Γ(s) Γ(s + 1/2) = Γ(2s) 2^(1-2s) √π`
  suffices key : digamma s + digamma (s + 1 / 2) = 2 * digamma (2 * s) - 2 * log 2 by
    linear_combination (-1 / 2 : ℂ) * key
  calc
    digamma s + digamma (s + 1 / 2) = logDeriv (fun z ↦ Gamma z * Gamma (z + 1 / 2)) s := by
      rw [logDeriv_fun_mul (g := fun z ↦ Gamma (z + 1 / 2)) s (Gamma_ne_zero hs₀)
        (Gamma_ne_zero hs₁) (by fun_prop) (by fun_prop),
        ((hasDerivAt_id' s).add_const (1 / 2)).logDeriv_Gamma hs₁, ← digamma_def]
      ring
    _ = logDeriv (fun z ↦ Gamma (2 * z) * (2 : ℂ) ^ (1 - 2 * z) * (√π : ℂ)) s := by
      rw [funext Gamma_mul_Gamma_add_half]
    _ = 2 * digamma (2 * s) - 2 * log 2 := by
      rw [logDeriv_mul_const s (√π : ℂ) (by grind [ofReal_eq_zero, Real.pi_pos]),
        logDeriv_fun_mul (f := fun z ↦ Gamma (2 * z)) s
          (Gamma_ne_zero hs) hpow (by fun_prop) (by fun_prop),
        ((hasDerivAt_id' s).const_mul 2).logDeriv_Gamma hs, mul_one, sub_eq_add_neg]
      congr! 1
      rw [logDeriv_apply, hd2.deriv, div_eq_iff hpow]
      ring

/-- **`Complex.digamma` agrees with `Real.digamma` along the reals.** -/
theorem digamma_ofReal {x : ℝ} : digamma x = x.digamma := by
  by_cases hx : ∀ m : ℕ, x ≠ -m
  · rw [Real.digamma_def, digamma_def, ← logDeriv_comp_ofReal]
    · convert logDeriv_ofReal_comp (x.differentiableAt_Gamma hx)
      grind [Gamma_ofReal]
    · exact differentiableAt_Gamma _ (mod_cast hx ·)
  · simp only [not_forall, ne_eq, not_not] at hx
    obtain ⟨m, rfl⟩ := hx
    simp [Real.digamma_def, digamma_def, logDeriv_eq_zero_of_not_differentiableAt _ _
      (Real.not_differentiableAt_Gamma_neg_nat m),
      logDeriv_eq_zero_of_not_differentiableAt _ _ (not_differentiableAt_Gamma_neg_nat m)]

theorem digamma_eq_re {x : ℝ} : x.digamma = (digamma x).re := by simp [digamma_ofReal]

end Complex

namespace Real

open Complex Filter Set
open scoped Topology

variable {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) (n : ℕ)

@[simp]
theorem digamma_zero : digamma 0 = 0 := by simpa using (digamma_ofReal (x := 0)).symm

theorem digamma_one : digamma 1 = - Real.eulerMascheroniConstant := by
  simpa [Complex.digamma_one, ← ofReal_neg] using (digamma_ofReal (x := 1)).symm

theorem digamma_one_half : digamma (1 / 2) = - 2 * log 2 - Real.eulerMascheroniConstant := by
  rw [← Complex.ofReal_inj]; push_cast
  simp [← digamma_ofReal, -one_div, Complex.digamma_one_half]

include hx in
theorem differentiableAt_log_Gamma : DifferentiableAt ℝ (·.Gamma.log) x :=
  (differentiableAt_log (Gamma_ne_zero hx)).comp x (differentiableAt_Gamma hx)

theorem monotoneOn_deriv_log_Gamma : MonotoneOn (deriv (·.Gamma.log)) (Ioi (0 : ℝ)) :=
  convexOn_log_Gamma.monotoneOn_deriv fun _ hx ↦
    differentiableAt_log_Gamma (ne_neg_natCast_of_pos hx)

include hx in
theorem digamma_eq_deriv_log_Gamma : digamma x = deriv (·.Gamma.log) x := by
  rw [digamma_def]
  exact (deriv_log_comp_eq_logDeriv (differentiableAt_Gamma hx) (Gamma_ne_zero hx)).symm

include hx in
theorem digamma_apply_add_one : digamma (x + 1) = digamma x + x⁻¹ := by
  rw [← Complex.ofReal_inj]; push_cast
  convert Complex.digamma_apply_add_one x (mod_cast hx) <;> simp [← digamma_ofReal]

include hx in
theorem digamma_apply_add_nat : digamma (x + n) = digamma x + ∑ k ∈ .range n, (x + k)⁻¹ := by
  rw [← Complex.ofReal_inj]; push_cast
  convert Complex.digamma_apply_add_nat (s := x) (mod_cast hx) n <;> simp [← digamma_ofReal]

theorem digamma_nat_add_one : digamma (n + 1) = harmonic n - eulerMascheroniConstant := by
  rw [← Complex.ofReal_inj]; push_cast
  convert Complex.digamma_nat_add_one n; simp [← digamma_ofReal]

theorem digamma_one_sub (hx : ∀ n : ℤ, x ≠ n) : digamma (1 - x) = digamma x + π * cot (π * x) := by
  rw [← Complex.ofReal_inj]; push_cast
  convert Complex.digamma_one_sub (s := x) (mod_cast hx) <;> simp [← digamma_ofReal]

theorem digamma_two_mul (hx : ∀ m : ℕ, 2 * x ≠ -m) :
    digamma (2 * x) = (1 / 2) * (digamma x + digamma (x + 1 / 2)) + log 2 := by
  rw [← Complex.ofReal_inj]; push_cast
  convert Complex.digamma_two_mul (s := x) (mod_cast hx) <;> simp [← digamma_ofReal]

/-- `ψ` is monotone on the positive reals. -/
theorem monotoneOn_digamma : MonotoneOn digamma (Ioi 0) :=
  monotoneOn_deriv_log_Gamma.congr fun _ _ ↦ by grind [digamma_eq_deriv_log_Gamma]

/-- `ψ(x) ≤ log x ≤ ψ(x + 1)`. -/
private theorem digamma_le_log_le (hx : 0 < x) :
    digamma x ≤ x.log ∧ x.log ≤ digamma (x + 1) := by
  have : ContinuousOn (·.Gamma.log) (Icc x (x + 1)) := fun _ _ ↦
    (differentiableAt_log_Gamma (by grind [ne_neg_natCast_of_pos])).continuousAt.continuousWithinAt
  obtain ⟨c, _, hcs⟩ := exists_deriv_eq_slope (·.Gamma.log) (by linarith) this
      fun _ _ ↦
        (differentiableAt_log_Gamma (by grind [ne_neg_natCast_of_pos hx])).differentiableWithinAt
  have : x.log = deriv (·.Gamma.log) c := by grind [Gamma_add_one, log_mul, Gamma_pos_of_pos]
  rw [digamma_eq_deriv_log_Gamma (ne_neg_natCast_of_pos hx),
    digamma_eq_deriv_log_Gamma (ne_neg_natCast_of_pos (by linarith)), this]
  constructor <;> apply monotoneOn_deriv_log_Gamma <;> grind

theorem digamma_le_log (hx : 0 < x) : digamma x ≤ x.log := (digamma_le_log_le hx).left

theorem log_le_digamma_add_one (hx : 0 < x) : x.log ≤ digamma (x + 1) :=
  (digamma_le_log_le hx).right

/-- **`|ψ(x) − log x| ≤ 1 / x` for real `x > 0`**. -/
theorem abs_digamma_sub_log_le (hx : 0 < x) : |digamma x - x.log| ≤ 1 / x := by
  grind [abs_le, digamma_apply_add_one (ne_neg_natCast_of_pos hx), digamma_le_log_le hx]

theorem tendsto_digamma_sub_log : Tendsto (fun x ↦ digamma x - Real.log x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with x hx using abs_digamma_sub_log_le hx

theorem tendsto_digamma_comp_add_sub_digamma (y : ℝ) :
    Tendsto (fun x ↦ digamma (x + y) - digamma x) atTop (𝓝 0) := by
  convert ((tendsto_digamma_sub_log.comp (tendsto_atTop_add_const_right _ y tendsto_id)).sub
    tendsto_digamma_sub_log).add (tendsto_log_comp_add_sub_log y) using 1
  · ext; simp; ring
  · simp

end Real

/-!
### Gauss' series for the digamma function

`ψ(s) = −γ + ∑ₙ (1/(n+1) − 1/(s+n))` on the region of analyticity of `Gamma`, that is say away from
the non-positive integers.
-/

namespace Complex

open scoped Real Topology
open Filter Set

variable {s : ℂ} {x : ℝ}

/-- The set where `Gamma` or `digamma` is analytic: the complement of the non-positive integers. -/
def gammaAnalyticSet : Set ℂ := {s | ∀ m : ℕ, s ≠ -m}

theorem mem_gammaAnalyticSet : s ∈ gammaAnalyticSet ↔ ∀ m : ℕ, s ≠ -m := by rfl

theorem ofReal_mem_gammaAnalyticSet (hx : 0 < x) : (x : ℂ) ∈ gammaAnalyticSet := by
  simp only [mem_gammaAnalyticSet]
  exact_mod_cast (ne_neg_natCast_of_pos hx)

private theorem gammaAnalyticSet_eq_compl : gammaAnalyticSet = ((↑) '' {n : ℤ | n ≤ 0} : Set ℂ)ᶜ
    := by
  ext
  simp only [mem_gammaAnalyticSet, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists,
    not_and]
  constructor
  · rintro h n hn rfl
    obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn
    exact h m (by push_cast; ring)
  · rintro h m _
    exact h (-m) (by omega) (by push_cast; tauto)

theorem mem_gammaAnalyticSet_add_one (hs : s ∈ gammaAnalyticSet) :
    s + 1 ∈ gammaAnalyticSet := fun m _ ↦ by grind [hs (m + 1)]

theorem isOpen_gammaAnalyticSet : IsOpen gammaAnalyticSet := by
  rw [gammaAnalyticSet_eq_compl]
  exact (Complex.isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete _)).isOpen_compl

theorem isPreconnected_gammaAnalyticSet : IsPreconnected gammaAnalyticSet := by
  rw [gammaAnalyticSet_eq_compl]
  exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    ((Set.to_countable _).image _)).2

theorem differentiableOn_Gamma : DifferentiableOn ℂ Gamma gammaAnalyticSet :=
  fun z hz ↦ (differentiableAt_Gamma z hz).differentiableWithinAt

theorem differentiableOn_digamma : DifferentiableOn ℂ digamma gammaAnalyticSet := by
  rw [digamma_def, logDeriv]
  intro s hs
  exact ((differentiableOn_Gamma.analyticOnNhd isOpen_gammaAnalyticSet
    s hs).deriv.differentiableAt.div (differentiableAt_Gamma s hs)
    (Gamma_ne_zero hs)).differentiableWithinAt

theorem summableLocallyUniformlyOn_gaussSeries :
    SummableLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) ↦ 1 / (n + 1) - 1 / (s + n))
      gammaAnalyticSet := by
  apply SummableLocallyUniformlyOn.of_locally_bounded_eventually isOpen_gammaAnalyticSet
  intro K hK hKc
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
  refine ⟨(2 * (R + 1) / · ^ 2), ?_, ?_⟩
  · apply ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (R + 1))).congr
    grind
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (2 * ⌈R⌉₊ + 1)] with n hn s hs
    have := hR s hs
    have : (2 * ⌈R⌉₊ + 1 : ℝ) ≤ n := mod_cast hn
    have : (0 : ℝ) < n := by grind
    have : 1 / (n + 1 : ℂ) - 1 / (s + n) = (s - 1) / ((n + 1) * (s + n)) := by
      rw [div_sub_div _ _ n.cast_add_one_ne_zero (by grind [hK hs n])]
      ring_nf
    rw [this, norm_div, norm_mul]
    norm_cast; push_cast
    have : ↑n ^ 2 / 2 ≤ (↑n + 1) * ‖s + ↑n‖ := by
      have := norm_sub_le_norm_add (n : ℂ) s
      rw [norm_natCast, add_comm] at this
      nlinarith [Nat.le_ceil R]
    grw [← this]
    field_simp; grind [norm_sub_le, norm_one]

theorem summable_gaussSeries (hs : ∀ m : ℕ, s ≠ -m) :
    Summable (fun n : ℕ ↦ 1 / (n + 1) - 1 / (s + n)) :=
  summableLocallyUniformlyOn_gaussSeries.summable hs

end Complex

namespace Real

open Complex Filter
open scoped Topology

variable {x : ℝ}

theorem summable_gaussSeries (hx : ∀ m : ℕ, x ≠ -m) :
    Summable (fun n : ℕ ↦ 1 / (n + 1) - 1 / (x + n)) := by
  rw [← Complex.summable_ofReal]; push_cast
  exact Complex.summable_gaussSeries (s := x) (mod_cast hx)

theorem hasSum_gaussSeries (hx : ∀ m : ℕ, x ≠ -m) :
    HasSum (fun n : ℕ ↦ 1 / (n + 1) - 1 / (x + n)) (digamma x + eulerMascheroniConstant) := by
  rw [(summable_gaussSeries hx).hasSum_iff_tendsto_nat]
  have := (tendsto_digamma_comp_add_sub_digamma (1 - x)).comp
    (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
  convert this.const_add (digamma x + eulerMascheroniConstant) using 1
  · ext N
    have : digamma (x + N + (1 - x)) = harmonic N - eulerMascheroniConstant := by
      convert digamma_nat_add_one N using 2; ring
    simp [harmonic, Finset.sum_sub_distrib, digamma_apply_add_nat hx, this]
    ring
  · simp

/-- **Gauss' series for the digamma function (real version)** -/
theorem digamma_eq_gaussSeries (hx : ∀ m : ℕ, x ≠ -m) :
    digamma x = -eulerMascheroniConstant + ∑' n : ℕ, (1 / (n + 1) - 1 / (x + n)) := by
  rw [(hasSum_gaussSeries hx).tsum_eq]
  ring

end Real

namespace Complex

open scoped Real Topology
open Filter Set

variable {s : ℂ}

/-- **Gauss' series for the digamma function**:
`ψ(s) = −γ + ∑ₙ (1/(n+1) − 1/(s+n))` for `s` not a non-positive integer. -/
theorem digamma_eq_gaussSeries (hs : ∀ m : ℕ, s ≠ -m) :
    digamma s = -Real.eulerMascheroniConstant + ∑' n : ℕ, (1 / (n + 1) - 1 / (s + n)) := by
  /- Both sides are analytic on the connected set `gammaAnalyticSet` and agree on the reals
  greater than `1` by `Real.digamma_eq_gaussSeries`, a set which accumulates at `1`; so they
  agree throughout `gammaAnalyticSet`. -/
  have hreal : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 1) (𝓝[≠] ((1 : ℝ) : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx ↦ by simpa using hx.ne'
  obtain ⟨g, hg⟩ := summableLocallyUniformlyOn_gaussSeries
  have hG : AnalyticOnNhd ℂ (fun s ↦ -(Real.eulerMascheroniConstant : ℂ)
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (s + n))) gammaAnalyticSet := by
    refine (((hg.differentiableOn (Eventually.of_forall fun _ ↦ ?_)
      isOpen_gammaAnalyticSet).congr fun s hs ↦ hg.tsum_eqOn hs).const_add _).analyticOnNhd
      isOpen_gammaAnalyticSet
    refine DifferentiableOn.fun_sum fun n _ ↦ ?_
    exact (differentiableOn_const _).sub
      ((differentiableOn_const _).div (by fun_prop) fun s hs ↦ by grind [hs n])
  refine differentiableOn_digamma.analyticOnNhd isOpen_gammaAnalyticSet
    |>.eqOn_of_preconnected_of_frequently_eq hG isPreconnected_gammaAnalyticSet
    (ofReal_mem_gammaAnalyticSet one_pos) (hreal.frequently (Eventually.frequently ?_)) hs
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  simp [digamma_ofReal, Real.digamma_eq_gaussSeries (ne_neg_natCast_of_pos (by linarith : 0 < x)),
    ofReal_tsum]

theorem hasSum_gaussSeries (hs : ∀ m : ℕ, s ≠ -m) :
    HasSum (fun n : ℕ ↦ 1 / (n + 1) - 1 / (s + n)) (digamma s + Real.eulerMascheroniConstant) := by
  simpa [digamma_eq_gaussSeries hs] using (summable_gaussSeries hs).hasSum

end Complex

end
