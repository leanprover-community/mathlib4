/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The Davenport–Heilbronn Function

This file defines the classical Davenport–Heilbronn zeta function $`f_{\mathrm{DH}}(s)` and its
completed entire counterpart $`\Lambda_{\mathrm{DH}}(s)`, constructed as the explicit linear
combination
$$`f_{\mathrm{DH}}(s) = \frac{1 - i\kappa}{2} L(s, \chi_5)
  + \frac{1 + i\kappa}{2} L(s, \chi_5^{-1}),`
$$`\Lambda_{\mathrm{DH}}(s) = 5^{s/2} \Gamma_{\mathbb{R}}(s + 1) f_{\mathrm{DH}}(s),`
where $`\chi_5` is the primitive odd Dirichlet character modulo $`5` sending $`2 \mapsto i`, and
$$`\kappa = \frac{\sqrt{10 - 2\sqrt{5}} - 2}{\sqrt{5} - 1} \approx 0.284079.`

Davenport and Heilbronn (1936) introduced this function as a concrete counterexample showing that
an entire Dirichlet series with real coefficients and a Riemann-type symmetric functional equation
$`\Lambda_{\mathrm{DH}}(1 - s) = \Lambda_{\mathrm{DH}}(s)` need not satisfy the Riemann
hypothesis: indeed, $`f_{\mathrm{DH}}` has infinitely many zeros in the half-plane
$`\operatorname{Re} s > 1` (proved in `DavenportHeilbronn.OffLineZeros`).

## Main definitions

* `DavenportHeilbronn.chi5`: the primitive odd Dirichlet character modulo `5` with `chi5 2 = I`.
* `DavenportHeilbronn.kappa`: the real constant `(√(10 - 2√5) - 2) / (√5 - 1)`.
* `DavenportHeilbronn.coeff`: the complex weight `(1 - I * kappa) / 2`.
* `DavenportHeilbronn.seq`: the mod-`5` periodic Dirichlet coefficients `0, 1, κ, -κ, -1`.
* `davenportHeilbronn`: the entire Davenport–Heilbronn function `f_DH(s)`.
* `completedDavenportHeilbronn`: the completed Davenport–Heilbronn function `Λ_DH(s)`.

## Main theorems

* `DavenportHeilbronn.gaussSum_chi5` and `DavenportHeilbronn.rootNumber_chi5`: exact closed-form
  evaluations of the Gauss sum and root number of `chi5`.
* `differentiable_davenportHeilbronn` and `differentiable_completedDavenportHeilbronn`: both
  `f_DH` and `Λ_DH` are entire on `ℂ`.
* `completedDavenportHeilbronn_conj` and `davenportHeilbronn_conj`: exact conjugation symmetry
  `Λ_DH(conj s) = conj (Λ_DH s)` and `f_DH(conj s) = conj (f_DH s)` on all of `ℂ`.
* `completedDavenportHeilbronn_one_sub`: the exact symmetric functional equation
  `Λ_DH(1 - s) = Λ_DH(s)` on all of `ℂ`.
* `davenportHeilbronn_eq_LSeries`: Dirichlet series expansion `f_DH(s) = LSeries seq s` for
  `1 < s.re`.

## References

* H. Davenport and H. Heilbronn, *On the zeros of certain Dirichlet series*,
  J. London Math. Soc. 11 (1936), 181–185 and 307–312.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., §10.25.

## Tags

Davenport-Heilbronn function, Dirichlet L-function, functional equation, Gauss sum
-/

public section

open Complex
open scoped ComplexConjugate

namespace DavenportHeilbronn

private def chi5Aux (n : ℕ) : ℂ :=
  match n % 5 with
  | 0 => 0
  | 1 => 1
  | 2 => Complex.I
  | 3 => -Complex.I
  | _ => -1

/-- The primitive odd complex Dirichlet character modulo `5` sending `1 ↦ 1`, `2 ↦ I`,
`3 ↦ -I`, `4 ↦ -1`, and `0 ↦ 0`. -/
def chi5 : DirichletCharacter ℂ 5 where
  toFun a := chi5Aux a.val
  map_one' := rfl
  map_mul' a b := by
    change chi5Aux (a * b).val = chi5Aux a.val * chi5Aux b.val
    rw [ZMod.val_mul]
    have ha := a.val_lt
    have hb := b.val_lt
    generalize a.val = m at ha ⊢
    generalize b.val = n at hb ⊢
    interval_cases m <;> interval_cases n <;> simp [chi5Aux]
  map_nonunit' a ha := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [isUnit_iff_ne_zero, not_not] at ha
    subst ha
    rfl

@[simp] lemma chi5_zero : chi5 0 = 0 := by rfl
@[simp] lemma chi5_one : chi5 1 = 1 := by rfl
@[simp] lemma chi5_two : chi5 2 = Complex.I := by rfl
@[simp] lemma chi5_three : chi5 3 = -Complex.I := by rfl
@[simp] lemma chi5_four : chi5 4 = -1 := by rfl

lemma chi5_inv_apply (x : ZMod 5) : chi5⁻¹ x = conj (chi5 x) := by
  rw [MulChar.inv_apply_eq_inv']
  change (chi5Aux x.val)⁻¹ = conj (chi5Aux x.val)
  have hx := x.val_lt
  generalize x.val = n at hx ⊢
  interval_cases n <;> simp [chi5Aux]

lemma chi5_odd : chi5.Odd := by
  change chi5 (-1 : ZMod 5) = -1
  exact chi5_four

lemma chi5_inv_odd : chi5⁻¹.Odd := by
  rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', chi5_odd]
  simp

lemma chi5_ne_one : chi5 ≠ 1 := by
  intro h
  have h4 : chi5 (4 : ZMod 5) = (1 : DirichletCharacter ℂ 5) (4 : ZMod 5) :=
    congrFun (congrArg DFunLike.coe h) 4
  have hu : IsUnit (4 : ZMod 5) := ⟨⟨4, 4, rfl, rfl⟩, rfl⟩
  rw [chi5_four, MulChar.one_apply hu] at h4
  norm_num at h4

lemma chi5_inv_ne_one : chi5⁻¹ ≠ 1 := inv_ne_one.mpr chi5_ne_one

lemma chi5_isPrimitive : chi5.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chi5.conductor ∣ 5 := chi5.conductor_dvd_level
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) chi5_ne_one
  · exact h5

lemma chi5_inv_isPrimitive : chi5⁻¹.IsPrimitive := chi5_isPrimitive.inv

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  set θ : ℝ := 2 * Real.pi / 5
  set c : ℝ := Real.cos θ
  have h5θ : 3 * θ = 2 * Real.pi - 2 * θ := by simp only [θ]; ring
  have hcos_eq : Real.cos (3 * θ) = Real.cos (2 * θ) := by
    rw [h5θ, Real.cos_two_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul] at hcos_eq
  have hfac : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by
    change (Real.cos θ - 1) * (4 * Real.cos θ ^ 2 + 2 * Real.cos θ - 1) = 0
    linarith
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi / 2 := by
    simp only [θ]
    linarith [Real.pi_pos]
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hc_lt_one : c < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
      (by linarith [Real.pi_pos]) hθ_pos
    simpa [c] using hlt
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (by linarith)
  have hsq : (4 * c + 1) ^ 2 = 5 := by nlinarith
  have h4c1 : 4 * c + 1 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * c + 1), hsq]
  linarith

private lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = (-Real.sqrt 5 - 1) / 4 := by
  have h4 : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
  rw [h4, Real.cos_two_mul, cos_two_pi_div_five]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sin_two_pi_div_five :
    2 * Real.sin (2 * Real.pi / 5) = Real.sqrt (10 + 2 * Real.sqrt 5) / 2 := by
  have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : (4 * Real.sin (2 * Real.pi / 5)) ^ 2 = 10 + 2 * Real.sqrt 5 := by
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    rw [cos_two_pi_div_five] at h1
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h4 : 4 * Real.sin (2 * Real.pi / 5) = Real.sqrt (10 + 2 * Real.sqrt 5) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * Real.sin (2 * Real.pi / 5)), hsq]
  linarith

private lemma sin_four_pi_div_five :
    2 * Real.sin (4 * Real.pi / 5) = Real.sqrt (10 - 2 * Real.sqrt 5) / 2 := by
  have hpos : 0 < Real.sin (4 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : (4 * Real.sin (4 * Real.pi / 5)) ^ 2 = 10 - 2 * Real.sqrt 5 := by
    have h1 := Real.sin_sq_add_cos_sq (4 * Real.pi / 5)
    rw [cos_four_pi_div_five] at h1
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h4 : 4 * Real.sin (4 * Real.pi / 5) = Real.sqrt (10 - 2 * Real.sqrt 5) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * Real.sin (4 * Real.pi / 5)), hsq]
  linarith

/-- Exact closed-form evaluation of the Gauss sum of `chi5` with `ZMod.stdAddChar`. -/
theorem gaussSum_chi5 :
    gaussSum chi5 ZMod.stdAddChar =
      ((-(2 * Real.sin (4 * Real.pi / 5)) : ℝ) : ℂ) +
        ((2 * Real.sin (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
  rw [gaussSum]
  have huniv5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv5]
  have hsum5 : ∑ a ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)), chi5 a * ZMod.stdAddChar a =
      chi5 0 * ZMod.stdAddChar (0 : ZMod 5) + (chi5 1 * ZMod.stdAddChar (1 : ZMod 5) +
        (chi5 2 * ZMod.stdAddChar (2 : ZMod 5) + (chi5 3 * ZMod.stdAddChar (3 : ZMod 5) +
        chi5 4 * ZMod.stdAddChar (4 : ZMod 5)))) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hsum5]
  have he1 : ZMod.stdAddChar (1 : ZMod 5) = Complex.exp (2 * Real.pi * Complex.I * 1 / 5) := by
    simpa using ZMod.stdAddChar_coe (N := 5) (1 : ℤ)
  have he2 : ZMod.stdAddChar (2 : ZMod 5) = Complex.exp (2 * Real.pi * Complex.I * 2 / 5) := by
    simpa using ZMod.stdAddChar_coe (N := 5) (2 : ℤ)
  have he3 :
      ZMod.stdAddChar (3 : ZMod 5) = Complex.exp (2 * Real.pi * Complex.I * (-2 : ℤ) / 5) := by
    have h3eq : (3 : ZMod 5) = ((-2 : ℤ) : ZMod 5) := by decide
    rw [h3eq]
    simpa using ZMod.stdAddChar_coe (N := 5) (-2 : ℤ)
  have he4 :
      ZMod.stdAddChar (4 : ZMod 5) = Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) / 5) := by
    have h4eq : (4 : ZMod 5) = ((-1 : ℤ) : ZMod 5) := by decide
    rw [h4eq]
    simpa using ZMod.stdAddChar_coe (N := 5) (-1 : ℤ)
  rw [chi5_zero, chi5_one, chi5_two, chi5_three, chi5_four, he1, he2, he3, he4]
  have harg1 : (2 * Real.pi * Complex.I * 1 / 5 : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have harg2 : (2 * Real.pi * Complex.I * 2 / 5 : ℂ) = ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have harg3 : (2 * Real.pi * Complex.I * (-2 : ℤ) / 5 : ℂ) =
      ((-(4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have harg4 : (2 * Real.pi * Complex.I * (-1 : ℤ) / 5 : ℂ) =
      ((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg1, harg2, harg3, harg4,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I]
  apply Complex.ext
  · simp
    ring
  · simp
    ring

/-- Exact closed-form evaluation of `DirichletCharacter.rootNumber chi5`. -/
theorem rootNumber_chi5 :
    DirichletCharacter.rootNumber chi5 =
      ((2 * Real.sin (2 * Real.pi / 5) / Real.sqrt 5 : ℝ) : ℂ) +
        ((2 * Real.sin (4 * Real.pi / 5) / Real.sqrt 5 : ℝ) : ℂ) * Complex.I := by
  rw [DirichletCharacter.rootNumber]
  have hnot_even : ¬ chi5.Even := chi5_odd.not_even
  simp only [hnot_even, ↓reduceIte, pow_one, gaussSum_chi5]
  have h5pow : ((5 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 5 : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    have h5pos : (0 : ℝ) ≤ (5 : ℝ) := by norm_num
    simp [Complex.ofReal_cpow h5pos]
  rw [h5pow]
  apply Complex.ext
  · simp [div_eq_mul_inv]
    ring
  · simp [div_eq_mul_inv]
    ring

/-- Conjugation relation for the root number of `chi5⁻¹`. -/
theorem rootNumber_chi5_inv :
    DirichletCharacter.rootNumber chi5⁻¹ = conj (DirichletCharacter.rootNumber chi5) := by
  rw [DirichletCharacter.rootNumber, DirichletCharacter.rootNumber]
  have hnot1 : ¬ chi5.Even := chi5_odd.not_even
  have hnot2 : ¬ chi5⁻¹.Even := chi5_inv_odd.not_even
  simp only [hnot1, hnot2, ↓reduceIte, pow_one]
  have hgauss : gaussSum chi5⁻¹ ZMod.stdAddChar = chi5 (-1 : ZMod 5) *
      conj (gaussSum chi5 ZMod.stdAddChar) := by
    rw [gaussSum, gaussSum, map_sum]
    have hsum : ∑ a : ZMod 5, chi5⁻¹ a * ZMod.stdAddChar a =
        ∑ a : ZMod 5, chi5 (-1 : ZMod 5) * conj (chi5 a * ZMod.stdAddChar a) := by
      refine (Fintype.sum_equiv (Equiv.neg (ZMod 5)) _ _ fun a ↦ ?_).symm
      simp only [Equiv.neg_apply, map_mul]
      have hchi : chi5⁻¹ (-a) = chi5 (-1 : ZMod 5) * conj (chi5 a) := by
        rw [show (-a : ZMod 5) = (-1 : ZMod 5) * a by ring, map_mul,
          MulChar.inv_apply_eq_inv', chi5_odd, inv_neg, inv_one, chi5_inv_apply]
      have hadd : ZMod.stdAddChar (-a) = conj (ZMod.stdAddChar a) := by
        have harg : ZMod.stdAddChar a =
            Complex.exp (2 * Real.pi * Complex.I * (a.val : ℤ) / 5) := by
          simpa using ZMod.stdAddChar_coe (N := 5) (a.val : ℤ)
        rw [AddChar.map_neg_eq_inv, harg, ← Complex.exp_neg, ← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_intCast]
        ring
      rw [hchi, hadd, mul_assoc]
    rw [hsum, ← Finset.mul_sum]
  rw [hgauss, chi5_odd]
  have h5pow : ((5 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 5 : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    simp [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 5)]
  rw [h5pow]
  simp only [map_div₀, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The classical Davenport–Heilbronn constant `κ = (√(10 - 2√5) - 2) / (√5 - 1)`. -/
noncomputable def kappa : ℝ :=
  (Real.sqrt (10 - 2 * Real.sqrt 5) - 2) / (Real.sqrt 5 - 1)

/-- The Davenport–Heilbronn complex weight `(1 - I * κ) / 2`. -/
noncomputable def coeff : ℂ :=
  (1 - Complex.I * (kappa : ℂ)) / 2

lemma coeff_re : coeff.re = 1 / 2 := by
  simp [coeff]

lemma coeff_im : coeff.im = -kappa / 2 := by
  simp [coeff]

lemma kappa_pos : 0 < kappa := by
  unfold kappa
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_lt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hnum : 2 < Real.sqrt (10 - 2 * Real.sqrt 5) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  exact div_pos (by linarith) (by linarith)

lemma kappa_lt_one : kappa < 1 := by
  unfold kappa
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hden_pos : 0 < Real.sqrt 5 - 1 := by linarith
  rw [div_lt_one hden_pos]
  have hsq : 10 - 2 * Real.sqrt 5 < (Real.sqrt 5 + 1) ^ 2 := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hlt : Real.sqrt (10 - 2 * Real.sqrt 5) < Real.sqrt 5 + 1 :=
    (Real.sqrt_lt' (by linarith)).mpr hsq
  linarith

/-- Key algebraic Davenport–Heilbronn identity: `coeff * rootNumber chi5 = conj coeff`. -/
theorem coeff_mul_rootNumber_chi5 :
    coeff * DirichletCharacter.rootNumber chi5 = conj coeff := by
  set s1 : ℝ := 2 * Real.sin (2 * Real.pi / 5)
  set s2 : ℝ := 2 * Real.sin (4 * Real.pi / 5)
  have hs1_eq : s1 = Real.sqrt (10 + 2 * Real.sqrt 5) / 2 := sin_two_pi_div_five
  have hs2_eq : s2 = Real.sqrt (10 - 2 * Real.sqrt 5) / 2 := sin_four_pi_div_five
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_lt3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1_pos : 0 < s1 := by
    rw [hs1_eq]
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
  have hs2_pos : 0 < s2 := by
    rw [hs2_eq]
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
  have hs1_sq : (2 * s1) ^ 2 = 10 + 2 * Real.sqrt 5 := by
    rw [hs1_eq]; field_simp; exact Real.sq_sqrt (by linarith)
  have hs2_sq : (2 * s2) ^ 2 = 10 - 2 * Real.sqrt 5 := by
    rw [hs2_eq]; field_simp; exact Real.sq_sqrt (by linarith)
  have hrel1 : (Real.sqrt 5 - 1) * s1 = 2 * s2 := by
    have hsq : ((Real.sqrt 5 - 1) * s1) ^ 2 = (2 * s2) ^ 2 := by nlinarith
    have hnonneg1 : 0 ≤ (Real.sqrt 5 - 1) * s1 := by nlinarith
    have hnonneg2 : 0 ≤ 2 * s2 := by linarith
    nlinarith [sq_nonneg ((Real.sqrt 5 - 1) * s1 - 2 * s2)]
  have hkappa_mul : kappa * (Real.sqrt 5 - 1) = 2 * s2 - 2 := by
    have hden : Real.sqrt 5 - 1 ≠ 0 := by linarith
    rw [kappa, div_mul_cancel₀ _ hden, hs2_eq]
    ring
  have hre_id : s1 + kappa * s2 = Real.sqrt 5 := by
    have hden : Real.sqrt 5 - 1 ≠ 0 := by linarith
    have hmul : (s1 + kappa * s2) * (Real.sqrt 5 - 1) = Real.sqrt 5 * (Real.sqrt 5 - 1) := by
      calc (s1 + kappa * s2) * (Real.sqrt 5 - 1)
          = (Real.sqrt 5 - 1) * s1 + (kappa * (Real.sqrt 5 - 1)) * s2 := by ring
        _ = 2 * s2 + (2 * s2 - 2) * s2 := by rw [hrel1, hkappa_mul]
        _ = 2 * s2 ^ 2 := by ring
        _ = Real.sqrt 5 * (Real.sqrt 5 - 1) := by nlinarith
    exact mul_right_cancel₀ hden hmul
  have him_id : s2 - kappa * s1 = Real.sqrt 5 * kappa := by
    have hden : Real.sqrt 5 - 1 ≠ 0 := by linarith
    have hs1s2 : s1 * s2 = Real.sqrt 5 := by
      have hsq : (s1 * s2) ^ 2 = Real.sqrt 5 ^ 2 := by nlinarith
      have hnn : 0 ≤ s1 * s2 := by positivity
      nlinarith [sq_nonneg (s1 * s2 - Real.sqrt 5)]
    have hmul : (s2 - kappa * s1) * (Real.sqrt 5 - 1) =
        (Real.sqrt 5 * kappa) * (Real.sqrt 5 - 1) := by
      calc (s2 - kappa * s1) * (Real.sqrt 5 - 1)
          = (Real.sqrt 5 - 1) * s2 - (kappa * (Real.sqrt 5 - 1)) * s1 := by ring
        _ = (Real.sqrt 5 - 1) * s2 - (2 * s2 - 2) * s1 := by rw [hkappa_mul]
        _ = Real.sqrt 5 * (2 * s2 - 2) := by nlinarith
        _ = (Real.sqrt 5 * kappa) * (Real.sqrt 5 - 1) := by rw [← hkappa_mul]; ring
    exact mul_right_cancel₀ hden hmul
  rw [coeff, rootNumber_chi5]
  change ((1 - Complex.I * (kappa : ℂ)) / 2) *
      (((s1 / Real.sqrt 5 : ℝ) : ℂ) + ((s2 / Real.sqrt 5 : ℝ) : ℂ) * Complex.I) =
    conj ((1 - Complex.I * (kappa : ℂ)) / 2)
  have hs5_ne : Real.sqrt 5 ≠ 0 := hs5_pos.ne'
  apply Complex.ext
  · simp only [map_div₀, map_sub, map_one, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      mul_re, div_ofNat_re, sub_re, one_re, I_re, zero_mul, ofReal_re, I_im, one_mul, ofReal_im,
      mul_zero, sub_zero, add_re, add_im, mul_im, div_ofNat_im, sub_im, one_im, zero_sub, neg_re,
      neg_im, neg_zero]
    field_simp [hs5_ne]
    linarith
  · simp only [map_div₀, map_sub, map_one, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      mul_im, div_ofNat_re, sub_re, one_re, I_re, zero_mul, ofReal_re, I_im, one_mul, ofReal_im,
      mul_zero, sub_zero, add_re, add_im, mul_re, div_ofNat_im, sub_im, one_im, zero_sub, neg_re,
      neg_im, neg_zero]
    field_simp [hs5_ne]
    linarith

lemma conj_coeff_mul_rootNumber_chi5_inv :
    conj coeff * DirichletCharacter.rootNumber chi5⁻¹ = coeff := by
  rw [rootNumber_chi5_inv, ← map_mul, coeff_mul_rootNumber_chi5, RingHomCompTriple.comp_apply]
  simp

/-- The mod-`5` periodic Dirichlet coefficients of the Davenport–Heilbronn function:
`seq n = coeff * chi5 n + conj coeff * chi5⁻¹ n`. -/
noncomputable def seq (n : ℕ) : ℂ :=
  coeff * chi5 (n : ZMod 5) + conj coeff * chi5⁻¹ (n : ZMod 5)

lemma seq_def (n : ℕ) : seq n = coeff * chi5 (n : ZMod 5) + conj coeff * chi5⁻¹ (n : ZMod 5) := by
  rfl

lemma seq_one : seq 1 = 1 := by
  unfold seq coeff
  simp only [Nat.cast_one, map_one, mul_one, map_div₀, map_sub, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofNat]
  ring

/-- Explicit mod-`5` periodicity of the Davenport–Heilbronn Dirichlet coefficients:
`0, 1, κ, -κ, -1` according to `n % 5 = 0, 1, 2, 3, 4`. -/
theorem seq_mod_five (n : ℕ) :
    seq n =
      if n % 5 = 0 then 0
      else if n % 5 = 1 then 1
      else if n % 5 = 2 then (kappa : ℂ)
      else if n % 5 = 3 then -(kappa : ℂ)
      else -1 := by
  have hcast : (n : ZMod 5) = ((n % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod n 5).symm
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  unfold seq
  rw [hcast, chi5_inv_apply]
  interval_cases (n % 5)
  · simp [chi5_zero]
  · simp only [Nat.cast_one, map_one, mul_one, coeff, map_div₀, map_sub, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat, Nat.one_ne_zero, ↓reduceIte]
    ring
  · have h2eq : ((2 : ℕ) : ZMod 5) = 2 := rfl
    rw [h2eq, chi5_two]
    simp only [coeff, map_div₀, map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(kappa : ℂ) * hI2
  · have h3eq : ((3 : ℕ) : ZMod 5) = 3 := rfl
    rw [h3eq, chi5_three]
    simp only [coeff, map_neg, map_div₀, map_sub, map_one, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (kappa : ℂ) * hI2
  · have h4eq : ((4 : ℕ) : ZMod 5) = 4 := rfl
    rw [h4eq, chi5_four]
    simp only [coeff, map_neg, map_one, map_div₀, map_sub, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte]
    ring

lemma norm_seq_le_one (n : ℕ) : ‖seq n‖ ≤ 1 := by
  rw [seq_mod_five]
  have hκ_pos : 0 < kappa := kappa_pos
  have hκ_lt : kappa < 1 := kappa_lt_one
  split_ifs
  · simp
  · simp
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ_pos]; exact hκ_lt.le
  · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ_pos]; exact hκ_lt.le
  · simp

private noncomputable def lambdaSym (χ : DirichletCharacter ℂ 5) (s : ℂ) : ℂ :=
  (5 : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

private lemma differentiable_lambdaSym {χ : DirichletCharacter ℂ 5} (hχ : χ ≠ 1) :
    Differentiable ℂ (lambdaSym χ) := by
  unfold lambdaSym
  have h5 : (5 : ℂ) ≠ 0 := by norm_num
  exact ((differentiable_id.div_const 2).const_cpow (Or.inl h5)).mul
    (DirichletCharacter.differentiable_completedLFunction hχ)

private lemma lambdaSym_inv_conj (χ : DirichletCharacter ℂ 5) (s : ℂ) :
    lambdaSym χ⁻¹ (conj s) = conj (lambdaSym χ s) := by
  unfold lambdaSym
  rw [map_mul, DirichletCharacter.completedLFunction_inv_conj χ s]
  congr 1
  have harg : (5 : ℂ).arg ≠ Real.pi := by
    rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, Complex.natCast_arg]
    exact Real.pi_pos.ne
  have hdiv : conj s / 2 = conj (s / 2) := by rw [map_div₀, map_ofNat]
  rw [hdiv, Complex.cpow_conj (5 : ℂ) (s / 2) harg, Complex.conj_ofNat]

private lemma lambdaSym_one_sub {χ : DirichletCharacter ℂ 5} (hχ : χ.IsPrimitive) (s : ℂ) :
    lambdaSym χ (1 - s) = DirichletCharacter.rootNumber χ * lambdaSym χ⁻¹ s := by
  unfold lambdaSym
  rw [hχ.completedLFunction_one_sub s]
  have h5 : (5 : ℂ) ≠ 0 := by norm_num
  have hpow : (5 : ℂ) ^ ((1 - s) / 2) * (5 : ℂ) ^ (s - 1 / 2) = (5 : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ h5]
    congr 1
    ring
  calc (5 : ℂ) ^ ((1 - s) / 2) * (((5 : ℕ) : ℂ) ^ (s - 1 / 2) *
          DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction χ⁻¹ s)
      = ((5 : ℂ) ^ ((1 - s) / 2) * (5 : ℂ) ^ (s - 1 / 2)) *
          DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction χ⁻¹ s := by
          norm_num; ring
    _ = (5 : ℂ) ^ (s / 2) * DirichletCharacter.rootNumber χ *
          DirichletCharacter.completedLFunction χ⁻¹ s := by rw [hpow]
    _ = DirichletCharacter.rootNumber χ *
          ((5 : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ⁻¹ s) := by ring

end DavenportHeilbronn

/-- The classical uncompleted Davenport–Heilbronn function
`f_DH(s) = ((1 - I * κ) / 2) * L(χ₅, s) + ((1 + I * κ) / 2) * L(χ₅⁻¹, s)`. -/
noncomputable def davenportHeilbronn (s : ℂ) : ℂ :=
  DavenportHeilbronn.coeff * DirichletCharacter.LFunction DavenportHeilbronn.chi5 s +
    conj DavenportHeilbronn.coeff * DirichletCharacter.LFunction DavenportHeilbronn.chi5⁻¹ s

/-- The completed Davenport–Heilbronn function
`Λ_DH(s) = 5^(s/2) * (c * Λ(χ₅, s) + conj c * Λ(χ₅⁻¹, s))`. -/
noncomputable def completedDavenportHeilbronn (s : ℂ) : ℂ :=
  DavenportHeilbronn.coeff * DavenportHeilbronn.lambdaSym DavenportHeilbronn.chi5 s +
    conj DavenportHeilbronn.coeff * DavenportHeilbronn.lambdaSym DavenportHeilbronn.chi5⁻¹ s

/-- `davenportHeilbronn` is entire on `ℂ`. -/
theorem differentiable_davenportHeilbronn : Differentiable ℂ davenportHeilbronn :=
  ((DirichletCharacter.differentiable_LFunction
      DavenportHeilbronn.chi5_ne_one).const_mul _).add
    ((DirichletCharacter.differentiable_LFunction
      DavenportHeilbronn.chi5_inv_ne_one).const_mul _)

/-- `completedDavenportHeilbronn` is entire on `ℂ`. -/
theorem differentiable_completedDavenportHeilbronn :
    Differentiable ℂ completedDavenportHeilbronn :=
  ((DavenportHeilbronn.differentiable_lambdaSym
      DavenportHeilbronn.chi5_ne_one).const_mul _).add
    ((DavenportHeilbronn.differentiable_lambdaSym
      DavenportHeilbronn.chi5_inv_ne_one).const_mul _)

/-- Exact conjugation symmetry `davenportHeilbronn (conj s) = conj (davenportHeilbronn s)` on `ℂ`.
-/
theorem davenportHeilbronn_conj (s : ℂ) :
    davenportHeilbronn (conj s) = conj (davenportHeilbronn s) := by
  unfold davenportHeilbronn
  have h1 : DirichletCharacter.LFunction DavenportHeilbronn.chi5 (conj s) =
      conj (DirichletCharacter.LFunction DavenportHeilbronn.chi5⁻¹ s) := by
    simpa using DirichletCharacter.LFunction_inv_conj DavenportHeilbronn.chi5⁻¹ s
  have h2 : DirichletCharacter.LFunction DavenportHeilbronn.chi5⁻¹ (conj s) =
      conj (DirichletCharacter.LFunction DavenportHeilbronn.chi5 s) :=
    DirichletCharacter.LFunction_inv_conj DavenportHeilbronn.chi5 s
  rw [h1, h2, map_add, map_mul, map_mul]
  simp [add_comm]

/-- Exact conjugation symmetry
`completedDavenportHeilbronn (conj s) = conj (completedDavenportHeilbronn s)` on `ℂ`. -/
theorem completedDavenportHeilbronn_conj (s : ℂ) :
    completedDavenportHeilbronn (conj s) = conj (completedDavenportHeilbronn s) := by
  unfold completedDavenportHeilbronn
  have h1 : DavenportHeilbronn.lambdaSym DavenportHeilbronn.chi5 (conj s) =
      conj (DavenportHeilbronn.lambdaSym DavenportHeilbronn.chi5⁻¹ s) := by
    simpa using DavenportHeilbronn.lambdaSym_inv_conj DavenportHeilbronn.chi5⁻¹ s
  have h2 : DavenportHeilbronn.lambdaSym DavenportHeilbronn.chi5⁻¹ (conj s) =
      conj (DavenportHeilbronn.lambdaSym DavenportHeilbronn.chi5 s) :=
    DavenportHeilbronn.lambdaSym_inv_conj DavenportHeilbronn.chi5 s
  rw [h1, h2, map_add, map_mul, map_mul]
  simp [add_comm]

/-- Exact symmetric functional equation `Λ_DH(1 - s) = Λ_DH(s)` on all of `ℂ`. -/
theorem completedDavenportHeilbronn_one_sub (s : ℂ) :
    completedDavenportHeilbronn (1 - s) = completedDavenportHeilbronn s := by
  unfold completedDavenportHeilbronn
  rw [DavenportHeilbronn.lambdaSym_one_sub DavenportHeilbronn.chi5_isPrimitive s,
    DavenportHeilbronn.lambdaSym_one_sub DavenportHeilbronn.chi5_inv_isPrimitive s, inv_inv,
    ← mul_assoc, ← mul_assoc, DavenportHeilbronn.coeff_mul_rootNumber_chi5,
    DavenportHeilbronn.conj_coeff_mul_rootNumber_chi5_inv, add_comm]

/-- Relation between `completedDavenportHeilbronn` and `davenportHeilbronn` for `0 < s.re`. -/
theorem completedDavenportHeilbronn_eq_mul_davenportHeilbronn {s : ℂ} (hs : 0 < s.re) :
    completedDavenportHeilbronn s =
      (5 : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) * davenportHeilbronn s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hΓ : Complex.Gammaℝ (s + 1) ≠ 0 := by
    have hre : 0 < (s + 1).re := by simp; linarith
    exact Complex.Gammaℝ_ne_zero_of_re_pos hre
  have h1 : DirichletCharacter.completedLFunction DavenportHeilbronn.chi5 s =
      DirichletCharacter.LFunction DavenportHeilbronn.chi5 s * Complex.Gammaℝ (s + 1) := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ s (.inl hs0),
      DavenportHeilbronn.chi5_odd.gammaFactor_def, div_mul_cancel₀ _ hΓ]
  have h2 : DirichletCharacter.completedLFunction DavenportHeilbronn.chi5⁻¹ s =
      DirichletCharacter.LFunction DavenportHeilbronn.chi5⁻¹ s * Complex.Gammaℝ (s + 1) := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ s (.inl hs0),
      DavenportHeilbronn.chi5_inv_odd.gammaFactor_def, div_mul_cancel₀ _ hΓ]
  unfold completedDavenportHeilbronn davenportHeilbronn DavenportHeilbronn.lambdaSym
  rw [h1, h2]
  ring

/-- On the half-plane `1 < s.re`, `davenportHeilbronn s` equals the Dirichlet series
`LSeries DavenportHeilbronn.seq s`. -/
theorem davenportHeilbronn_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    davenportHeilbronn s = LSeries DavenportHeilbronn.seq s := by
  have hsum1 : LSeriesSummable (fun n : ℕ ↦ DavenportHeilbronn.chi5 (n : ZMod 5)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re DavenportHeilbronn.chi5 hs
  have hsum2 : LSeriesSummable (fun n : ℕ ↦ DavenportHeilbronn.chi5⁻¹ (n : ZMod 5)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re DavenportHeilbronn.chi5⁻¹ hs
  unfold davenportHeilbronn
  rw [DirichletCharacter.LFunction_eq_LSeries DavenportHeilbronn.chi5 hs,
    DirichletCharacter.LFunction_eq_LSeries DavenportHeilbronn.chi5⁻¹ hs]
  unfold LSeries
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hsum1.mul_left DavenportHeilbronn.coeff)
      (hsum2.mul_left (conj DavenportHeilbronn.coeff))]
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term DavenportHeilbronn.seq
  split_ifs <;> ring
