/-
Copyright (c) 2026 ZNH. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ZNH
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.RingTheory.Derivation.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Derivations on arithmetic functions

Pointwise multiplication by a completely additive arithmetic function `g` (i.e. `g 1 = 0` and
`g (a * b) = g a + g b` for all nonzero `a, b : ℕ`) defines an `R`-derivation on
`ArithmeticFunction R` with respect to Dirichlet convolution.

The most important instance is `ArithmeticFunction.logMulDeriv`, given by `f ↦ f.pmul log` on
`ArithmeticFunction ℝ`, which corresponds to `-d/ds` on formal Dirichlet series (compare
`LSeries.logMul`).

## Main definitions

* `ArithmeticFunction.pmulDerivation`: pointwise multiplication by a completely additive
  arithmetic function, bundled as a `Derivation R (ArithmeticFunction R) (ArithmeticFunction R)`.
* `ArithmeticFunction.logMulDeriv`: pointwise multiplication by `ArithmeticFunction.log`,
  bundled as a `Derivation ℝ (ArithmeticFunction ℝ) (ArithmeticFunction ℝ)`.

## Main results

* `ArithmeticFunction.mul_pmul`: Leibniz product rule for pointwise multiplication by a
  completely additive arithmetic function.
* `ArithmeticFunction.pmulDerivation_zeta`: applying `pmulDerivation` to `ζ` recovers `g`.
* `ArithmeticFunction.logMulDeriv_zeta`: `logMulDeriv ζ = log`.
* `ArithmeticFunction.logMulDeriv_moebius`: `logMulDeriv μ = -(Λ * μ)`.
* `ArithmeticFunction.logMulDeriv_mul_pow_apply`:
  `(logMulDeriv f * f ^ k) n = Real.log n / (k + 1) * (f ^ (k + 1)) n`.

## Tags

arithmetic functions, dirichlet convolution, derivation, von mangoldt, logarithmic derivative
-/

@[expose] public section

namespace ArithmeticFunction

open Finset Nat
open scoped zeta Moebius

section PmulDerivation

variable {R : Type*} [CommSemiring R]

/-- Pointwise multiplication by a completely additive arithmetic function satisfies the Leibniz
rule with respect to Dirichlet convolution. -/
theorem mul_pmul (f₁ f₂ g : ArithmeticFunction R)
    (hg : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → g (a * b) = g a + g b) :
    (f₁ * f₂).pmul g = f₁ * f₂.pmul g + f₂ * f₁.pmul g := by
  ext n
  rw [pmul_apply, ArithmeticFunction.mul_apply, add_apply, ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply, sum_mul]
  conv_rhs =>
    arg 2
    rw [← map_swap_divisorsAntidiagonal, sum_map]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ⟨a, b⟩ hx ↦ ?_
  obtain ⟨hxy, hne⟩ := mem_divisorsAntidiagonal.mp hx
  have ha : a ≠ 0 := left_ne_zero_of_mul (hxy.symm ▸ hne)
  have hb : b ≠ 0 := right_ne_zero_of_mul (hxy.symm ▸ hne)
  simp only [Function.Embedding.coeFn_mk, Equiv.coe_prodComm, Prod.swap_prod_mk, pmul_apply]
  rw [← hxy, hg ha hb]
  ring

/-- Pointwise multiplication by a completely additive arithmetic function `g`
(`g 1 = 0` and `g (a * b) = g a + g b` for nonzero `a, b`) defines a derivation on
`ArithmeticFunction R` with respect to Dirichlet convolution. -/
@[simps]
def pmulDerivation (g : ArithmeticFunction R) (hg1 : g 1 = 0)
    (hg : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → g (a * b) = g a + g b) :
    Derivation R (ArithmeticFunction R) (ArithmeticFunction R) where
  toFun f := f.pmul g
  map_add' f₁ f₂ := by
    ext n
    simp [add_mul]
  map_smul' r f := by
    ext n
    simp [mul_assoc]
  map_one_eq_zero' := by
    ext n
    by_cases hn : n = 1 <;> simp [hn, hg1]
  leibniz' f₁ f₂ := by
    simpa [smul_eq_mul] using mul_pmul f₁ f₂ g hg

theorem pmulDerivation_zeta (g : ArithmeticFunction R) (hg1 : g 1 = 0)
    (hg : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → g (a * b) = g a + g b) :
    pmulDerivation g hg1 hg (ζ : ArithmeticFunction R) = g := by
  simp

theorem pmulDerivation_dirichletInverse {R : Type*} [CommRing R] (g : ArithmeticFunction R)
    (hg1 : g 1 = 0) (hg : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → g (a * b) = g a + g b)
    (f : ArithmeticFunction R) (hf : Invertible (f 1)) :
    pmulDerivation g hg1 hg (dirichletInverse f hf) =
      -(dirichletInverse f hf ^ 2 * pmulDerivation g hg1 hg f) := by
  simpa [smul_eq_mul] using
    (pmulDerivation g hg1 hg).leibniz_of_mul_eq_one (dirichletInverse_mul_self f hf)

end PmulDerivation

section LogMulDeriv

/-- Pointwise multiplication by `ArithmeticFunction.log`, bundled as a derivation on
`ArithmeticFunction ℝ`. On formal Dirichlet series this corresponds to `-d/ds`. -/
noncomputable def logMulDeriv : Derivation ℝ (ArithmeticFunction ℝ) (ArithmeticFunction ℝ) :=
  pmulDerivation log (by simp) fun ha hb ↦ by
    simp [Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]

@[simp]
theorem logMulDeriv_apply (f : ArithmeticFunction ℝ) : logMulDeriv f = f.pmul log :=
  rfl

theorem logMulDeriv_zeta : logMulDeriv (ζ : ArithmeticFunction ℝ) = log := by
  simp [logMulDeriv]

theorem logMulDeriv_zeta_mul_moebius : logMulDeriv (ζ : ArithmeticFunction ℝ) * μ = Λ := by
  simp

theorem logMulDeriv_moebius : logMulDeriv (μ : ArithmeticFunction ℝ) = -(Λ * μ) := by
  have h := logMulDeriv.leibniz_of_mul_eq_one (coe_moebius_mul_coe_zeta (R := ℝ))
  calc
    logMulDeriv (μ : ArithmeticFunction ℝ) = -(μ : ArithmeticFunction ℝ) ^ 2 * log := by
      simpa [smul_eq_mul] using h
    _ = -(Λ * μ) := by
      rw [sq, neg_mul, mul_assoc, mul_comm (μ : ArithmeticFunction ℝ) log,
        log_mul_moebius_eq_vonMangoldt, mul_comm]

theorem logMulDeriv_mul_pow_apply (f : ArithmeticFunction ℝ) (k n : ℕ) :
    (logMulDeriv f * f ^ k) n = Real.log n / (k + 1) * (f ^ (k + 1)) n := by
  have h := congr($(logMulDeriv.leibniz_pow f (k + 1)) n)
  simp only [Nat.add_sub_cancel, smul_eq_mul, logMulDeriv_apply, pmul_apply, log_apply] at h
  rw [mul_comm (f ^ k), smul_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  rw [logMulDeriv_apply, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

end LogMulDeriv

end ArithmeticFunction
