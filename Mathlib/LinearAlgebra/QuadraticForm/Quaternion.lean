/-
Copyright (c) 2027 Rodrigo Roy Gómez-Mendoza. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Roy Gómez-Mendoza
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Reduced-norm quadratic form of a quaternion algebra

This file defines the reduced-norm quadratic form `QuaternionAlgebra.normSqQuadraticForm` on any
general quaternion algebra `ℍ[R, c₁, c₂, c₃]` over a commutative ring `R` (valid in all
characteristics, including characteristic `2` when `c₂ ≠ 0`), proves Hurwitz's composition-algebra
multiplicativity, exhibits its explicit diagonalization
`weightedSumSquares R ![1, -c₁, -c₃, c₁ * c₃]` when `c₂ = 0`, and proves positive definiteness for
Hamilton quaternions `ℍ[R]`.
-/

@[expose] public section

open QuadraticMap
open scoped Quaternion

namespace QuaternionAlgebra

section CommRing

variable {R : Type*} [CommRing R] (c₁ c₂ c₃ : R)

/-- The reduced norm `a ↦ (a * star a).re` on a general quaternion algebra `ℍ[R, c₁, c₂, c₃]`
bundled as a `QuadraticForm R ℍ[R, c₁, c₂, c₃]`. -/
def normSqQuadraticForm : QuadraticForm R ℍ[R, c₁, c₂, c₃] where
  toFun a := (a * star a).re
  toFun_smul r a := by
    simp only [re_mul, re_star, imI_star, imJ_star, imK_star, re_smul, imI_smul, imJ_smul,
      imK_smul, smul_eq_mul]
    ring
  exists_companion' := by
    refine ⟨LinearMap.mk₂ R (fun a b ↦ (a * star b + b * star a).re)
      (fun a₁ a₂ b ↦ by simp [add_mul, mul_add]; ring)
      (fun r a b ↦ by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; ring)
      (fun a b₁ b₂ ↦ by simp [mul_add, add_mul]; ring)
      (fun r a b ↦ by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; ring),
      fun a b ↦ ?_⟩
    simp only [LinearMap.mk₂_apply, star_add, mul_add, add_mul, re_add]
    ring

@[simp]
theorem normSqQuadraticForm_apply (a : ℍ[R, c₁, c₂, c₃]) :
    normSqQuadraticForm c₁ c₂ c₃ a = (a * star a).re :=
  rfl

theorem normSqQuadraticForm_apply' (a : ℍ[R, c₁, c₂, c₃]) :
    normSqQuadraticForm c₁ c₂ c₃ a =
      a.re ^ 2 + c₂ * a.re * a.imI - c₁ * a.imI ^ 2
        - c₃ * a.imJ ^ 2 - c₂ * c₃ * a.imJ * a.imK + c₁ * c₃ * a.imK ^ 2 := by
  simp only [normSqQuadraticForm_apply, re_mul, re_star, imI_star, imJ_star, imK_star]
  ring

/-- **Hurwitz composition-algebra identity**: the reduced norm quadratic form on any quaternion
algebra `ℍ[R, c₁, c₂, c₃]` is multiplicative. -/
theorem normSqQuadraticForm_mul (a b : ℍ[R, c₁, c₂, c₃]) :
    normSqQuadraticForm c₁ c₂ c₃ (a * b) =
      normSqQuadraticForm c₁ c₂ c₃ a * normSqQuadraticForm c₁ c₂ c₃ b :=
  coe_injective (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) <| by
    simp only [normSqQuadraticForm_apply]
    conv_lhs =>
      rw [← mul_star_eq_coe, star_mul, mul_assoc, ← mul_assoc b, b.mul_star_eq_coe,
        coe_commutes, ← mul_assoc, a.mul_star_eq_coe, ← coe_mul]

@[simp]
theorem normSqQuadraticForm_star (a : ℍ[R, c₁, c₂, c₃]) :
    normSqQuadraticForm c₁ c₂ c₃ (star a) = normSqQuadraticForm c₁ c₂ c₃ a := by
  simp only [normSqQuadraticForm_apply, star_star, star_comm_self']

@[simp]
theorem normSqQuadraticForm_coe (x : R) :
    normSqQuadraticForm c₁ c₂ c₃ (x : ℍ[R, c₁, c₂, c₃]) = x ^ 2 := by
  rw [normSqQuadraticForm_apply, star_coe, ← coe_mul, re_coe, _root_.sq]

theorem normSqQuadraticForm_polar (a b : ℍ[R, c₁, c₂, c₃]) :
    polar (normSqQuadraticForm c₁ c₂ c₃) a b = (a * star b + b * star a).re := by
  simp only [polar, normSqQuadraticForm_apply, star_add, mul_add, add_mul, re_add]
  ring

/-- When `c₂ = 0`, the reduced norm quadratic form on `ℍ[R, c₁, 0, c₃]` is isometric to the
diagonal quadratic form `weightedSumSquares R ![1, -c₁, -c₃, c₁ * c₃]`. -/
def normSqQuadraticFormIsometryEquivWeightedSumSquares (c₁ c₃ : R) :
    (normSqQuadraticForm c₁ 0 c₃).IsometryEquiv
      (QuadraticMap.weightedSumSquares R ![1, -c₁, -c₃, c₁ * c₃]) where
  toLinearEquiv :=
    { toFun := fun a ↦ ![a.re, a.imI, a.imJ, a.imK]
      invFun := fun v ↦ ⟨v 0, v 1, v 2, v 3⟩
      map_add' := fun a b ↦ by
        ext i
        fin_cases i <;> rfl
      map_smul' := fun r a ↦ by
        ext i
        fin_cases i <;> rfl
      left_inv := fun a ↦ by
        ext <;> rfl
      right_inv := fun v ↦ by
        ext i
        fin_cases i <;> rfl }
  map_app' := fun a ↦ by
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
      normSqQuadraticForm_apply']
    ring

end CommRing

end QuaternionAlgebra

namespace Quaternion

variable {R : Type*} [CommRing R]

@[simp]
theorem normSqQuadraticForm_apply (a : ℍ[R]) :
    QuaternionAlgebra.normSqQuadraticForm (-1) 0 (-1) a = Quaternion.normSq a :=
  rfl

/-- Over any strictly ordered commutative ring, the norm-squared quadratic form on Hamilton
quaternions `ℍ[R]` is positive definite. -/
theorem normSqQuadraticForm_posDef [LinearOrder R] [IsStrictOrderedRing R] :
    (QuaternionAlgebra.normSqQuadraticForm (-1 : R) 0 (-1)).PosDef := by
  intro a ha
  rw [QuaternionAlgebra.normSqQuadraticForm_apply']
  have hsq : a.re ^ 2 + 0 * a.re * a.imI - (-1) * a.imI ^ 2 - (-1) * a.imJ ^ 2 -
      0 * (-1) * a.imJ * a.imK + (-1) * (-1) * a.imK ^ 2 =
      a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by ring
  rw [hsq]
  have hnonneg : 0 ≤ a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by positivity
  refine lt_of_le_of_ne hnonneg (fun h0 ↦ ha ?_)
  have h0' : a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 0 := h0.symm
  have hre : a.re ^ 2 = 0 := by
    nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
  have hi : a.imI ^ 2 = 0 := by
    nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
  have hj : a.imJ ^ 2 = 0 := by
    nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
  have hk : a.imK ^ 2 = 0 := by
    nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
  ext
  · exact sq_eq_zero_iff.mp hre
  · exact sq_eq_zero_iff.mp hi
  · exact sq_eq_zero_iff.mp hj
  · exact sq_eq_zero_iff.mp hk

end Quaternion
