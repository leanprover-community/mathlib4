/-
Copyright (c) 2025 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-!
# Weierstrass equations and the nonsingular condition in affine coordinates

Let `W` be a Weierstrass curve over a commutative ring `R` with coefficients `aᵢ`. An _affine point_
on `W` is a tuple `(x, y)` of elements in `R` satisfying the _Weierstrass equation_ `W(X, Y) = 0` in
_affine coordinates_, where `W(X, Y) := Y² + a₁XY + a₃Y - (X³ + a₂X² + a₄X + a₆)`. It is
_nonsingular_ if its partial derivatives `W_X(x, y)` and `W_Y(x, y)` generate the unit ideal `R`.

This file defines polynomials associated to Weierstrass equations and the nonsingular condition in
affine coordinates. The group law on the actual type of nonsingular points in affine coordinates
will be defined in `Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean`, based on the
formulae for group operations in `Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Formula.lean`.

## Main definitions

* `WeierstrassCurve.Affine.Equation`: the Weierstrass equation in affine coordinates.
* `WeierstrassCurve.Affine.Nonsingular`: the nonsingular condition in affine coordinates.

## Main statements

* `WeierstrassCurve.Affine.equation_iff_nonsingular`: an elliptic curve in affine coordinates is
  nonsingular at every point.

## Implementation notes

All definitions and lemmas for Weierstrass curves in affine coordinates live in the namespace
`WeierstrassCurve.Affine` to distinguish them from those in other coordinates. This is simply an
abbreviation for `WeierstrassCurve` that can be converted using `WeierstrassCurve.toAffine`.

## References

{cite "silverman2009"}[J Silverman, _The Arithmetic of Elliptic Curves_]

## Tags

elliptic curve, affine, Weierstrass equation, nonsingular
-/

@[expose] public section

open Polynomial

open scoped Polynomial.Bivariate

local macro "eval_simp" : tactic =>
  `(tactic| simp only [eval_C, eval_X, eval_neg, eval_add, eval_sub, eval_mul, eval_pow, evalEval])

local macro "map_simp" : tactic =>
  `(tactic| simp only [map_ofNat, map_neg, map_add, map_sub, map_mul, map_pow, map_div₀,
    Polynomial.map_ofNat, map_C, map_X, Polynomial.map_neg, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_div, coe_mapRingHom,
    WeierstrassCurve.map])

variable {R S A F B : Type*}

namespace WeierstrassCurve

/-! ## Affine coordinates -/

variable (R) in
/-- An abbreviation for a Weierstrass curve in affine coordinates. -/
abbrev Affine :=
  WeierstrassCurve R

/-- The conversion from a Weierstrass curve to affine coordinates. -/
abbrev toAffine (W : WeierstrassCurve R) : Affine R :=
  W

variable [CommRing R] [CommRing S] [CommRing A] [CommRing B] [Field F]

namespace Affine

section CommRing

variable {W : Affine R}

/-! ## Weierstrass equations in affine coordinates -/

variable (W) in
/-- The polynomial `W(X, Y) := Y² + a₁XY + a₃Y - (X³ + a₂X² + a₄X + a₆)` associated to a Weierstrass
curve `W` over a ring `R` in affine coordinates.

For ease of polynomial manipulation, this is represented as a term of type `R[X][X]`, where the
inner variable represents `X` and the outer variable represents `Y`. For clarity, the alternative
notations `Y` and `R[X][Y]` are provided in the `Polynomial.Bivariate` scope to represent the outer
variable and the bivariate polynomial ring `R[X][X]` respectively. -/
noncomputable def polynomial : R[X][Y] :=
  Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y - C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)

lemma polynomial_eq : W.polynomial = Cubic.toPoly
    ⟨0, 1, Cubic.toPoly ⟨0, 0, W.a₁, W.a₃⟩, Cubic.toPoly ⟨-1, -W.a₂, -W.a₄, -W.a₆⟩⟩ := by
  simp_rw [polynomial, Cubic.toPoly]
  map_simp
  simp only [C_0, C_1]
  ring1

lemma polynomial_ne_zero [Nontrivial R] : W.polynomial ≠ 0 := by
  rw [polynomial_eq]
  exact Cubic.ne_zero_of_b_ne_zero one_ne_zero

@[simp]
lemma degree_polynomial [Nontrivial R] : W.polynomial.degree = 2 := by
  rw [polynomial_eq]
  exact Cubic.degree_of_b_ne_zero' one_ne_zero

@[simp]
lemma natDegree_polynomial [Nontrivial R] : W.polynomial.natDegree = 2 := by
  rw [polynomial_eq]
  exact Cubic.natDegree_of_b_ne_zero' one_ne_zero

lemma monic_polynomial : W.polynomial.Monic := by
  simpa only [polynomial_eq] using Cubic.monic_of_b_eq_one'

lemma irreducible_polynomial [IsDomain R] : Irreducible W.polynomial := by
  by_contra h
  rcases (monic_polynomial.not_irreducible_iff_exists_add_mul_eq_coeff natDegree_polynomial).mp h
    with ⟨f, g, h0, h1⟩
  simp only [polynomial_eq, Cubic.coeff_eq_c, Cubic.coeff_eq_d] at h0 h1
  apply_fun degree at h0 h1
  rw [Cubic.degree_of_a_ne_zero' <| neg_ne_zero.mpr <| one_ne_zero' R, degree_mul] at h0
  apply (h1.symm.le.trans Cubic.degree_of_b_eq_zero').not_gt
  rcases Nat.WithBot.add_eq_three_iff.mp h0.symm with h | h | h | h
  iterate 2 rw [degree_add_eq_right_of_degree_lt] <;> simp only [h] <;> decide
  iterate 2 rw [degree_add_eq_left_of_degree_lt] <;> simp only [h] <;> decide

lemma evalEval_polynomial (x y : R) : W.polynomial.evalEval x y =
    y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  simp only [polynomial]
  eval_simp
  rw [add_mul, ← add_assoc]

@[simp]
lemma evalEval_polynomial_zero : W.polynomial.evalEval 0 0 = -W.a₆ := by
  simp only [evalEval_polynomial, zero_add, zero_sub, mul_zero, zero_pow <| Nat.succ_ne_zero _]

variable (W) in
/--
The proposition that an affine point `(x, y)` lies in a Weierstrass curve `W`.

In other words, it satisfies the Weierstrass equation `W(X, Y) = 0`.
-/
def Equation (x y : R) : Prop :=
  W.polynomial.evalEval x y = 0

lemma equation_iff' (x y : R) : W.Equation x y ↔
    y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 := by
  rw [Equation, evalEval_polynomial]

lemma equation_iff (x y : R) : W.Equation x y ↔
    y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  rw [equation_iff', sub_eq_zero]

@[simp]
lemma equation_zero : W.Equation 0 0 ↔ W.a₆ = 0 := by
  rw [Equation, evalEval_polynomial_zero, neg_eq_zero]

lemma equation_iff_variableChange (x y : R) :
    W.Equation x y ↔ (VariableChange.mk 1 x 0 y • W).toAffine.Equation 0 0 := by
  rw [equation_iff', ← neg_eq_zero, equation_zero, variableChange_a₆, inv_one, Units.val_one]
  congr! 1
  ring1

/-! ## The nonsingular condition in affine coordinates -/

variable (W) in
/-- The partial derivative `W_X(X, Y)` with respect to `X` of the polynomial `W(X, Y)` associated to
a Weierstrass curve `W` in affine coordinates. -/
-- TODO: define this in terms of `Polynomial.derivative`.
noncomputable def polynomialX : R[X][Y] :=
  C (C W.a₁) * Y - C (C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄)

lemma evalEval_polynomialX (x y : R) :
    W.polynomialX.evalEval x y = W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) := by
  simp only [polynomialX]
  eval_simp

@[simp]
lemma evalEval_polynomialX_zero : W.polynomialX.evalEval 0 0 = -W.a₄ := by
  simp only [evalEval_polynomialX, zero_add, zero_sub, mul_zero, zero_pow <| Nat.succ_ne_zero _]

variable (W) in
/-- The partial derivative `W_Y(X, Y)` with respect to `Y` of the polynomial `W(X, Y)` associated to
a Weierstrass curve `W` in affine coordinates. -/
-- TODO: define this in terms of `Polynomial.derivative`.
noncomputable def polynomialY : R[X][Y] :=
  C (C 2) * Y + C (C W.a₁ * X + C W.a₃)

lemma evalEval_polynomialY (x y : R) : W.polynomialY.evalEval x y = 2 * y + W.a₁ * x + W.a₃ := by
  simp only [polynomialY]
  eval_simp
  rw [← add_assoc]

@[simp]
lemma evalEval_polynomialY_zero : W.polynomialY.evalEval 0 0 = W.a₃ := by
  simp only [evalEval_polynomialY, zero_add, mul_zero]

variable (W) in
/--
The proposition that an affine point `(x, y)` on a Weierstrass curve `W` is nonsingular.

In other words, `W_X(x, y)` and `W_Y(x, y)` generate the unit ideal `R`.

Note that this definition is only mathematically accurate for certain rings `R` whose Picard group
has trivial 12-torsion, such as a field or a PID.
-/
def Nonsingular (x y : R) : Prop :=
  W.Equation x y ∧ IsCoprime (W.polynomialX.evalEval x y) (W.polynomialY.evalEval x y)

lemma nonsingular_iff (x y : R) : W.Nonsingular x y ↔ W.Equation x y ∧
    IsCoprime (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) (2 * y + W.a₁ * x + W.a₃) := by
  rw [Nonsingular, evalEval_polynomialX, evalEval_polynomialY]

@[deprecated (since := "2026-12-17")] alias nonsingular_iff' := nonsingular_iff

@[simp]
lemma nonsingular_zero : W.Nonsingular 0 0 ↔ W.a₆ = 0 ∧ IsCoprime W.a₃ W.a₄ := by
  simp [Nonsingular, isCoprime_comm, IsCoprime.neg_right_iff]

lemma nonsingular_iff_variableChange (x y : R) :
    W.Nonsingular x y ↔ (VariableChange.mk 1 x 0 y • W).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff, equation_iff_variableChange, nonsingular_iff]
  congr! 2 <;> simp [variableChange_def] <;> ring1

private lemma equation_zero_iff_nonsingular_zero_of_isUnit_Δ (hΔ : IsUnit W.Δ) :
    W.Equation 0 0 ↔ W.Nonsingular 0 0 := by
  rw [equation_zero, nonsingular_zero, iff_self_and]
  exact fun h ↦ ⟨↑hΔ.unit⁻¹ * W.a₃ * (W.b₄ * (W.b₂ + 8 * W.a₂) - W.a₂ * W.c₄ - 27 * W.b₆),
    ↑hΔ.unit⁻¹ * (W.b₄ - W.a₄) * (W.c₄ - 8 * W.b₄),
    by linear_combination (norm := (simp only [b₂, b₄, b₆, b₈, c₄, Δ, h]; ring1)) hΔ.val_inv_mul⟩

lemma equation_iff_nonsingular_of_isUnit_Δ {x y : R} (hΔ : IsUnit W.Δ) :
    W.Equation x y ↔ W.Nonsingular x y := by
  rw [equation_iff_variableChange, nonsingular_iff_variableChange,
    equation_zero_iff_nonsingular_zero_of_isUnit_Δ <| by simpa [variableChange_Δ]]

lemma equation_iff_nonsingular [W.IsElliptic] {x y : R} : W.Equation x y ↔ W.Nonsingular x y :=
  equation_iff_nonsingular_of_isUnit_Δ W.isUnit_Δ

/-! ### Maps and base changes -/

variable (W) (f : R →+* S)

/-- The Weierstrass curve in affine coordinates mapped over a ring homomorphism `f : R →+* S`. -/
abbrev map : Affine S :=
  WeierstrassCurve.map W f

variable (S) in
/-- The Weierstrass curve in affine coordinates base changed to an algebra `S` over `R`. -/
@[simps!]
abbrev baseChange [Algebra R S] : Affine S :=
  WeierstrassCurve.baseChange W S

/-- The notation `\textf` for `WeierstrassCurve.Affine.baseChange S W`. -/
scoped notation:max W:max "⁄" S:max => baseChange S W

lemma map_polynomial : (W.map f).polynomial = W.polynomial.map (mapRingHom f) := by
  simp only [polynomial]
  map_simp

variable {W} in
lemma Equation.map {x y : R} (h : W.Equation x y) : (W.map f).Equation (f x) (f y) := by
  rw [Equation, map_polynomial, map_mapRingHom_evalEval, h, map_zero]

variable {f} in
lemma map_equation (hf : Function.Injective f) (x y : R) :
    (W.map f).Equation (f x) (f y) ↔ W.Equation x y := by
  simp only [Equation, map_polynomial, map_mapRingHom_evalEval, map_eq_zero_iff f hf]

lemma map_polynomialX : (W.map f).polynomialX = W.polynomialX.map (mapRingHom f) := by
  simp only [polynomialX]
  map_simp

lemma map_polynomialY : (W.map f).polynomialY = W.polynomialY.map (mapRingHom f) := by
  simp only [polynomialY]
  map_simp

variable {W} in
lemma Nonsingular.map {x y : R} (h : W.Nonsingular x y) : (W.map f).Nonsingular (f x) (f y) := by
  simp only [Nonsingular, map_polynomialX, map_polynomialY, map_mapRingHom_evalEval]
  exact ⟨h.left.map f, h.right.map f⟩

variable [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Algebra R B] [Algebra S B]
  [IsScalarTower R S B] (f : A →ₐ[S] B)

lemma map_baseChange : (W⁄A).map f = W⁄B :=
  WeierstrassCurve.map_baseChange W f

lemma baseChange_polynomial : (W⁄B).polynomial = (W⁄A).polynomial.map (mapRingHom f) := by
  rw [← map_polynomial, map_baseChange]

variable {W} in
lemma Equation.baseChange {x y : A} (h : (W⁄A).Equation x y) : (W⁄B).Equation (f x) (f y) := by
  convert h.map f.toRingHom using 1
  rw [AlgHom.toRingHom_eq_coe, map_baseChange]

variable {f} in
lemma baseChange_equation (hf : Function.Injective f) (x y : A) :
    (W⁄B).Equation (f x) (f y) ↔ (W⁄A).Equation x y := by
  rw [← map_equation _ hf, AlgHom.toRingHom_eq_coe, map_baseChange, RingHom.coe_coe]

lemma baseChange_polynomialX : (W⁄B).polynomialX = (W⁄A).polynomialX.map (mapRingHom f) := by
  rw [← map_polynomialX, map_baseChange]

lemma baseChange_polynomialY : (W⁄B).polynomialY = (W⁄A).polynomialY.map (mapRingHom f) := by
  rw [← map_polynomialY, map_baseChange]

variable {W} in
lemma Nonsingular.baseChange {x y : A} (h : (W⁄A).Nonsingular x y) :
    (W⁄B).Nonsingular (f x) (f y) := by
  convert h.map f.toRingHom using 1
  rw [AlgHom.toRingHom_eq_coe, map_baseChange]

end CommRing

section Field

/-! ## Weierstrass curves over fields -/

variable {W : Affine F}

lemma nonsingular_iff_of_field (x y : F) : W.Nonsingular x y ↔ W.Equation x y ∧
    (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ≠ 0 ∨ 2 * y + W.a₁ * x + W.a₃ ≠ 0) := by
  rw [nonsingular_iff, Semifield.isCoprime_iff]

@[deprecated equation_iff_nonsingular_of_isUnit_Δ +typeChanged (since := "2026-12-08")]
lemma equation_iff_nonsingular_of_Δ_ne_zero {x y : F} (hΔ : W.Δ ≠ 0) :
    W.Equation x y ↔ W.Nonsingular x y :=
  equation_iff_nonsingular_of_isUnit_Δ hΔ.isUnit

variable (W) in
lemma map_nonsingular {f : F →+* S} (hf : Function.Injective f) (x y : F) :
    (W.map f).Nonsingular (f x) (f y) ↔ W.Nonsingular x y := by
  simp [Nonsingular, W.map_equation hf, map_polynomialX, map_polynomialY, map_mapRingHom_evalEval,
    hf.nontrivial]

lemma baseChange_nonsingular [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B] (W : Affine R) {f : F →ₐ[S] B}
    (hf : Function.Injective f) (x y : F) :
    (W⁄B).Nonsingular (f x) (f y) ↔ (W⁄F).Nonsingular x y := by
  rw [← map_nonsingular _ hf, AlgHom.toRingHom_eq_coe, map_baseChange, RingHom.coe_coe]

end Field

end Affine

end WeierstrassCurve
