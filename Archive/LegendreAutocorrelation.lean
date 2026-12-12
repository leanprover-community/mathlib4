/-
Copyright (c) 2026 Tim Timoshkin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Timoshkin
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Autocorrelation of Legendre signs on an elliptic curve

Let `E : y² = f(x)`, `f(x) = x³ + a₂x² + a₄x + a₆`, be an elliptic curve over a finite field `F`
of odd characteristic, and let `χ` be the quadratic character of `F`. Put `ε(O) = 0`,
`ε(P) = χ(y(P))` and

  `A(T) = Σ_{U ∈ E(F)} ε(U) · ε(U + T)`.

## Main results

* `LegendreAutocorrelation.autocorrelation_odd`: if `f` has no root in `F` (so that `E(F)` has
  odd order), then for every point `T = (t, y_T)`

  `A(T) = −χ(−1) · a(E_{∞,t})`, where `a(E_{∞,t}) = −1 − Σₓ χ((x − t)·f(x))`.

* `LegendreAutocorrelation.autocorrelation`: in general, for `T = (t, y_T)` with `y_T ≠ 0`,

  `A(T) = −χ(−1)·(a(E_{∞,t}) + Σ_{f(e)=0} χ(t − e)·a(E_{e,t}))`,

  where `a(E_{e,t}) = −Σₓ χ((x − t)·f(x)/(x − e))`.

The sums `a(E_{∞,t})` and `a(E_{e,t})` are the traces of Frobenius of the genus one curves
`w² = (x − t)·f(x)` and `w² = (x − t)·f(x)/(x − e)`. This file defines them directly as character
sums (`apInf`, `apRoot`) and does not relate them to point counts on those curves.

## Proof outline

1. `chord_lemma`: `x(R + S) − x(R − S) = −4·y_R·y_S/(x_R − x_S)²`.
2. `pointwise`: `ε(U)·ε(U + T) = χ(−1)·ξ_t(2U + T)`, where `ξ_t(P) = χ(x(P) − t)`, `ξ_t(O) = 1`.
3. `sum_double_shift`: without 2-torsion, `U ↦ 2U + T` is a bijection of the group of points.
4. `sum_xi`: over each `x` lie `1 + χ(f(x))` points, so
   `Σ_P ξ_t(P) = 1 + Σₓ χ((x − t)·f(x))`.

In the general case doubling is not a bijection, and its fibres are counted instead of using the
injectivity of the Kummer map: `δ_e(P) = χ(x(P) − e)` is a homomorphism (`delta_add`),
`Σ δ_e = 0` (`sum_delta`), `Σ δ_e δ_e′ = 0` (`sum_delta_delta`), and comparing sums of squares
gives `#{U : 2U = Q} = 1 + Σ_e δ_e(Q)` (`halfCount_eq_bfun`).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace LegendreAutocorrelation

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## The chord lemma in purely algebraic form -/

section Chord

/-- The `x`-coordinate of the sum of two affine points with distinct `x`-coordinates. -/
def chordX (a2 x1 y1 x2 y2 : F) : F := ((y2 - y1) / (x2 - x1)) ^ 2 - a2 - x1 - x2

omit [Fintype F] [DecidableEq F] in
/-- **Chord lemma.** For `R = (x₁, y₁)` and `S = (x₂, y₂)` with `x₁ ≠ x₂`:
`x(R + S) − x(R − S) = −4·y₁y₂/(x₁ − x₂)²`. The curve equation is not used. -/
theorem chord_lemma (a2 : F) {x1 x2 : F} (y1 y2 : F) (hx : x1 ≠ x2) :
    chordX a2 x1 y1 x2 y2 - chordX a2 x1 y1 x2 (-y2) = -4 * y1 * y2 / (x1 - x2) ^ 2 := by
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold chordX
  field_simp
  ring

/-- **Sign form.** `χ(x(R + S) − x(R − S)) = χ(−1)·χ(y₁)·χ(y₂)`. -/
theorem chord_sign (a2 : F) {x1 x2 : F} (y1 y2 : F) (h2 : (2 : F) ≠ 0) (hx : x1 ≠ x2) :
    quadraticChar F (chordX a2 x1 y1 x2 y2 - chordX a2 x1 y1 x2 (-y2)) =
      quadraticChar F (-1) * quadraticChar F y1 * quadraticChar F y2 := by
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have key : chordX a2 x1 y1 x2 y2 - chordX a2 x1 y1 x2 (-y2)
      = (-1) * (y1 * y2) * (2 / (x1 - x2)) ^ 2 := by
    rw [chord_lemma a2 y1 y2 hx]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_mul, quadraticChar_sq_one' (div_ne_zero h2 hd)]
  ring

end Chord

/-! ## The group of points, the signs and the autocorrelation -/

section Curve

variable (W : WeierstrassCurve.Affine F)

/-- The points of a curve over a finite field form a finite set. -/
noncomputable instance instFintypePoint : Fintype W.Point := by
  classical
  refine Fintype.ofInjective
    (fun P : W.Point ↦ match P with
      | .zero => (none : Option (F × F))
      | .some x y _ => some (x, y)) ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hEq
  · rfl
  · cases hEq
  · cases hEq
  · simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    rfl

/-- `ε(P) = χ(y(P))`, `ε(O) = 0`. -/
def eps : W.Point → ℤ
  | .zero => 0
  | .some _ y _ => quadraticChar F y

/-- `ξ_t(P) = χ(x(P) − t)`, `ξ_t(O) = 1`. -/
def xi (t : F) : W.Point → ℤ
  | .zero => 1
  | .some x _ _ => quadraticChar F (x - t)

@[simp] lemma eps_zero : eps W 0 = 0 := rfl
@[simp] lemma eps_some {x y : F} (h : W.Nonsingular x y) :
    eps W (.some x y h) = quadraticChar F y := rfl
@[simp] lemma xi_zero (t : F) : xi W t 0 = 1 := rfl
@[simp] lemma xi_some (t : F) {x y : F} (h : W.Nonsingular x y) :
    xi W t (.some x y h) = quadraticChar F (x - t) := rfl

variable {W}

/-- The chord lemma in Mathlib's notation (`a₁ = a₃ = 0`). -/
lemma chord_sign_W (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (h2 : (2 : F) ≠ 0)
    {x1 x2 : F} (y1 y2 : F) (hx : x1 ≠ x2) :
    quadraticChar F (W.addX x1 x2 (W.slope x1 x2 y1 y2)
        - W.addX x1 x2 (W.slope x1 x2 y1 (W.negY x2 y2))) =
      quadraticChar F (-1) * quadraticChar F y1 * quadraticChar F y2 := by
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have key : W.addX x1 x2 (W.slope x1 x2 y1 y2) - W.addX x1 x2 (W.slope x1 x2 y1 (W.negY x2 y2))
      = (-1) * (y1 * y2) * (2 / (x1 - x2)) ^ 2 := by
    rw [slope_of_X_ne hx, slope_of_X_ne hx]
    simp only [addX, negY, ha1, ha3]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_mul, quadraticChar_sq_one' (div_ne_zero h2 hd)]
  ring

lemma chi_neg_one_sq :
    quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
  rw [← pow_two]
  exact quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)

/-- Pointwise identity: `ε(U)·ε(U + T) = χ(−1)·ξ_t(U + T + U)`. -/
lemma pointwise (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    {t yT : F} (hT : W.Nonsingular t yT) (U : W.Point) :
    eps W U * eps W (U + .some t yT hT) =
      quadraticChar F (-1) * xi W t (U + .some t yT hT + U) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hT0 : (Point.some t yT hT : W.Point) ≠ 0 := Point.some_ne_zero hT
  rcases U with _ | ⟨x2, y2, h2'⟩
  · -- U = O
    simp only [← Point.zero_def, zero_add, add_zero, eps_zero, zero_mul, xi_some, sub_self,
      quadraticChar_zero, mul_zero]
  · rcases hR : (Point.some x2 y2 h2' + Point.some t yT hT : W.Point) with _ | ⟨x1, y1, h1⟩
    · -- U + T = O, that is, U = −T
      have hUT : (Point.some x2 y2 h2' : W.Point) = -Point.some t yT hT :=
        eq_neg_of_add_eq_zero_left hR
      have hx2 : x2 = t := by
        rw [Point.neg_some] at hUT
        exact (Point.some.inj hUT).1
      simp only [← Point.zero_def, zero_add, eps_zero, mul_zero, xi_some, hx2, sub_self,
        quadraticChar_zero]
    · by_cases hx : x1 = x2
      · rcases (Point.X_eq_iff (h₁ := h1) (h₂ := h2')).mp hx with hRS | hRS
        · -- U + T = U, so T = O: contradiction
          exfalso
          apply hT0
          have := hR.trans hRS
          simp at this
        · -- U + T = −U, so U + T + U = O
          have hsum : (Point.some x1 y1 h1 : W.Point) + Point.some x2 y2 h2' = 0 := by
            rw [hRS, neg_add_cancel]
          rw [hsum]
          rw [Point.neg_some] at hRS
          have hy1 : y1 = W.negY x2 y2 := (Point.some.inj hRS).2
          have hy1' : y1 = -y2 := by simpa [negY, ha1, ha3] using hy1
          have hy2 : y2 ≠ 0 := by
            intro hy0
            apply hT0
            have hRS' : (Point.some x1 y1 h1 : W.Point) = Point.some x2 y2 h2' := by
              have : x1 = x2 ∧ y1 = y2 := ⟨hx, by rw [hy1', hy0, neg_zero]⟩
              obtain ⟨rfl, rfl⟩ := this
              rfl
            have := hR.trans hRS'
            simp at this
          simp only [eps_some, xi_zero, mul_one, hy1']
          rw [show -y2 = (-1) * y2 by ring, map_mul]
          have hsq : quadraticChar F y2 * quadraticChar F y2 = 1 := by
            rw [← pow_two]; exact quadraticChar_sq_one hy2
          linear_combination (quadraticChar F (-1)) * hsq
      · -- general case: x(U + T) ≠ x(U)
        have hsum := Point.add_of_X_ne (h₁ := h1) (h₂ := h2') hx
        rw [hsum, xi_some, eps_some, eps_some]
        -- x((U+T) − U) = t
        have hdiff : (Point.some x1 y1 h1 : W.Point) + -Point.some x2 y2 h2'
            = Point.some t yT hT := by
          rw [← hR]; abel
        rw [Point.neg_some, Point.add_of_X_ne hx] at hdiff
        have ht : W.addX x1 x2 (W.slope x1 x2 y1 (W.negY x2 y2)) = t :=
          (Point.some.inj hdiff).1
        rw [← ht, chord_sign_W ha1 ha3 h2 y1 y2 hx]
        linear_combination
          (quadraticChar F y1 * quadraticChar F y2) * (chi_neg_one_sq (F := F)).symm

variable (W) in
/-- The right-hand side of the equation: `f(x) = x³ + a₂x² + a₄x + a₆`. -/
def fcub (x : F) : F := x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆

variable (W) in
/-- The trace of `E_{∞,t} : w² = (x − t)·f(x)`, namely `−1 − Σₓ χ((x − t)·f(x))`. -/
def apInf (t : F) : ℤ := -1 - ∑ x : F, quadraticChar F ((x - t) * fcub W x)

variable (W) in
/-- The autocorrelation `A(T) = Σ_{U ∈ E(F)} ε(U)·ε(U + T)`. -/
noncomputable def autocorr (T : W.Point) : ℤ := ∑ U : W.Point, eps W U * eps W (U + T)

omit [Fintype F] [DecidableEq F] in
lemma equation_iff_sq (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (x y : F) :
    W.Equation x y ↔ y ^ 2 = fcub W x := by
  rw [equation_iff, ha1, ha3]
  unfold fcub
  constructor <;> intro h <;> linear_combination h

omit [Fintype F] in
/-- If `f` has no roots, the curve has no points of order 2. -/
lemma eq_zero_of_add_self (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    (hnoroot : ∀ x, fcub W x ≠ 0) (P : W.Point) (hP : P + P = 0) : P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exfalso
    have hneg : (Point.some x y h : W.Point) = -Point.some x y h :=
      eq_neg_of_add_eq_zero_left hP
    rw [Point.neg_some] at hneg
    have hy : y = W.negY x y := (Point.some.inj hneg).2
    have hy0 : y = 0 := by
      simp only [negY, ha1, ha3, zero_mul, sub_zero] at hy
      have h2y : (2 : F) * y = 0 := by linear_combination hy
      rcases mul_eq_zero.mp h2y with h' | h'
      · exact absurd h' (Ring.two_ne_zero hF)
      · exact h'
    apply hnoroot x
    have heq := (equation_iff_sq ha1 ha3 x y).mp h.1
    rw [hy0] at heq
    linear_combination -heq

/-- Without 2-torsion, `U ↦ U + T + U` is a bijection of the group of points. -/
lemma sum_double_shift (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    (hnoroot : ∀ x, fcub W x ≠ 0) (T : W.Point) (g : W.Point → ℤ) :
    ∑ U : W.Point, g (U + T + U) = ∑ P : W.Point, g P := by
  have hinj : Function.Injective (fun U : W.Point ↦ U + T + U) := by
    intro U V hUV
    have hd : (U - V) + (U - V) = 0 := by
      have h0 : U + T + U - (V + T + V) = 0 := by
        simp only at hUV
        rw [hUV, sub_self]
      rw [← h0]; abel
    exact sub_eq_zero.mp (eq_zero_of_add_self ha1 ha3 hF hnoroot _ hd)
  exact (Equiv.ofBijective _ hinj.bijective_of_finite).sum_comp g

variable [W.IsElliptic]

/-- The points of an elliptic curve are `O` and the solutions of the equation. -/
noncomputable def pointEquivOpt : W.Point ≃ Option {xy : F × F // W.Equation xy.1 xy.2} where
  toFun P := match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  invFun o := match o with
    | none => .zero
    | some s => .some s.val.1 s.val.2 (equation_iff_nonsingular.mp s.property)
  left_inv P := by rcases P with _ | _ <;> rfl
  right_inv o := by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl

/-- `Σ_P ξ_t(P) = 1 + Σₓ χ(x − t)·(χ(f(x)) + 1)`: over each `x` lie `1 + χ(f(x))` points. -/
lemma sum_xi (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) (t : F) :
    ∑ P : W.Point, xi W t P =
      1 + ∑ x : F, quadraticChar F (x - t) * (quadraticChar F (fcub W x) + 1) := by
  classical
  rw [Fintype.sum_equiv (pointEquivOpt (W := W)) (xi W t)
      (fun o ↦ match o with | none => 1 | some s => quadraticChar F (s.val.1 - t))
      (by rintro (_ | ⟨x, y, h⟩) <;> rfl)]
  rw [Fintype.sum_option]
  congr 1
  change ∑ s : {xy : F × F // W.Equation xy.1 xy.2}, quadraticChar F (s.val.1 - t) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun xy : F × F ↦ W.Equation xy.1 xy.2))
      (by simp) (fun xy ↦ quadraticChar F (xy.1 - t))]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [equation_iff_sq ha1 ha3]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hc := quadraticChar_card_sqrts hF (fcub W x)
  rw [← hc]
  congr 2
  ext y
  simp

/-- **Odd group order.** If `f` has no roots in `F` (so that `E(F)` has odd order),
then for every point `T = (t, y_T)` of `E(F)`:

  `A(T) = −χ(−1) · a(E_{∞,t})`, where `E_{∞,t} : w² = (x − t)·f(x)`. -/
theorem autocorrelation_odd (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    (hnoroot : ∀ x, fcub W x ≠ 0) {t yT : F} (hT : W.Nonsingular t yT) :
    autocorr W (.some t yT hT) = -quadraticChar F (-1) * apInf W t := by
  unfold autocorr apInf
  simp_rw [pointwise ha1 ha3 hF hT]
  rw [← Finset.mul_sum, sum_double_shift ha1 ha3 hF hnoroot _ (xi W t), sum_xi ha1 ha3 hF t]
  have hsum0 : ∑ x : F, quadraticChar F (x - t) = 0 := by
    rw [show (∑ x : F, quadraticChar F (x - t)) = ∑ x : F, quadraticChar F x from
      (Equiv.subRight t).sum_comp (fun x ↦ quadraticChar F x)]
    exact quadraticChar_sum_zero hF
  have hsplit : ∑ x : F, quadraticChar F (x - t) * (quadraticChar F (fcub W x) + 1)
      = ∑ x : F, quadraticChar F ((x - t) * fcub W x) + ∑ x : F, quadraticChar F (x - t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul]
    ring
  rw [hsplit, hsum0]
  ring

/-! ## Auxiliary curves for the general case -/

variable (W) in
/-- `g_e(x) = f(x)/(x − e)` for a root `e` of `f`. -/
def gRoot (e x : F) : F := x ^ 2 + (W.a₂ + e) * x + (W.a₄ + e * (W.a₂ + e))

variable (W) in
/-- The trace of `E_{e,t} : w² = (x − t)·f(x)/(x − e)`, namely `−Σₓ χ((x − t)·g_e(x))`. -/
def apRoot (t e : F) : ℤ := -∑ x : F, quadraticChar F ((x - t) * gRoot W e x)

end Curve

/-! ## The character sum over a quadratic polynomial -/

open Finset in
/-- `Σₓ χ(x² − d) = −1` for `d ≠ 0`: the solutions of `y² = x² − d` correspond to the nonzero
`u = x − y`, since `(x − y)(x + y) = d`. -/
lemma sum_sq_sub (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 2 - d) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hcard : #{(x, y) : F × F | y ^ 2 = x ^ 2 - d} = #{u : F | u ≠ 0} := by
    refine card_nbij' (fun p ↦ p.1 - p.2) (fun u ↦ ((u + d / u) / 2, (d / u - u) / 2))
      (fun p hp ↦ ?_) (fun u hu ↦ ?_) (fun p hp ↦ ?_) (fun u hu ↦ ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      intro h
      exact hd (by linear_combination (p.1 + p.2) * h + hp)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      field_simp
      ring
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      have hu : p.1 - p.2 ≠ 0 := fun h ↦ hd (by linear_combination (p.1 + p.2) * h + hp)
      have hdiv : d / (p.1 - p.2) = p.1 + p.2 := by
        rw [div_eq_iff hu]
        linear_combination hp
      ext <;> simp only [hdiv] <;> field_simp <;> ring
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
      field_simp
      ring
  have hcard' : #{u : F | u ≠ 0} + 1 = Fintype.card F := by
    rw [filter_ne' univ (0 : F), card_erase_add_one (mem_univ _), card_univ]
  have h := quadraticChar_card_sqrts_comp hF fun x : F ↦ x ^ 2 - d
  rw [hcard] at h
  have h' : (#{u : F | u ≠ 0} : ℤ) + 1 = Fintype.card F := mod_cast hcard'
  linarith

/-- `Σₓ χ(x² + b·x + c) = −1` when the discriminant `b² − 4c` is nonzero. -/
lemma sum_quadratic (hF : ringChar F ≠ 2) (b c : F) (hD : b ^ 2 - 4 * c ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 2 + b * x + c) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  rw [← sum_sq_sub hF (div_ne_zero hD h4)]
  refine Fintype.sum_equiv (Equiv.addRight (b / 2)) _ _ fun x ↦ ?_
  congr 1
  simp only [Equiv.coe_addRight]
  field_simp
  ring

/-! ## The 2-descent character `δ_e` -/

section Delta

variable {W : WeierstrassCurve.Affine F}

variable (W) in
/-- The derivative `f′(x) = 3x² + 2a₂x + a₄`. -/
def fder (x : F) : F := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄

variable (W) in
/-- The 2-descent character: `δ_e(O) = 1`, `δ_e(x, y) = χ(x − e)` for `x ≠ e`, and
`δ_e(e, 0) = χ(f′(e))`. -/
def delta (e : F) : W.Point → ℤ
  | .zero => 1
  | .some x _ _ => if x = e then quadraticChar F (fder W e) else quadraticChar F (x - e)

@[simp] lemma delta_zero (e : F) : delta W e 0 = 1 := rfl

lemma delta_some (e : F) {x y : F} (h : W.Nonsingular x y) :
    delta W e (.some x y h) =
      if x = e then quadraticChar F (fder W e) else quadraticChar F (x - e) := rfl

lemma delta_neg (e : F) (P : W.Point) : delta W e (-P) = delta W e P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [Point.neg_some]; rfl

omit [Fintype F] [DecidableEq F] in
lemma y_eq_zero_of_root (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) {e y : F} (he : fcub W e = 0)
    (h : W.Equation e y) : y = 0 := by
  have h' := (equation_iff_sq ha1 ha3 e y).mp h
  rw [he] at h'
  exact (pow_eq_zero_iff two_ne_zero).mp h'

omit [Fintype F] in
/-- Line identity: if `P`, `Q`, `−(P + Q)` lie on the line `y = ℓ(x − x₁) + y₁`, then
`(x₁ − e)(x₂ − e)(x₃ − e) = (ℓ(e − x₁) + y₁)²` for a root `e`. -/
lemma line_identity (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) {x1 x2 y1 y2 e : F}
    (h1 : W.Equation x1 y1) (h2 : W.Equation x2 y2) (hxy : ¬(x1 = x2 ∧ y1 = W.negY x2 y2))
    (he : fcub W e = 0) :
    (x1 - e) * (x2 - e) * (W.addX x1 x2 (W.slope x1 x2 y1 y2) - e)
      = (W.slope x1 x2 y1 y2 * (e - x1) + y1) ^ 2 := by
  have key := congrArg (Polynomial.eval e) (W.addPolynomial_slope h1 h2 hxy)
  simp only [addPolynomial, linePolynomial, WeierstrassCurve.Affine.polynomial, ha1, ha3,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, map_zero, zero_mul, add_zero] at key
  unfold fcub at he
  linear_combination -key - he

variable [W.IsElliptic]

omit [Fintype F] [DecidableEq F] in
lemma nonsingular_root (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) {e : F} (he : fcub W e = 0) :
    W.Nonsingular e 0 :=
  equation_iff_nonsingular.mp ((equation_iff_sq ha1 ha3 e 0).mpr (by rw [he]; ring))

omit [Fintype F] [DecidableEq F] in
lemma fder_ne_zero (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) {e : F} (he : fcub W e = 0) :
    fder W e ≠ 0 := by
  have h := nonsingular_root ha1 ha3 he
  rw [nonsingular_iff] at h
  rcases h.2 with h' | h'
  · intro hc
    apply h'
    unfold fder at hc
    rw [ha1]
    linear_combination -hc
  · exfalso
    apply h'
    rw [ha1, ha3]
    ring

lemma delta_sq (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) {e : F} (he : fcub W e = 0) (P : W.Point) :
    delta W e P * delta W e P = 1 := by
  rcases P with _ | ⟨x, y, h⟩
  · change (1 : ℤ) * 1 = 1
    norm_num
  · rw [delta_some]
    split_ifs with hx
    · rw [← pow_two]; exact quadraticChar_sq_one (fder_ne_zero ha1 ha3 he)
    · rw [← pow_two]; exact quadraticChar_sq_one (sub_ne_zero.mpr hx)

/-- Translation by the 2-torsion point `(e, 0)` multiplies `δ_e` by `χ(f′(e))`. -/
lemma delta_root_add (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) {e : F} (he : fcub W e = 0)
    (P : W.Point) :
    delta W e (.some e 0 (nonsingular_root ha1 ha3 he) + P) =
      quadraticChar F (fder W e) * delta W e P := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, add_zero, delta_some, ite_eq_left rfl, delta_zero, mul_one]
  · by_cases hx : x = e
    · have hy : y = 0 := y_eq_zero_of_root ha1 ha3 he (hx ▸ h.1)
      rw [Point.add_of_Y_eq hx.symm (by rw [hy]; simp [negY, ha1, ha3]), delta_zero, delta_some,
        ite_eq_left hx, ← pow_two]
      exact (quadraticChar_sq_one (fder_ne_zero ha1 ha3 he)).symm
    · rw [Point.add_of_X_ne (Ne.symm hx)]
      have hy := (equation_iff_sq ha1 ha3 x y).mp h.1
      have hl : W.slope e x 0 y * (x - e) = y := by
        rw [slope_of_X_ne (Ne.symm hx)]
        have : e - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        field_simp
        ring
      have h3 : (W.addX e x (W.slope e x 0 y) - e) * (x - e) * (x - e) = fder W e * (x - e) := by
        simp only [addX, ha1, zero_mul, add_zero]
        unfold fcub at hy he
        unfold fder
        linear_combination (W.slope e x 0 y * (x - e) + y) * hl + hy + he
      have hprod : (W.addX e x (W.slope e x 0 y) - e) * (x - e) = fder W e :=
        mul_right_cancel₀ (sub_ne_zero.mpr hx) h3
      have hx3 : W.addX e x (W.slope e x 0 y) ≠ e := by
        intro hc
        apply fder_ne_zero ha1 ha3 he
        rw [← hprod, hc, sub_self, zero_mul]
      rw [delta_some, ite_eq_right hx3, delta_some, ite_eq_right hx]
      have hm : quadraticChar F (W.addX e x (W.slope e x 0 y) - e) * quadraticChar F (x - e)
          = quadraticChar F (fder W e) := by rw [← map_mul, hprod]
      have hsq : quadraticChar F (x - e) * quadraticChar F (x - e) = 1 := by
        rw [← pow_two]; exact quadraticChar_sq_one (sub_ne_zero.mpr hx)
      linear_combination (quadraticChar F (x - e)) * hm
        - quadraticChar F (W.addX e x (W.slope e x 0 y) - e) * hsq

/-- **`δ_e` is a homomorphism** from the group of points to `{±1}`. -/
lemma delta_add (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) {e : F} (he : fcub W e = 0)
    (P Q : W.Point) : delta W e (P + Q) = delta W e P * delta W e Q := by
  have hTe := nonsingular_root ha1 ha3 he
  rcases P with _ | ⟨x1, y1, h1⟩
  · rw [← Point.zero_def, zero_add, delta_zero, one_mul]
  rcases Q with _ | ⟨x2, y2, h2⟩
  · rw [← Point.zero_def, add_zero, delta_zero, mul_one]
  by_cases hx1 : x1 = e
  · have hy1 : y1 = 0 := y_eq_zero_of_root ha1 ha3 he (hx1 ▸ h1.1)
    have hP : (Point.some x1 y1 h1 : W.Point) = Point.some e 0 hTe := by
      simp only [Point.some.injEq]; exact ⟨hx1, hy1⟩
    rw [hP, delta_root_add ha1 ha3 he, delta_some e hTe, ite_eq_left rfl]
  by_cases hx2 : x2 = e
  · have hy2 : y2 = 0 := y_eq_zero_of_root ha1 ha3 he (hx2 ▸ h2.1)
    have hQ : (Point.some x2 y2 h2 : W.Point) = Point.some e 0 hTe := by
      simp only [Point.some.injEq]; exact ⟨hx2, hy2⟩
    rw [hQ, add_comm, delta_root_add ha1 ha3 he, delta_some e hTe, ite_eq_left rfl, mul_comm]
  by_cases hxy : x1 = x2 ∧ y1 = W.negY x2 y2
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, delta_zero, delta_some, delta_some, ite_eq_right hx1,
      ite_eq_right hx2, ← hxy.1, ← pow_two]
    exact (quadraticChar_sq_one (sub_ne_zero.mpr hx1)).symm
  have hsum := Point.add_some (h₁ := h1) (h₂ := h2) hxy
  by_cases hx3 : W.addX x1 x2 (W.slope x1 x2 y1 y2) = e
  · have hy3 : W.addY x1 x2 y1 (W.slope x1 x2 y1 y2) = 0 :=
      y_eq_zero_of_root ha1 ha3 he (by rw [← hx3]; exact (nonsingular_add h1 h2 hxy).1)
    have hS : (Point.some x1 y1 h1 + Point.some x2 y2 h2 : W.Point) = Point.some e 0 hTe := by
      rw [hsum]; simp only [Point.some.injEq]; exact ⟨hx3, hy3⟩
    have hQ : (Point.some x2 y2 h2 : W.Point) = Point.some e 0 hTe + -Point.some x1 y1 h1 := by
      rw [← hS]; abel
    rw [hS, delta_some e hTe, ite_eq_left rfl, hQ, delta_root_add ha1 ha3 he, delta_neg]
    have := delta_sq ha1 ha3 he (Point.some x1 y1 h1)
    linear_combination -(quadraticChar F (fder W e)) * this
  · rw [hsum]
    simp only [delta_some, ite_eq_right hx3, ite_eq_right hx1, ite_eq_right hx2]
    have hline := line_identity ha1 ha3 h1.1 h2.1 hxy he
    set x3 := W.addX x1 x2 (W.slope x1 x2 y1 y2)
    set L := W.slope x1 x2 y1 y2 * (e - x1) + y1
    have hL : L ≠ 0 := by
      intro hc
      rw [hc] at hline
      have : (x1 - e) * (x2 - e) * (x3 - e) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hx2)) (sub_ne_zero.mpr hx3)
      exact this (by rw [hline]; ring)
    have hprod : quadraticChar F (x1 - e) * quadraticChar F (x2 - e) * quadraticChar F (x3 - e)
        = 1 := by
      rw [← map_mul, ← map_mul, hline]; exact quadraticChar_sq_one' hL
    have s1 : quadraticChar F (x1 - e) ^ 2 = 1 := quadraticChar_sq_one (sub_ne_zero.mpr hx1)
    have s2 : quadraticChar F (x2 - e) ^ 2 = 1 := quadraticChar_sq_one (sub_ne_zero.mpr hx2)
    linear_combination (quadraticChar F (x1 - e) * quadraticChar F (x2 - e)) * hprod
      - (quadraticChar F (x3 - e) * quadraticChar F (x2 - e) ^ 2) * s1
      - quadraticChar F (x3 - e) * s2

end Delta

/-! ## Sums over points -/

section Sums

variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]

/-- The sum over points of a function of `x` alone: over `x` lie `1 + χ(f(x))` points. -/
lemma sum_points_x (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    (φ : W.Point → ℤ) (g : F → ℤ) (hφ : ∀ x y (h : W.Nonsingular x y), φ (.some x y h) = g x) :
    ∑ P : W.Point, φ P = φ 0 + ∑ x : F, g x * (quadraticChar F (fcub W x) + 1) := by
  classical
  rw [Fintype.sum_equiv (pointEquivOpt (W := W)) φ
      (fun o ↦ match o with | none => φ 0 | some s => g s.val.1)
      (by rintro (_ | ⟨x, y, h⟩) <;> first | rfl | exact hφ x y h)]
  rw [Fintype.sum_option]
  congr 1
  change ∑ s : {xy : F × F // W.Equation xy.1 xy.2}, g s.val.1 = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun xy : F × F ↦ W.Equation xy.1 xy.2))
      (by simp) (fun xy ↦ g xy.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [equation_iff_sq ha1 ha3]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hc := quadraticChar_card_sqrts hF (fcub W x)
  rw [← hc]
  congr 2
  ext y
  simp

/-- The sum over points of a function of `(x, y)`. -/
lemma sum_points_xy (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    (φ : W.Point → ℤ) (g : F → F → ℤ)
    (hφ : ∀ x y (h : W.Nonsingular x y), φ (.some x y h) = g x y) :
    ∑ P : W.Point, φ P = φ 0 + ∑ x : F, ∑ y : F, if y ^ 2 = fcub W x then g x y else 0 := by
  classical
  rw [Fintype.sum_equiv (pointEquivOpt (W := W)) φ
      (fun o ↦ match o with | none => φ 0 | some s => g s.val.1 s.val.2)
      (by rintro (_ | ⟨x, y, h⟩) <;> first | rfl | exact hφ x y h)]
  rw [Fintype.sum_option]
  congr 1
  change ∑ s : {xy : F × F // W.Equation xy.1 xy.2}, g s.val.1 s.val.2 = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun xy : F × F ↦ W.Equation xy.1 xy.2))
      (by simp) (fun xy ↦ g xy.1 xy.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : y ^ 2 = fcub W x
  · rw [ite_eq_left ((equation_iff_sq ha1 ha3 x y).mpr hxy), ite_eq_left hxy]
  · rw [ite_eq_right (fun h ↦ hxy ((equation_iff_sq ha1 ha3 x y).mp h)), ite_eq_right hxy]

omit [Fintype F] [DecidableEq F] [W.IsElliptic] in
lemma fcub_eq_mul (e x : F) (he : fcub W e = 0) : fcub W x = (x - e) * gRoot W e x := by
  unfold fcub gRoot at *
  linear_combination he

omit [Fintype F] [DecidableEq F] [W.IsElliptic] in
lemma gRoot_self (e : F) : gRoot W e e = fder W e := by
  unfold gRoot fder; ring

lemma sum_shift_zero (hF : ringChar F ≠ 2) (t : F) : ∑ x : F, quadraticChar F (x - t) = 0 := by
  rw [show (∑ x : F, quadraticChar F (x - t)) = ∑ x : F, quadraticChar F x from
    (Equiv.subRight t).sum_comp (fun x ↦ quadraticChar F x)]
  exact quadraticChar_sum_zero hF

lemma sum_linear_pair (hF : ringChar F ≠ 2) {e t : F} (het : e ≠ t) :
    ∑ x : F, quadraticChar F ((x - e) * (x - t)) = -1 := by
  have h := sum_quadratic hF (-(e + t)) (e * t) (by
    have : (-(e + t)) ^ 2 - 4 * (e * t) = (e - t) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 (sub_ne_zero.mpr het))
  rw [← h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1; ring

omit [Fintype F] [DecidableEq F] in
/-- The discriminant of `g_e` is nonzero: otherwise `f` would have a multiple root. -/
lemma disc_gRoot_ne (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) {e : F}
    (he : fcub W e = 0) :
    (W.a₂ + e) ^ 2 - 4 * (W.a₄ + e * (W.a₂ + e)) ≠ 0 := by
  intro hD
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  set x0 : F := -(W.a₂ + e) / 2 with hx0def
  have hx0 : 2 * x0 = -(W.a₂ + e) := by rw [hx0def]; field_simp
  have hc : x0 ^ 2 = W.a₄ + e * (W.a₂ + e) := by
    apply mul_left_cancel₀ h4
    linear_combination (-(W.a₂ + e) + 2 * x0) * hx0 + hD
  have hroot : fcub W x0 = 0 := by
    unfold fcub at he ⊢
    linear_combination -(x0 - e) * hc + (x0 - e) * x0 * hx0 + he
  apply fder_ne_zero ha1 ha3 hroot
  unfold fder
  linear_combination -hc + x0 * hx0 + (x0 - e) * hx0

/-- Σ_P δ_e(P) = 0. -/
lemma sum_delta (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) {e : F}
    (he : fcub W e = 0) : ∑ P : W.Point, delta W e P = 0 := by
  rw [sum_points_x ha1 ha3 hF (delta W e)
      (fun x ↦ if x = e then quadraticChar F (fder W e) else quadraticChar F (x - e))
      (fun x y h ↦ delta_some e h)]
  have hpt : ∀ x : F, (if x = e then quadraticChar F (fder W e) else quadraticChar F (x - e))
      * (quadraticChar F (fcub W x) + 1)
      = quadraticChar F (x - e) + quadraticChar F (gRoot W e x) := by
    intro x
    by_cases hx : x = e
    · rw [ite_eq_left hx, hx, he, sub_self, gRoot_self]; simp
    · rw [ite_eq_right hx, fcub_eq_mul e x he, mul_add, mul_one, ← map_mul,
        show (x - e) * ((x - e) * gRoot W e x) = (x - e) ^ 2 * gRoot W e x by ring, map_mul,
        quadraticChar_sq_one' (sub_ne_zero.mpr hx), one_mul]
      ring
  rw [Finset.sum_congr rfl (fun x _ ↦ hpt x), Finset.sum_add_distrib, sum_shift_zero hF]
  have hq := sum_quadratic hF (W.a₂ + e) (W.a₄ + e * (W.a₂ + e)) (disc_gRoot_ne ha1 ha3 hF he)
  have : ∑ x : F, quadraticChar F (gRoot W e x) = -1 := by
    rw [← hq]; rfl
  rw [this, delta_zero]
  ring

/-- `Σ_P δ_e(P)·δ_e′(P) = 0` for distinct roots `e ≠ e′`. -/
lemma sum_delta_delta (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) {e e' : F}
    (he : fcub W e = 0) (he' : fcub W e' = 0) (hne : e ≠ e') :
    ∑ P : W.Point, delta W e P * delta W e' P = 0 := by
  set e'' := -W.a₂ - e - e' with he''
  have ha4 : (e - e') * W.a₄ = (e - e') * (-(e ^ 2 + e * e' + e' ^ 2) - W.a₂ * (e + e')) := by
    unfold fcub at he he'; linear_combination he - he'
  have ha4' : W.a₄ = -(e ^ 2 + e * e' + e' ^ 2) - W.a₂ * (e + e') :=
    mul_left_cancel₀ (sub_ne_zero.mpr hne) ha4
  have ha6 : W.a₆ = -e ^ 3 - W.a₂ * e ^ 2 - W.a₄ * e := by
    unfold fcub at he; linear_combination he
  have hfac : ∀ x, fcub W x = (x - e) * (x - e') * (x - e'') := by
    intro x; unfold fcub; rw [he'']; linear_combination (x - e) * ha4' + ha6
  have hd1 : fder W e = (e - e') * (e - e'') := by
    unfold fder; rw [he'']; linear_combination ha4'
  have hd2 : fder W e' = (e' - e) * (e' - e'') := by
    unfold fder; rw [he'']; linear_combination ha4'
  rw [sum_points_x ha1 ha3 hF (fun P ↦ delta W e P * delta W e' P)
      (fun x ↦ (if x = e then quadraticChar F (fder W e) else quadraticChar F (x - e)) *
        (if x = e' then quadraticChar F (fder W e') else quadraticChar F (x - e')))
      (fun x y h ↦ by simp only [delta_some])]
  have sq : ∀ a : F, a ≠ 0 → quadraticChar F a * quadraticChar F a = 1 := fun a ha ↦ by
    rw [← pow_two]; exact quadraticChar_sq_one ha
  have hpt : ∀ x : F,
      (if x = e then quadraticChar F (fder W e) else quadraticChar F (x - e)) *
        (if x = e' then quadraticChar F (fder W e') else quadraticChar F (x - e')) *
          (quadraticChar F (fcub W x) + 1)
      = quadraticChar F ((x - e) * (x - e')) + quadraticChar F (x - e'') := by
    intro x
    by_cases hx : x = e
    · have hx' : x ≠ e' := hx ▸ hne
      rw [ite_eq_left hx, ite_eq_right hx', hx, he, quadraticChar_zero, zero_add, mul_one,
        sub_self, zero_mul, quadraticChar_zero, zero_add, hd1, map_mul]
      have := sq (e - e') (sub_ne_zero.mpr hne)
      linear_combination (quadraticChar F (e - e'')) * this
    · by_cases hx' : x = e'
      · rw [ite_eq_right hx, ite_eq_left hx', hx', he', quadraticChar_zero, zero_add, mul_one,
          sub_self, mul_zero, quadraticChar_zero, zero_add, hd2, map_mul]
        have := sq (e' - e) (sub_ne_zero.mpr (Ne.symm hne))
        linear_combination (quadraticChar F (e' - e'')) * this
      · rw [ite_eq_right hx, ite_eq_right hx', hfac, mul_add, mul_one]
        have hsq : quadraticChar F ((x - e) * (x - e') * (x - e'')) * quadraticChar F (x - e)
            * quadraticChar F (x - e') = quadraticChar F (x - e'') := by
          rw [← map_mul, ← map_mul,
            show (x - e) * (x - e') * (x - e'') * (x - e) * (x - e')
              = ((x - e) * (x - e')) ^ 2 * (x - e'') by ring,
            map_mul, quadraticChar_sq_one' (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hx')),
            one_mul]
        rw [map_mul (quadraticChar F) (x - e) (x - e')]
        linear_combination hsq
  rw [Finset.sum_congr rfl (fun x _ ↦ hpt x), Finset.sum_add_distrib, sum_shift_zero hF,
    sum_linear_pair hF hne, delta_zero, delta_zero]
  ring

/-- `S_e = Σ_P δ_e(P)·ξ_t(P) = −a(E_{e,t})` for `t ≠ e`. -/
lemma sum_delta_xi (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) {e t : F}
    (he : fcub W e = 0) (het : e ≠ t) :
    ∑ P : W.Point, delta W e P * xi W t P = -apRoot W t e := by
  rw [sum_points_x ha1 ha3 hF (fun P ↦ delta W e P * xi W t P)
      (fun x ↦ (if x = e then quadraticChar F (fder W e) else quadraticChar F (x - e)) *
        quadraticChar F (x - t))
      (fun x y h ↦ by simp only [delta_some, xi_some])]
  have hpt : ∀ x : F,
      (if x = e then quadraticChar F (fder W e) else quadraticChar F (x - e)) *
        quadraticChar F (x - t) * (quadraticChar F (fcub W x) + 1)
      = quadraticChar F ((x - e) * (x - t)) + quadraticChar F ((x - t) * gRoot W e x) := by
    intro x
    by_cases hx : x = e
    · rw [ite_eq_left hx, hx, he, quadraticChar_zero, zero_add, mul_one, sub_self, zero_mul,
        quadraticChar_zero, zero_add, gRoot_self, map_mul]
      ring
    · rw [ite_eq_right hx, fcub_eq_mul e x he]
      have hsq : quadraticChar F (x - e) * quadraticChar F (x - t)
          * quadraticChar F ((x - e) * gRoot W e x) = quadraticChar F ((x - t) * gRoot W e x) := by
        rw [← map_mul, ← map_mul,
          show (x - e) * (x - t) * ((x - e) * gRoot W e x) = (x - e) ^ 2 * ((x - t) * gRoot W e x)
            by ring,
          map_mul, quadraticChar_sq_one' (sub_ne_zero.mpr hx), one_mul]
      rw [map_mul (quadraticChar F) (x - e) (x - t)]
      linear_combination hsq
  rw [Finset.sum_congr rfl (fun x _ ↦ hpt x), Finset.sum_add_distrib, sum_linear_pair hF het]
  simp only [apRoot, delta_zero, xi_zero]
  ring

end Sums

/-! ## Counting halves: `#{U : 2U = Q} = 1 + Σ_e δ_e(Q)` -/

section Halves

variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]

variable (W) in
/-- The roots of `f` in `F`. -/
def roots : Finset F := Finset.univ.filter (fun e ↦ fcub W e = 0)

variable (W) in
/-- The number of halves of a point `Q`: `#{U : U + U = Q}`. -/
noncomputable def halfCount (Q : W.Point) : ℤ :=
  ((Finset.univ.filter fun U : W.Point ↦ U + U = Q).card : ℤ)

variable (W) in
/-- The right-hand side: `1 + Σ_{e ∈ R} δ_e(Q)`. -/
def bfun (Q : W.Point) : ℤ := 1 + ∑ e ∈ roots W, delta W e Q

omit [W.IsElliptic] in
lemma mem_roots {e : F} : e ∈ roots W ↔ fcub W e = 0 := by
  simp [roots]

omit [W.IsElliptic] in
lemma sum_mul_halfCount (c : W.Point → ℤ) :
    ∑ Q : W.Point, halfCount W Q * c Q = ∑ U : W.Point, c (U + U) := by
  unfold halfCount
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

omit [Fintype F] [W.IsElliptic] in
lemma add_self_eq_zero_iff (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) {x y : F}
    (h : W.Nonsingular x y) : (Point.some x y h + Point.some x y h : W.Point) = 0 ↔ y = 0 := by
  have hneg : W.negY x y = -y := by simp [negY, ha1, ha3]
  constructor
  · intro hz
    by_contra hy
    have hne : y ≠ W.negY x y := by
      rw [hneg]; intro hc
      apply hy
      have h2y : (2 : F) * y = 0 := by linear_combination hc
      rcases mul_eq_zero.mp h2y with h' | h'
      · exact absurd h' (Ring.two_ne_zero hF)
      · exact h'
    rw [Point.add_self_of_Y_ne hne] at hz
    exact Point.some_ne_zero _ hz
  · intro hy
    exact Point.add_self_of_Y_eq (by rw [hneg, hy, neg_zero])

/-- #E[2] = 1 + #R. -/
lemma halfCount_zero (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) :
    halfCount W 0 = 1 + (roots W).card := by
  classical
  unfold halfCount
  rw [Finset.card_filter, Nat.cast_sum]
  push_cast
  rw [sum_points_xy ha1 ha3 (fun P : W.Point ↦ if P + P = 0 then (1 : ℤ) else 0)
      (fun _ y ↦ if y = 0 then 1 else 0)
      (fun x y h ↦ by simp only [add_self_eq_zero_iff ha1 ha3 hF h])]
  simp only [add_zero, ite_true]
  congr 1
  have hx : ∀ x : F, (∑ y : F, if y ^ 2 = fcub W x then (if y = 0 then (1 : ℤ) else 0) else 0)
      = if fcub W x = 0 then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single (0 : F)]
    · simp [eq_comm]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun x _ ↦ hx x), roots, Finset.card_filter]
  push_cast
  rfl

/-- #{V : 2V = 2U} = #E[2]. -/
lemma halfCount_double (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) (U : W.Point) :
    halfCount W (U + U) = 1 + (roots W).card := by
  rw [← halfCount_zero ha1 ha3 hF]
  unfold halfCount
  congr 1
  apply Finset.card_nbij' (fun V ↦ V - U) (fun V ↦ V + U)
  · intro V hV
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hV ⊢
    rw [show V - U + (V - U) = (V + V) - (U + U) by abel, hV, sub_self]
  · intro V hV
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hV ⊢
    rw [show V + U + (V + U) = (V + V) + (U + U) by abel, hV, zero_add]
  · intro V _; simp
  · intro V _; simp

lemma bfun_double (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (U : W.Point) :
    bfun W (U + U) = 1 + (roots W).card := by
  unfold bfun
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he' := mem_roots.mp he
  rw [delta_add ha1 ha3 he', delta_sq ha1 ha3 he']
  simp

lemma sum_bfun_sq (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) :
    ∑ Q : W.Point, bfun W Q * bfun W Q
      = (Fintype.card W.Point : ℤ) * (1 + (roots W).card) := by
  have hexp : ∀ Q : W.Point, bfun W Q * bfun W Q
      = 1 + 2 * ∑ e ∈ roots W, delta W e Q
        + ∑ e ∈ roots W, ∑ e' ∈ roots W, delta W e Q * delta W e' Q := by
    intro Q; unfold bfun; rw [← Finset.sum_mul_sum]; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_eq_zero (fun e he ↦ sum_delta ha1 ha3 hF (mem_roots.mp he)), mul_zero, add_zero]
  rw [Finset.sum_comm]
  have hinner : ∀ e ∈ roots W, ∑ Q : W.Point, ∑ e' ∈ roots W, delta W e Q * delta W e' Q
      = (Fintype.card W.Point : ℤ) := by
    intro e he
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single e]
    · simp_rw [delta_sq ha1 ha3 (mem_roots.mp he)]
      simp
    · intro e' he' hne
      exact sum_delta_delta ha1 ha3 hF (mem_roots.mp he) (mem_roots.mp he') (Ne.symm hne)
    · intro h; exact absurd he h
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- **Key lemma.** `#{U : 2U = Q} = 1 + Σ_e δ_e(Q)` for every point `Q`. -/
lemma halfCount_eq_bfun (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) (Q : W.Point) :
    halfCount W Q = bfun W Q := by
  have haa : ∑ Q : W.Point, halfCount W Q * halfCount W Q
      = (Fintype.card W.Point : ℤ) * (1 + (roots W).card) := by
    rw [sum_mul_halfCount (halfCount W)]
    simp_rw [halfCount_double ha1 ha3 hF]
    simp [Finset.sum_const, Finset.card_univ]
  have hab : ∑ Q : W.Point, halfCount W Q * bfun W Q
      = (Fintype.card W.Point : ℤ) * (1 + (roots W).card) := by
    rw [sum_mul_halfCount (bfun W)]
    simp_rw [bfun_double ha1 ha3]
    simp [Finset.sum_const, Finset.card_univ]
  have hbb := sum_bfun_sq ha1 ha3 hF
  have hsq : ∑ Q : W.Point, (halfCount W Q - bfun W Q) ^ 2 = 0 := by
    have : ∀ Q : W.Point, (halfCount W Q - bfun W Q) ^ 2
        = halfCount W Q * halfCount W Q - 2 * (halfCount W Q * bfun W Q) + bfun W Q * bfun W Q := by
      intro Q; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, haa, hab, hbb]
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun Q _ ↦ sq_nonneg (halfCount W Q - bfun W Q))).mp hsq Q (Finset.mem_univ Q)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hall)

end Halves

/-! ## The general theorem -/

section Main

variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]

lemma sum_xi_eq (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) (t : F) :
    ∑ P : W.Point, xi W t P = -apInf W t := by
  rw [sum_xi ha1 ha3 hF t]
  have hsplit : ∑ x : F, quadraticChar F (x - t) * (quadraticChar F (fcub W x) + 1)
      = ∑ x : F, quadraticChar F ((x - t) * fcub W x) + ∑ x : F, quadraticChar F (x - t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul]; ring
  rw [hsplit, sum_shift_zero hF]
  unfold apInf
  ring

/-- **General case.** For `T = (t, y_T)` with `y_T ≠ 0` (that is, `T ∉ E[2]`):

  `A(T) = −χ(−1)·( a(E_{∞,t}) + Σ_{f(e)=0} χ(t − e)·a(E_{e,t}) )`.

Here `χ(t − e) = δ_e(T)` is the 2-descent character. The injectivity of the Kummer map is
replaced by the count `halfCount_eq_bfun`: `#{U : 2U = Q} = 1 + Σ_e δ_e(Q)`. -/
theorem autocorrelation (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    {t yT : F} (hT : W.Nonsingular t yT) (hyT : yT ≠ 0) :
    autocorr W (.some t yT hT) =
      -quadraticChar F (-1) *
        (apInf W t + ∑ e ∈ Finset.univ.filter (fun e ↦ fcub W e = 0),
          quadraticChar F (t - e) * apRoot W t e) := by
  unfold autocorr
  simp_rw [pointwise ha1 ha3 hF hT]
  set T : W.Point := .some t yT hT with hTdef
  rw [← Finset.mul_sum]
  have h1 : ∑ U : W.Point, xi W t (U + T + U) = ∑ Q : W.Point, halfCount W Q * xi W t (Q + T) := by
    rw [sum_mul_halfCount (fun Q ↦ xi W t (Q + T))]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    congr 1; abel
  rw [h1]
  simp_rw [halfCount_eq_bfun ha1 ha3 hF]
  have h2 : ∑ Q : W.Point, bfun W Q * xi W t (Q + T)
      = ∑ P : W.Point, xi W t P
        + ∑ e ∈ roots W, quadraticChar F (t - e) * ∑ P : W.Point, delta W e P * xi W t P := by
    simp_rw [bfun, add_mul, one_mul, Finset.sum_mul]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · exact Equiv.sum_comp (Equiv.addRight T) (xi W t)
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' := mem_roots.mp he
      have hte : t ≠ e := fun h ↦ hyT (y_eq_zero_of_root ha1 ha3 he' (h ▸ hT.1))
      have hδT : delta W e T = quadraticChar F (t - e) := by
        rw [hTdef, delta_some, ite_eq_right hte]
      have hsq : quadraticChar F (t - e) * quadraticChar F (t - e) = 1 := by
        rw [← pow_two]; exact quadraticChar_sq_one (sub_ne_zero.mpr hte)
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight T) _ _ fun Q ↦ ?_
      simp only [Equiv.coe_addRight]
      rw [delta_add ha1 ha3 he', hδT]
      linear_combination -(delta W e Q * xi W t (Q + T)) * hsq
  rw [h2, sum_xi_eq ha1 ha3 hF t]
  have h3 : ∑ e ∈ roots W, quadraticChar F (t - e) * ∑ P : W.Point, delta W e P * xi W t P
      = ∑ e ∈ roots W, quadraticChar F (t - e) * -apRoot W t e := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' := mem_roots.mp he
    have het : e ≠ t := fun h ↦ hyT (y_eq_zero_of_root ha1 ha3 he' (h ▸ hT.1))
    rw [sum_delta_xi ha1 ha3 hF he' het]
  rw [h3]
  simp only [roots, mul_neg, Finset.sum_neg_distrib]
  ring

end Main

end LegendreAutocorrelation
