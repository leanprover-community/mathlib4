/-
Copyright (c) 2024 Junyan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junyan Xu
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.IsAdjoinRoot

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Bivariate polynomials

This file introduces the notation `R[X][Y]` for the polynomial ring `R[X][X]` in two variables,
and the notation `Y` for the second variable, in the `Polynomial.Bivariate` scope.

It also defines `Polynomial.evalEval` for the evaluation of a bivariate polynomial at a point
on the affine plane, which is a ring homomorphism (`Polynomial.evalEvalRingHom`), as well as
the abbreviation `CC` to view a constant in the base ring `R` as a bivariate polynomial.
-/

@[expose] public section

/-- The notation `Y` for `X` in the `Polynomial` scope. -/
scoped[Polynomial.Bivariate] notation3:max "Y" => Polynomial.X (R := Polynomial _)

/-- The notation `R[X][Y]` for `R[X][X]` in the `Polynomial` scope. -/
scoped[Polynomial.Bivariate] notation3:max R "[X][Y]" => Polynomial (Polynomial R)

open scoped Polynomial.Bivariate

namespace Polynomial

noncomputable section

variable {R S : Type*}

section Semiring

variable [Semiring R]

/-- `evalEval x y p` is the evaluation `p(x,y)` of a two-variable polynomial `p : R[X][Y]`. -/
abbrev evalEval (x y : R) (p : R[X][Y]) : R := eval x (eval (C y) p)

/-- A constant viewed as a polynomial in two variables. -/
abbrev CC (r : R) : R[X][Y] := C (C r)

lemma evalEval_C (x y : R) (p : R[X]) : (C p).evalEval x y = p.eval x := by
  rw [evalEval, eval_C]

lemma evalEval_map_C (x y : R) (p : R[X]) : (p.map C).evalEval x y = p.eval y := by
  rw [evalEval, eval_map_apply, eval_C]

@[simp]
lemma evalEval_CC (x y : R) (p : R) : (CC p).evalEval x y = p := by
  rw [evalEval_C, eval_C]

@[simp]
lemma evalEval_zero (x y : R) : (0 : R[X][Y]).evalEval x y = 0 := by
  simp only [evalEval, eval_zero]

@[simp]
lemma evalEval_one (x y : R) : (1 : R[X][Y]).evalEval x y = 1 := by
  simp only [evalEval, eval_one]

@[simp]
lemma evalEval_natCast (x y : R) (n : ℕ) : (n : R[X][Y]).evalEval x y = n := by
  simp only [evalEval, eval_natCast]

@[simp]
lemma evalEval_X (x y : R) : X.evalEval x y = y := by
  rw [evalEval, eval_X, eval_C]

@[simp]
lemma evalEval_add (x y : R) (p q : R[X][Y]) :
    (p + q).evalEval x y = p.evalEval x y + q.evalEval x y := by
  simp only [evalEval, eval_add]

lemma evalEval_sum (x y : R) (p : R[X]) (f : ℕ → R → R[X][Y]) :
    (p.sum f).evalEval x y = p.sum fun n a => (f n a).evalEval x y := by
  simp only [evalEval, eval, eval₂_sum]

lemma evalEval_finsetSum {ι : Type*} (s : Finset ι) (x y : R) (f : ι → R[X][Y]) :
    (∑ i ∈ s, f i).evalEval x y = ∑ i ∈ s, (f i).evalEval x y := by
  simp only [evalEval, eval_finsetSum]

@[simp]
lemma evalEval_smul [DistribSMul S R] [IsScalarTower S R R] (x y : R) (s : S)
    (p : R[X][Y]) : (s • p).evalEval x y = s • p.evalEval x y := by
  simp only [evalEval, eval_smul]

lemma evalEval_surjective (x y : R) : Function.Surjective <| evalEval x y :=
  fun y => ⟨CC y, evalEval_CC ..⟩

end Semiring

section Ring

variable [Ring R]

@[simp]
lemma evalEval_neg (x y : R) (p : R[X][Y]) : (-p).evalEval x y = -p.evalEval x y := by
  simp only [evalEval, eval_neg]

@[simp]
lemma evalEval_sub (x y : R) (p q : R[X][Y]) :
    (p - q).evalEval x y = p.evalEval x y - q.evalEval x y := by
  simp only [evalEval, eval_sub]

@[simp]
lemma evalEval_intCast (x y : R) (n : ℤ) : (n : R[X][Y]).evalEval x y = n := by
  simp only [evalEval, eval_intCast]

end Ring

section CommSemiring

variable [CommSemiring R]

@[simp]
lemma evalEval_mul (x y : R) (p q : R[X][Y]) :
    (p * q).evalEval x y = p.evalEval x y * q.evalEval x y := by
  simp only [evalEval, eval_mul]

lemma evalEval_prod {ι : Type*} (s : Finset ι) (x y : R) (p : ι → R[X][Y]) :
    (∏ j ∈ s, p j).evalEval x y = ∏ j ∈ s, (p j).evalEval x y := by
  simp only [evalEval, eval_prod]

lemma evalEval_list_prod (x y : R) (l : List R[X][Y]) :
    l.prod.evalEval x y = (l.map <| evalEval x y).prod := by
  simp [evalEval, eval_list_prod, Function.comp_def]

lemma evalEval_multiset_prod (x y : R) (l : Multiset R[X][Y]) :
    l.prod.evalEval x y = (l.map <| evalEval x y).prod := by
  simp [evalEval, eval_multiset_prod, Multiset.map_map]

@[simp]
lemma evalEval_pow (x y : R) (p : R[X][Y]) (n : ℕ) : (p ^ n).evalEval x y = p.evalEval x y ^ n := by
  simp only [evalEval, eval_pow]

lemma evalEval_dvd (x y : R) {p q : R[X][Y]} : p ∣ q → p.evalEval x y ∣ q.evalEval x y :=
  eval_dvd ∘ eval_dvd

lemma coe_algebraMap_eq_CC : algebraMap R R[X][Y] = CC (R := R) := rfl

/-- `evalEval x y` as a ring homomorphism. -/
@[simps!] abbrev evalEvalRingHom (x y : R) : R[X][Y] →+* R :=
  (evalRingHom x).comp (evalRingHom <| C y)

lemma coe_evalEvalRingHom (x y : R) : evalEvalRingHom x y = evalEval x y := rfl

lemma evalEvalRingHom_eq (x : R) : evalEvalRingHom x = eval₂RingHom (evalRingHom x) := by
  ext <;> simp

lemma eval₂_evalRingHom (x : R) : eval₂ (evalRingHom x) = evalEval x := by
  ext1; rw [← coe_evalEvalRingHom, evalEvalRingHom_eq, coe_eval₂RingHom]

lemma map_evalRingHom_eval (x y : R) (p : R[X][Y]) :
    (p.map <| evalRingHom x).eval y = p.evalEval x y := by
  rw [eval_map, eval₂_evalRingHom]

end CommSemiring

section

variable [Semiring R] [Semiring S] (f : R →+* S) (p : R[X][Y]) (q : R[X])

lemma map_mapRingHom_eval_map : (p.map <| mapRingHom f).eval (q.map f) = (p.eval q).map f := by
  rw [eval_map, ← coe_mapRingHom, eval₂_hom]

lemma map_mapRingHom_eval_map_eval (r : R) :
    ((p.map <| mapRingHom f).eval <| q.map f).eval (f r) = f ((p.eval q).eval r) := by
  rw [map_mapRingHom_eval_map, eval_map, eval₂_hom]

lemma map_mapRingHom_evalEval (x y : R) :
    (p.map <| mapRingHom f).evalEval (f x) (f y) = f (p.evalEval x y) := by
  rw [evalEval, ← map_mapRingHom_eval_map_eval, map_C]

end

variable [CommSemiring R] [CommSemiring S]

/-- Two equivalent ways to express the evaluation of a bivariate polynomial over `R`
at a point in the affine plane over an `R`-algebra `S`. -/
lemma eval₂RingHom_eval₂RingHom (f : R →+* S) (x y : S) :
    eval₂RingHom (eval₂RingHom f x) y =
      (evalEvalRingHom x y).comp (mapRingHom <| mapRingHom f) := by
  ext <;> simp

lemma eval₂_eval₂RingHom_apply (f : R →+* S) (x y : S) (p : R[X][Y]) :
    eval₂ (eval₂RingHom f x) y p = (p.map <| mapRingHom f).evalEval x y :=
  congr($(eval₂RingHom_eval₂RingHom f x y) p)

lemma eval_C_X_comp_eval₂_map_C_X :
    (evalRingHom (C X : R[X][Y])).comp (eval₂RingHom (mapRingHom <| algebraMap R R[X][Y]) (C Y)) =
      .id _ := by
  ext <;> simp

/-- Viewing `R[X,Y,X']` as an `R[X']`-algebra, a polynomial `p : R[X',Y']` can be evaluated at
`Y : R[X,Y,X']` (substitution of `Y'` by `Y`), obtaining another polynomial in `R[X,Y,X']`.
When this polynomial is then evaluated at `X' = X`, the original polynomial `p` is recovered. -/
lemma eval_C_X_eval₂_map_C_X {p : R[X][Y]} :
    eval (C X) (eval₂ (mapRingHom <| algebraMap R R[X][Y]) (C Y) p) = p :=
  congr($eval_C_X_comp_eval₂_map_C_X p)

end

section aevalAeval

noncomputable section

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

variable (R A) in
/-- Given valuations `x` and `y` of the variables in an `R`-algebra `A`, the bijection induced by
the unique `R`-algebra homomorphism from `R[X][Y]` to `A` sending `X` to `x` and `Y` to `y`. -/
@[simps! apply_apply symm_apply]
def aevalAevalEquiv : A × A ≃ (R[X][Y] →ₐ[R] A) where
  toFun xy := aeval xy.fst |>.restrictScalars R |>.comp <|
    let := Polynomial.algebra; aeval (R := R[X]) (C xy.snd) |>.restrictScalars R
  invFun f := ⟨f <| C X, f Y⟩
  left_inv f := by simp
  right_inv f := algHom_ext' (by ext; simp) (by simp)

/-- Given valuations `x` and `y` of the variables in an `R`-algebra `A`, `aevalAeval x y` is
the unique `R`-algebra homomorphism from `R[X][Y]` to `A` sending `X` to `x` and `Y` to `y`. -/
abbrev aevalAeval (x y : A) : R[X][Y] →ₐ[R] A :=
  aevalAevalEquiv R A ⟨x, y⟩

lemma aevalAevalEquiv_apply (xy : A × A) : aevalAevalEquiv R A xy = aevalAeval xy.1 xy.2 :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem coe_aevalAeval_eq_evalEval (x y : A) : ⇑(aevalAeval x y) = evalEval x y := by
  ext
  simp [aeval, aevalEquiv]

lemma aevalAeval_C (x y : A) (p : R[X]) : (C p).aevalAeval x y = aeval x p := by simp

lemma aevalAeval_X (x y : A) : (C X : R[X][Y]).aevalAeval x y = x := by rw [aevalAeval_C, aeval_X]

lemma aevalAeval_Y (x y : A) : (Y : R[X][Y]).aevalAeval x y = y := by simp

/-- The R-algebra automorphism given by `X ↦ Y` and `Y ↦ X`. -/
def Bivariate.swap : R[X][Y] ≃ₐ[R] R[X][Y] := by
  apply AlgEquiv.ofAlgHom (aevalAeval (Y : R[X][Y]) (C X)) (aevalAeval (Y : R[X][Y]) (C X))
    <;> (ext n m <;> simp)

@[simp]
theorem Bivariate.swap_symm : swap.symm = (swap (R := R)) := rfl

theorem Bivariate.swap_apply (p : R[X][Y]) : swap p = p.aevalAeval (A := R[X][Y]) Y (C X) := rfl

attribute [local simp] Bivariate.swap_apply

theorem Bivariate.swap_X : swap (R := R) (C X) = Y := by simp

theorem Bivariate.swap_Y : swap (R := R) Y = (C X) := by simp

theorem Bivariate.swap_C_C (r : R) : swap (C (C r)) = C (C r) := by simp

theorem Bivariate.swap_C (f : R[X]) : swap (C f) = f.map C := by
  simpa [← algebraMap_eq] using aeval_X_left_eq_map f

theorem Bivariate.swap_swap_apply (p : R[X][Y]) : swap (swap p) = p :=
  AlgEquiv.symm_apply_apply swap p

theorem Bivariate.swap_map_C (f : R[X]) : swap (f.map C) = C f := by
  induction f using Polynomial.induction_on' with
  | add => aesop
  | monomial n a => rw [map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
    map_mul, map_pow, swap_Y, C_mul, C_pow, Bivariate.swap_C_C]

theorem Bivariate.swap_monomial (n : ℕ) (f : R[X]) :
    swap (monomial n f) = f.map C * C (X ^ n) := by
  simp [← C_mul_X_pow_eq_monomial, aeval_X_left_eq_map]

theorem Bivariate.swap_monomial_monomial (n m : ℕ) (r : R) :
    swap (monomial n (monomial m r)) = (monomial m (monomial n r)) := by
  simp [← C_mul_X_pow_eq_monomial]; ac_rfl

/-- Evaluating `swap p` at `x`, `y` is the same as evaluating `p` at `y` `x`. -/
theorem Bivariate.aevalAeval_swap (x y : A) (p : R[X][Y]) :
    aevalAeval x y (swap p) = aevalAeval y x p := by
  induction p using Polynomial.induction_on' with
  | add => aesop
  | monomial n a =>
    simp
    induction a using Polynomial.induction_on' <;> aesop (add norm add_mul)

attribute [local instance] Polynomial.algebra in
theorem Bivariate.aeval_eq_map_swap (x : A) (p : R[X][Y]) :
    aeval (C x) p = mapAlgHom (aeval x) (swap p) := by
  induction p using Polynomial.induction_on' with
  | add => aesop
  | monomial n a =>
      simp
      induction a using Polynomial.induction_on'
        <;> aesop (add norm [add_mul, C_mul_X_pow_eq_monomial])

@[deprecated (since := "2026-09-17")]
alias Bivariate.aveal_eq_map_swap := Bivariate.aeval_eq_map_swap

end

end aevalAeval

namespace Bivariate
section MvPolynomial

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- The equiv between `R[X][Y]` and `R[X, Y]`. -/
noncomputable
def equivMvPolynomial : R[X][Y] ≃ₐ[R] MvPolynomial (Fin 2) R :=
  .ofAlgHom (aevalAeval (.X 0) (.X 1)) (MvPolynomial.aeval ![.C X, X])
    (by ext i; fin_cases i <;> simp) (by ext <;> simp)

@[simp]
lemma equivMvPolynomial_C_C {a} : equivMvPolynomial R (C (C a)) = .C a := by
  simp [equivMvPolynomial]

@[simp]
lemma equivMvPolynomial_C_X : equivMvPolynomial R (C X) = .X 0 := by
  simp [equivMvPolynomial]

@[simp]
lemma equivMvPolynomial_X : equivMvPolynomial R X = .X 1 := by
  simp [equivMvPolynomial]

@[simp]
lemma equivMvPolynomial_symm_X_0 : (equivMvPolynomial R).symm (.X 0) = C X := by
  simp [equivMvPolynomial]

@[simp]
lemma equivMvPolynomial_symm_X_1 : (equivMvPolynomial R).symm (.X 1) = X := by
  simp [equivMvPolynomial]

@[simp]
lemma equivMvPolynomial_symm_C (a : R) : (equivMvPolynomial R).symm (.C a) = C (C a) := by
  simp [equivMvPolynomial]

lemma pderiv_zero_equivMvPolynomial {R : Type*} [CommRing R] (p : R[X][Y]) :
    (equivMvPolynomial R p).pderiv 0 = equivMvPolynomial R
      (PolynomialModule.equivPolynomialSelf (derivative'.mapCoeffs p)) := by
  induction p using Polynomial.induction_on' with
  | add p q _ _ => aesop
  | monomial n p =>
  induction p using Polynomial.induction_on' with
  | add p q _ _ => aesop
  | monomial m a =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [map_nsmul]

lemma pderiv_one_equivMvPolynomial (p : R[X][Y]) :
    (equivMvPolynomial R p).pderiv 1 = equivMvPolynomial R (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q _ _ => aesop
  | monomial n p =>
  induction p using Polynomial.induction_on' with
  | add p q _ _ => aesop
  | monomial m a =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [derivative_pow]

end MvPolynomial

end Bivariate

end Polynomial

open Polynomial

variable {R A S : Type*} [CommRing R] [CommSemiring A] [Algebra R A] [Ring S] [Algebra R[X] S]
  {x y : R} {p : R[X][Y]} (h : IsAdjoinRoot S p) (hxy : p.evalEval x y = 0)

namespace IsAdjoinRoot

/-- If the evaluation (`evalEval`) of a bivariate polynomial `p : R[X][Y]` at a point (x,y)
is zero, then `Polynomial.evalEval x y` factors through `IsAdjoinRoot.evalEval`, a ring homomorphism
from `R[X, Y]/p` to `R`. -/
noncomputable def evalEval : S →+* R :=
  h.lift (evalRingHom x) y <| eval₂_evalRingHom x ▸ hxy

lemma evalEval_map (g : R[X][Y]) : h.evalEval hxy (h.map g) = g.evalEval x y := by
  rw [evalEval, lift_map, eval₂_evalRingHom]

variable [Algebra R S] [IsScalarTower R R[X] S]

/-- The bijection between elements `(x, y) : A × A` with `p(x, y) = 0` for some polynomial
`p : R[X, Y]` and algebra homomorphisms `R[X, Y]/p →ₐ[R] A`. -/
noncomputable def equivAevalAeval :
    {xy : A × A // p.aevalAeval xy.fst xy.snd = 0} ≃ (S →ₐ[R] A) :=
  Equiv.subtypeEquiv (aevalAevalEquiv R A) (fun _ ↦ Iff.rfl) |>.trans h.equivAlgHom

@[simp]
lemma equivAevalAeval_apply_map (xy : {xy : A × A // p.aevalAeval xy.fst xy.snd = 0})
    (f : R[X][Y]) : h.equivAevalAeval xy (h.map f) = f.aevalAeval xy.val.fst xy.val.snd :=
  h.equivAlgHom_apply_map ..

@[simp]
lemma equivAevalAeval_apply_algebraMap (xy : {xy : A × A // p.aevalAeval xy.fst xy.snd = 0})
    (f : R[X]) : h.equivAevalAeval xy (algebraMap R[X] S f) = f.aeval xy.val.fst := by
  simp [h.algebraMap_apply]

@[simp]
lemma equivAevalAeval_apply_root (xy : {xy : A × A // p.aevalAeval xy.fst xy.snd = 0}) :
    h.equivAevalAeval xy h.root = xy.val.snd := by
  rw [← h.map_X, equivAevalAeval_apply_map, aevalAeval_Y]

@[simp]
lemma equivAevalAeval_symm_apply (f : S →ₐ[R] A) :
    h.equivAevalAeval.symm f = (f <| algebraMap R[X] S X, f <| h.root) :=
  h.algebraMap_apply X ▸ rfl

end IsAdjoinRoot

namespace AdjoinRoot

/-- If the evaluation (`evalEval`) of a bivariate polynomial `p : R[X][Y]` at a point (x,y)
is zero, then `Polynomial.evalEval x y` factors through `AdjoinRoot.evalEval`, a ring homomorphism
from `AdjoinRoot p` to `R`. -/
@[deprecated IsAdjoinRoot.evalEval +typeChanged (since := "2026-12-01"), simps!]
noncomputable def evalEval : AdjoinRoot p →+* R :=
  lift (evalRingHom x) y <| eval₂_evalRingHom x ▸ hxy

attribute [deprecated IsAdjoinRoot.evalEval_map +typeChanged (since := "2026-12-01")] evalEval_apply

@[deprecated IsAdjoinRoot.evalEval_map +typeChanged (since := "2026-12-01")]
lemma evalEval_mk (g : R[X][Y]) : evalEval hxy (mk p g) = g.evalEval x y := by
  rw [evalEval, lift_mk, eval₂_evalRingHom]

end AdjoinRoot
