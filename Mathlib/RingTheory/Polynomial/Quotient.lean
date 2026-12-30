/-
Copyright (c) 2019 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, David Kurniadi Angdinata, Devon Tuma, Riccardo Brasca
-/
module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Ideal

import Mathlib.Algebra.Field.Equiv
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Quotients of polynomial rings
-/

@[expose] public section

noncomputable section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- For a commutative ring `R`, evaluating a polynomial at an element $`x \in R` induces an
isomorphism of `R`-algebras $`R[X] / \langle X - x \rangle \cong R`. -/
def quotientSpanXSubCAlgEquiv (x : R) :
    (R[X] ⧸ Ideal.span ({X - C x} : Set R[X])) ≃ₐ[R] R :=
  let e := RingHom.quotientKerEquivOfRightInverse (fun x => by
    exact eval_C : Function.RightInverse (fun a : R => (C a : R[X])) (@aeval R R _ _ _ x))
  (Ideal.quotientEquivAlgOfEq R (ker_evalRingHom x).symm).trans
    (.ofCommutes e fun r ↦ e.apply_symm_apply r)

@[simp]
theorem quotientSpanXSubCAlgEquiv_mk (x : R) (p : R[X]) :
    quotientSpanXSubCAlgEquiv x p = p.eval x :=
  rfl

@[simp]
theorem quotientSpanXSubCAlgEquiv_symm_apply (x : R) (y : R) :
    (quotientSpanXSubCAlgEquiv x).symm y = algebraMap R _ y :=
  rfl

/-- For a commutative ring `R`, evaluating a polynomial at an element $`y \in R` induces an
isomorphism of `R`-algebras $`R[X] / \langle x, X - y \rangle \cong R / \langle x \rangle`. -/
def quotientSpanCXSubCAlgEquiv (x y : R) :
    (R[X] ⧸ (Ideal.span {C x, X - C y} : Ideal R[X])) ≃ₐ[R] R ⧸ (Ideal.span {x} : Ideal R) :=
  (Ideal.quotientEquivAlgOfEq R (J := _ ⊔ Ideal.span {C x}) <| by
      rw [Ideal.span_insert, sup_comm]).trans <|
    (DoubleQuot.quotQuotEquivQuotSupₐ R _ _).symm.trans <|
      (Ideal.quotientEquivAlg _ _ (quotientSpanXSubCAlgEquiv y) rfl).trans <|
        Ideal.quotientEquivAlgOfEq R <| by
          calc
            _ = Ideal.map (quotientSpanXSubCAlgEquiv y).toRingHom
                (Ideal.map (Ideal.Quotient.mk _) (Ideal.span {C x})) := by
              -- `simp` fails to close the goal
              rfl
            _ = _ := by
              simp only [Ideal.map_span, Set.image_singleton]
              congr 2; exact eval_C

/-- For a commutative ring `R`, evaluating a polynomial at elements $`y(X) \in R[X]` and $`x \in R`
induces an isomorphism of `R`-algebras $`R[X, Y] / \langle X - x, Y - y(X) \rangle \cong R`. -/
def quotientSpanCXSubCXSubCAlgEquiv {x : R} {y : R[X]} :
    @AlgEquiv R (R[X][X] ⧸ (Ideal.span {C (X - C x), X - C y} : Ideal <| R[X][X])) R _ _
      _ _ (Ideal.Quotient.algebra R).toSMul _ :=
  ((quotientSpanCXSubCAlgEquiv (X - C x) y).restrictScalars R).trans <| quotientSpanXSubCAlgEquiv x

lemma modByMonic_eq_zero_iff_quotient_eq_zero (p q : R[X]) (hq : q.Monic) :
    p %ₘ q = 0 ↔ (p : R[X] ⧸ Ideal.span {q}) = 0 := by
  rw [modByMonic_eq_zero_iff_dvd hq, Ideal.Quotient.eq_zero_iff_dvd]

theorem quotient_map_C_eq_zero {I : Ideal R} :
    ∀ a ∈ I, ((Ideal.Quotient.mk (I.map (C : R →+* R[X]) : Ideal R[X])).comp C) a = 0 := by
  intro a ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ ha

theorem eval₂_C_mk_eq_zero {I : Ideal R} :
    ∀ f ∈ I.map (C : R →+* R[X]), eval₂RingHom (C.comp (Ideal.Quotient.mk I)) X f = 0 := by
  intro a ha
  rw [← sum_monomial_eq a]
  dsimp
  rw [eval₂_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  dsimp
  rw [eval₂_monomial (C.comp (Ideal.Quotient.mk I)) X]
  refine mul_eq_zero_of_left ?_ (X ^ n)
  ext m
  rw [RingHom.comp_apply, coeff_C]
  by_cases h : m = 0
  · simpa [h] using Ideal.Quotient.eq_zero_iff_mem.2 ((mem_map_C_iff.1 ha) n)
  · simp [h]

/-- If `I` is an ideal of `R`, then the ring polynomials over the quotient ring `I.quotient` is
isomorphic to the quotient of `R[X]` by the ideal `map C I`,
where `map C I` contains exactly the polynomials whose coefficients all lie in `I`. -/
def quotientEquivQuotientPolynomial (I : Ideal R) :
    (R ⧸ I)[X] ≃+* R[X] ⧸ (Ideal.map C I : Ideal R[X]) where
  toFun :=
    eval₂RingHom
      (Ideal.Quotient.lift I ((Ideal.Quotient.mk (Ideal.map C I : Ideal R[X])).comp C)
        quotient_map_C_eq_zero)
      (Ideal.Quotient.mk (Ideal.map C I : Ideal R[X]) X)
  invFun :=
    Ideal.Quotient.lift (Ideal.map C I : Ideal R[X]) (eval₂RingHom (C.comp (Ideal.Quotient.mk I)) X)
      eval₂_C_mk_eq_zero
  map_mul' f g := by simp only [coe_eval₂RingHom, eval₂_mul]
  map_add' f g := by simp only [eval₂_add, coe_eval₂RingHom]
  left_inv := by
    intro f
    refine Polynomial.induction_on' f ?_ ?_
    · intro p q hp hq
      simp only [coe_eval₂RingHom] at hp hq
      simp only [coe_eval₂RingHom, hp, hq, map_add]
    · rintro n ⟨x⟩
      simp only [← smul_X_eq_monomial, C_mul', Ideal.Quotient.lift_mk,
        Submodule.Quotient.quot_mk_eq_mk, Ideal.Quotient.mk_eq_mk, eval₂_X_pow, eval₂_smul,
        coe_eval₂RingHom, map_pow, eval₂_C, RingHom.coe_comp, map_mul, eval₂_X,
        Function.comp_apply]
  right_inv := by
    rintro ⟨f⟩
    refine Polynomial.induction_on' f ?_ ?_
    · intro p q hp hq
      simp only [Submodule.Quotient.quot_mk_eq_mk, Ideal.Quotient.mk_eq_mk, map_add,
        Ideal.Quotient.lift_mk, coe_eval₂RingHom] at hp hq ⊢
      rw [hp, hq]
    · intro n a
      simp only [← smul_X_eq_monomial, ← C_mul' a (X ^ n), Ideal.Quotient.lift_mk,
        Submodule.Quotient.quot_mk_eq_mk, Ideal.Quotient.mk_eq_mk,
        coe_eval₂RingHom, map_pow, eval₂_C, RingHom.coe_comp, map_mul, eval₂_X,
        Function.comp_apply]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem quotientEquivQuotientPolynomial_symm_mk (I : Ideal R) (f : R[X]) :
    (quotientEquivQuotientPolynomial I).symm (Ideal.Quotient.mk _ f) =
      f.map (Ideal.Quotient.mk I) := by
  simp only [quotientEquivQuotientPolynomial, coe_eval₂RingHom, RingEquiv.symm_mk,
    RingEquiv.coe_mk, Equiv.coe_fn_symm_mk, Ideal.Quotient.lift_mk]
  rw [eval₂_eq_eval_map, ← Polynomial.map_map, ← eval₂_eq_eval_map, Polynomial.eval₂_C_X]

@[simp]
theorem quotientEquivQuotientPolynomial_map_mk (I : Ideal R) (f : R[X]) :
    quotientEquivQuotientPolynomial I (f.map <| Ideal.Quotient.mk I) =
    Ideal.Quotient.mk (Ideal.map C I : Ideal R[X]) f := by
  apply (quotientEquivQuotientPolynomial I).symm.injective
  rw [RingEquiv.symm_apply_apply, quotientEquivQuotientPolynomial_symm_mk]

/-- Given any ring `R` and an ideal `I` of `R[X]`, we get a map `R → R[x] → R[x]/I`.
  If we let `R` be the image of `R` in `R[x]/I` then we also have a map `R[x] → R'[x]`.
  In particular we can map `I` across this map, to get `I'` and a new map `R' → R'[x] → R'[x]/I`.
  This theorem shows `I'` will not contain any non-zero constant polynomials. -/
theorem eq_zero_of_C_mem_map_mapRingHom_rangeRestrict_mk_comp_C
    (I : Ideal R[X]) (x : ((Ideal.Quotient.mk I).comp C).range)
    (hx : C x ∈ I.map (mapRingHom ((Ideal.Quotient.mk I).comp C).rangeRestrict)) : x = 0 := by
  let i := ((Ideal.Quotient.mk I).comp C).rangeRestrict
  have hi' : RingHom.ker (Polynomial.mapRingHom i) ≤ I := by
    refine fun f hf => mem_ideal_of_coeff_mem_ideal I f fun n => ?_
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply]
    rw [RingHom.mem_ker, coe_mapRingHom] at hf
    replace hf := congr($(hf).coeff n)
    simp only [coeff_map, coeff_zero] at hf
    rwa [Subtype.ext_iff, RingHom.coe_rangeRestrict] at hf
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, rfl⟩ := RingHom.mem_range.1 hx'
  refine Subtype.ext ?_
  simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ZeroMemClass.coe_zero]
  suffices C (i y) ∈ I.map (mapRingHom i) by
    obtain ⟨f, hf⟩ := Ideal.mem_image_of_mem_map_of_surjective (Polynomial.mapRingHom i)
      (Polynomial.map_surjective _
        (RingHom.rangeRestrict_surjective ((Ideal.Quotient.mk I).comp C))) this
    refine sub_add_cancel (C y) f ▸ I.add_mem (hi' ?_ : C y - f ∈ I) hf.1
    rw [RingHom.mem_ker, map_sub, hf.2, sub_eq_zero, coe_mapRingHom, map_C]
  exact hx

/-- Given a domain `R`, if `R[X]` is a principal ideal ring, then `R` is a field. -/
lemma isField_of_isPrincipalIdealRing [IsDomain R] [IsPrincipalIdealRing R[X]] :
    IsField R := by
  apply (quotientSpanXSubCAlgEquiv 0).symm.toMulEquiv.isField
  rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C 0)

end Polynomial

namespace Ideal

open Polynomial

variable {R : Type*} [CommRing R]

@[deprecated (since := "2026-12-17")]
alias quotient_map_C_eq_zero := Polynomial.quotient_map_C_eq_zero

@[deprecated (since := "2026-12-17")] alias eval₂_C_mk_eq_zero := Polynomial.eval₂_C_mk_eq_zero

@[deprecated (since := "2026-12-17")]
alias polynomialQuotientEquivQuotientPolynomial := Polynomial.quotientEquivQuotientPolynomial

@[deprecated (since := "2026-12-17")]
alias polynomialQuotientEquivQuotientPolynomial_symm_mk :=
  Polynomial.quotientEquivQuotientPolynomial_symm_mk

@[deprecated (since := "2026-12-17")]
alias polynomialQuotientEquivQuotientPolynomial_map_mk :=
  Polynomial.quotientEquivQuotientPolynomial_map_mk

/-- If `P` is a prime ideal of `R`, then `R[x]/(P)` is an integral domain. -/
@[deprecated "This is now found by instance inference" (since := "2026-12-23")]
theorem isDomain_map_C_quotient {P : Ideal R} (_ : P.IsPrime) :
    IsDomain (R[X] ⧸ (P.map (C : R →+* R[X]) : Ideal R[X])) :=
  MulEquiv.isDomain (Polynomial (R ⧸ P)) (quotientEquivQuotientPolynomial P).symm

@[deprecated (since := "2026-12-23")]
alias eq_zero_of_polynomial_mem_map_range :=
  Polynomial.eq_zero_of_C_mem_map_mapRingHom_rangeRestrict_mk_comp_C

@[deprecated (since := "2026-12-23")]
alias IsField.of_isPrincipalIdealRing_polynomial := Polynomial.isField_of_isPrincipalIdealRing

end Ideal

namespace MvPolynomial

variable {R : Type*} {σ : Type*} [CommRing R] {r : R}

theorem quotient_map_C_eq_zero {I : Ideal R} {i : R} (hi : i ∈ I) :
    (Ideal.Quotient.mk (Ideal.map (C : R →+* MvPolynomial σ R) I :
      Ideal (MvPolynomial σ R))).comp C i = 0 := by
  simp only [Function.comp_apply, RingHom.coe_comp, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ hi

theorem eval₂_C_mk_eq_zero {I : Ideal R} {a : MvPolynomial σ R}
    (ha : a ∈ (Ideal.map (C : R →+* MvPolynomial σ R) I : Ideal (MvPolynomial σ R))) :
    eval₂Hom (C.comp (Ideal.Quotient.mk I)) X a = 0 := by
  rw [as_sum a]
  rw [coe_eval₂Hom, eval₂_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  simp only [eval₂_monomial, Function.comp_apply, RingHom.coe_comp]
  refine mul_eq_zero_of_left ?_ _
  suffices a.coeff n ∈ I by
    rw [← @Ideal.mk_ker R _ I, RingHom.mem_ker] at this
    simp only [this, C_0]
  exact mem_map_C_iff.1 ha n

/-- Split off from `quotientEquivQuotientMvPolynomial` for speed. -/
lemma quotientEquivQuotientMvPolynomial_rightInverse (I : Ideal R) :
    Function.RightInverse
      (eval₂ (Ideal.Quotient.lift I
        ((Ideal.Quotient.mk (Ideal.map C I : Ideal (MvPolynomial σ R))).comp C)
          fun _ hi => quotient_map_C_eq_zero hi)
          fun i => Ideal.Quotient.mk (Ideal.map C I : Ideal (MvPolynomial σ R)) (X i))
      (Ideal.Quotient.lift (Ideal.map C I : Ideal (MvPolynomial σ R))
        (eval₂Hom (C.comp (Ideal.Quotient.mk I)) X) fun _ ha => eval₂_C_mk_eq_zero ha) := by
  intro f
  apply induction_on f
  · intro r
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simp
  · intro p q hp hq
    simp only [map_add, MvPolynomial.eval₂_add]
      at hp hq ⊢
    rw [hp, hq]
  · intro p i hp
    simp only [hp, coe_eval₂Hom, Ideal.Quotient.lift_mk, eval₂_mul, map_mul, eval₂_X]

/-- Split off from `quotientEquivQuotientMvPolynomial` for speed. -/
lemma quotientEquivQuotientMvPolynomial_leftInverse (I : Ideal R) :
    Function.LeftInverse
      (eval₂ (Ideal.Quotient.lift I
        ((Ideal.Quotient.mk (Ideal.map C I : Ideal (MvPolynomial σ R))).comp C)
          fun _ hi => quotient_map_C_eq_zero hi)
          fun i => Ideal.Quotient.mk (Ideal.map C I : Ideal (MvPolynomial σ R)) (X i))
      (Ideal.Quotient.lift (Ideal.map C I : Ideal (MvPolynomial σ R))
        (eval₂Hom (C.comp (Ideal.Quotient.mk I)) X) fun _ ha => eval₂_C_mk_eq_zero ha) := by
  intro f
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  apply induction_on f
  · intro r
    rw [Ideal.Quotient.lift_mk, eval₂Hom_C, RingHom.comp_apply, eval₂_C, Ideal.Quotient.lift_mk,
      RingHom.comp_apply]
  · intro p q hp hq
    rw [Ideal.Quotient.lift_mk] at hp hq ⊢
    simp only [eval₂_add, map_add, coe_eval₂Hom] at hp hq ⊢
    rw [hp, hq]
  · intro p i hp
    simp only [coe_eval₂Hom, Ideal.Quotient.lift_mk,
      eval₂_mul, map_mul, eval₂_X] at hp ⊢
    simp only [hp]

/-- If `I` is an ideal of `R`, then the ring `MvPolynomial σ I.quotient` is isomorphic as an
`R`-algebra to the quotient of `MvPolynomial σ R` by the ideal generated by `I`. -/
def quotientEquivQuotientMvPolynomial (I : Ideal R) :
    MvPolynomial σ (R ⧸ I) ≃ₐ[R] MvPolynomial σ R ⧸ (Ideal.map C I : Ideal (MvPolynomial σ R)) :=
  let e : MvPolynomial σ (R ⧸ I) →ₐ[R]
      MvPolynomial σ R ⧸ (Ideal.map C I : Ideal (MvPolynomial σ R)) :=
    { eval₂Hom
      (Ideal.Quotient.lift I ((Ideal.Quotient.mk (Ideal.map C I : Ideal (MvPolynomial σ R))).comp C)
        fun _ hi => quotient_map_C_eq_zero hi)
      fun i => Ideal.Quotient.mk (Ideal.map C I : Ideal (MvPolynomial σ R)) (X i) with
      commutes' := fun r => eval₂Hom_C _ _ (Ideal.Quotient.mk I r) }
  { e with
    invFun := Ideal.Quotient.lift (Ideal.map C I : Ideal (MvPolynomial σ R))
      (eval₂Hom (C.comp (Ideal.Quotient.mk I)) X) fun _ ha => eval₂_C_mk_eq_zero ha
    left_inv := quotientEquivQuotientMvPolynomial_rightInverse I
    right_inv := quotientEquivQuotientMvPolynomial_leftInverse I }

@[simp]
theorem isPrime_map_C_iff_isPrime (I : Ideal R) :
    (I.map (C : R →+* MvPolynomial σ R)).IsPrime ↔ I.IsPrime := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · convert (I.map C).comap_isPrime (C : R →+* MvPolynomial σ R)
    exact Ideal.ext fun x ↦ ⟨I.mem_map_of_mem _, (by simpa using mem_map_C_iff.1 · 0)⟩
  · rw [← I.mk_ker, ← ker_map]
    exact RingHom.ker_isPrime _

instance {I : Ideal R} [I.IsPrime] : (I.map (C : R →+* MvPolynomial σ R)).IsPrime :=
  (isPrime_map_C_iff_isPrime I).mpr ‹_›

end MvPolynomial

end
