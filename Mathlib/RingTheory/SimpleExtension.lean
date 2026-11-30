/-
Copyright (c) 2026 Artie Khovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artie Khovanov
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Integral generators for an algebra

We develop in fullest generality the theory of simple integral extensions of rings.

-/

@[expose] public section

-- TODO : deduplicate relative to `Mathlib.LinearAlgebra.AnnihilatingPolynomial`

open Polynomial algebraMap

/-
## TODO : upstream
-/

-- begin #37817
namespace AlgHom

variable {R A B C : Type*} [CommRing R] [Ring A] [Ring B] [Ring C]
variable [Algebra R A] [Algebra R B] [Algebra R C]
variable (f : A →ₐ[R] B) (f_inv : B → A)

/-- Auxiliary definition used to define `liftOfRightInverse` -/
def liftOfRightInverseAux (hf : Function.RightInverse f_inv f) (g : A →ₐ[R] C)
    (hg : RingHom.ker f ≤ RingHom.ker g) :
    B →ₐ[R] C :=
  { RingHom.liftOfRightInverse f.toRingHom f_inv hf ⟨g.toRingHom, hg⟩ with
    toFun := fun b ↦ g (f_inv b)
    commutes' := by
      intro r
      rw [← map_algebraMap g, ← sub_eq_zero, ← map_sub g, ← RingHom.mem_ker]
      apply hg
      rw [RingHom.mem_ker, map_sub f, sub_eq_zero, map_algebraMap f, hf _] }

@[simp]
theorem liftOfRightInverseAux_comp_apply (hf : Function.RightInverse f_inv f) (g : A →ₐ[R] C)
    (hg : RingHom.ker f ≤ RingHom.ker g) (a : A) :
    (f.liftOfRightInverseAux f_inv hf g hg) (f a) = g a :=
  f.toAddMonoidHom.liftOfRightInverse_comp_apply f_inv hf ⟨g.toAddMonoidHom, hg⟩ a

/-- `liftOfRightInverse f hf g hg` is the unique `R`-algebra homomorphism `φ`

* such that `φ.comp f = g` (`AlgHom.liftOfRightInverse_comp`),
* where `f : A →ₐ[R] B` has a right_inverse `f_inv` (`hf`),
* and `g : B →ₐ[R] C` satisfies `hg : f.ker ≤ g.ker`.

See `AlgHom.eq_liftOfRightInverse` for the uniqueness lemma.

```
   A .
   |  \
 f |   \ g
   |    \
   v     \⌟
   B ----> C
      ∃!φ
```
-/
def liftOfRightInverse (hf : Function.RightInverse f_inv f) :
    { g : A →ₐ[R] C // RingHom.ker f ≤ RingHom.ker g } ≃ (B →ₐ[R] C) where
  toFun g := f.liftOfRightInverseAux f_inv hf g.val g.prop
  invFun φ := ⟨φ.comp f, fun x hx ↦ RingHom.mem_ker.mpr <| by simp [RingHom.mem_ker.mp hx]⟩
  left_inv g := by
    ext
    simp only [comp_apply, liftOfRightInverseAux_comp_apply]
  right_inv φ := by
    ext b
    simp [liftOfRightInverseAux, hf b]

/-- A non-computable version of `AlgHom.liftOfRightInverse` for when no computable right
inverse is available, that uses `Function.surjInv`. -/
@[simp]
-- TODO : replace `AlgHom.liftOfSurjective`
noncomputable abbrev liftOfSurjective' (hf : Function.Surjective f) :
    { g : A →ₐ[R] C // RingHom.ker f ≤ RingHom.ker g } ≃ (B →ₐ[R] C) :=
  f.liftOfRightInverse (Function.surjInv hf) (Function.rightInverse_surjInv hf)

theorem liftOfRightInverse_comp_apply (hf : Function.RightInverse f_inv f)
    (g : { g : A →ₐ[R] C // RingHom.ker f ≤ RingHom.ker g }) (x : A) :
    (f.liftOfRightInverse f_inv hf g) (f x) = g.val x :=
  f.liftOfRightInverseAux_comp_apply f_inv hf g.val g.prop x

theorem liftOfRightInverse_comp (hf : Function.RightInverse f_inv f)
    (g : { g : A →ₐ[R] C // RingHom.ker f ≤ RingHom.ker g }) :
    (f.liftOfRightInverse f_inv hf g).comp f = g :=
  AlgHom.ext <| f.liftOfRightInverse_comp_apply f_inv hf g

theorem liftOfRightInverse_symm (hf : Function.RightInverse f_inv f) (φ : B →ₐ[R] C) :
  (f.liftOfRightInverse f_inv hf).symm φ = φ.comp f := rfl

theorem eq_liftOfRightInverse (hf : Function.RightInverse f_inv f) (g : A →ₐ[R] C)
    (hg : RingHom.ker f ≤ RingHom.ker g) (h : B →ₐ[R] C) (hh : h.comp f = g) :
    h = f.liftOfRightInverse f_inv hf ⟨g, hg⟩ := by
  simp_rw [← hh]
  exact ((f.liftOfRightInverse f_inv hf).apply_symm_apply _).symm

end AlgHom
-- end #37817

namespace Polynomial

-- Mathlib.Algebra.Polynomial.AlgebraMap
@[simp]
theorem aeval_apply_X {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B]
    (φ : A[X] →ₐ[A] B) : aeval (φ X) = φ := by ext; simp

theorem eq_of_ideal_span_eq_of_monic {R : Type*} [CommSemiring R] {p q : R[X]}
    (hp : p.Monic) (hq : q.Monic) (h : Ideal.span {p} = Ideal.span {q}) : p = q := by
  nontriviality R
  exact eq_of_monic_of_dvd_of_natDegree_le hq hp (Ideal.span_singleton_le_span_singleton.mp h.le) <|
    hp.natDegree_le_of_dvd hq.ne_zero <| Ideal.span_singleton_le_span_singleton.mp h.symm.le

end Polynomial

theorem RingHom.subsingleton {R S : Type*} [Semiring R] [Semiring S]
    {f : R →+* S} : f 1 = 0 ↔ Subsingleton S := by
  rw [map_one, eq_comm, ← subsingleton_iff_zero_eq_one]

theorem RingHom.ker_eq_top_iff {R S : Type*} [Semiring R] [Semiring S]
    {f : R →+* S} : RingHom.ker f = ⊤ ↔ Subsingleton S := by
  rw [Ideal.eq_top_iff_one, mem_ker, RingHom.subsingleton]

alias ⟨RingHom.subsingleton_of_ker_eq_top, _⟩ :=
  RingHom.ker_eq_top_iff

-- TODO : tag unprimed version
@[nontriviality]
theorem RingHom.ker_eq_top_of_subsingleton' {R S : Type*} [Semiring R] [Semiring S]
    [Subsingleton S] {f : R →+* S} : RingHom.ker f = ⊤ := RingHom.ker_eq_top_iff.mpr inferInstance

section AlgHomEquiv

-- TODO : relate to `MonoidAlgebra.lift`?
@[simps]
noncomputable def Polynomial.AlgHomEquiv
    (A B : Type*) [CommSemiring A] [Semiring B] [Algebra A B] : B ≃ (A[X] →ₐ[A] B) where
  toFun y := aeval y
  invFun f := f X
  left_inv y := by simp
  right_inv f := by ext; simp

@[simps]
noncomputable def MvPolynomial.AlgHomEquiv
    (A B σ : Type*) [CommSemiring A] [CommSemiring B] [Algebra A B] :
    (σ → B) ≃ (MvPolynomial σ A →ₐ[A] B) where
  toFun y := aeval y
  invFun f i := f (X i)
  left_inv y := by simp
  right_inv f := by ext; simp

end AlgHomEquiv

-- TODO : make an `IsUnit.normalize` lemma also from the existing `normalize_eq_one`
@[simp]
theorem IsUnit.normUnit {α : Type*} [MonoidWithZero α] [NormalizationMonoid α]
    {u : α} : (hu : IsUnit u) → normUnit u = hu.unit⁻¹ := fun ⟨u, hu⟩ ↦ by simp [← hu]

noncomputable def _root_.Module.Basis.mkOfSpanning
    {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommMonoid M] [Module R M]
    [Module.Finite R M] [Module.Free R M]
    {v : ι → M} (hι : Fintype.card ι = Module.finrank R M)
    (hsp : ⊤ ≤ Submodule.span R (Set.range v)) : Module.Basis ι R M :=
  .ofEquivFun <| LinearEquiv.symm <| LinearEquiv.ofBijective (Module.piEquiv _ R _ v) <| by
    exact OrzechProperty.bijective_of_surjective_of_finrank_le (Module.piEquiv _ _ _ _)
      (by simp_all) (by nontriviality R; simp [hι])

@[simp]
theorem _root_.Module.Basis.coe_mkOfSpanning
    {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommMonoid M] [Module R M]
    [Module.Finite R M] [Module.Free R M]
    {v : ι → M} (hι : Fintype.card ι = Module.finrank R M)
    (hsp : ⊤ ≤ Submodule.span R (Set.range v)) :
    ⇑(Module.Basis.mkOfSpanning hι hsp) = v := by
  classical
  simp [Module.Basis.mkOfSpanning, Module.piEquiv_apply_apply]

open scoped Classical in
theorem _root_.Submodule.span_range_natDegree_minpoly_eq_adjoin
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {x : A} (hx : IsIntegral R x) :
    Submodule.span R (Finset.image (x ^ ·) (Finset.range (natDegree (minpoly R x)))) =
      Subalgebra.toSubmodule (Algebra.adjoin R {x}) :=
  Submodule.span_range_natDegree_eq_adjoin (minpoly.monic hx) (minpoly.aeval R x)

variable {R : Type*} {S : Type*} [CommRing R] [Ring S] [Algebra R S]

section element

variable {x : S}

/-
## Lemmas about principal generators for an algebra
-/

namespace Algebra

-- TODO : decide which of the adjoin_eq_top bits should be upstreamed, and where

theorem adjoin_eq_top_iff_aeval_surjective :
    R[x] = ⊤ ↔ Function.Surjective (aeval x : R[X] →ₐ[R] S) := by
  rw [adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]

theorem aeval_surjective (hx : R[x] = ⊤) : Function.Surjective (aeval x : R[X] →ₐ[R] S) :=
  (adjoin_eq_top_iff_aeval_surjective ..).mp hx

theorem finite_iff_isIntegral_of_adjoin_eq_top (hx : R[x] = ⊤) :
    Module.Finite R S ↔ IsIntegral R x where
  mp _ := _root_.IsIntegral.of_finite R x
  mpr h :=
    have := Algebra.finite_adjoin_simple_of_isIntegral h
    Module.Finite.equiv ((Subalgebra.equivOfEq _ _ hx).trans Subalgebra.topEquiv).toLinearEquiv

theorem adjoin_eq_top_of_mem_adjoin
    (hx : R[x] = ⊤) {y : S} (hy : x ∈ Algebra.adjoin R {y}) : R[y] = ⊤ := by
  rw [_root_.eq_top_iff, ← hx]
  exact adjoin_le (by simp [hy])

theorem adjoin_add_algebraMap_eq_top (hx : R[x] = ⊤) (r : R) :
    R[x + (algebraMap _ _ r)] = ⊤ := adjoin_eq_top_of_mem_adjoin hx <| by
  nth_rw 2 [show x = x + (algebraMap _ _ r) - (algebraMap _ _ r) by simp]
  exact Subalgebra.sub_mem (adjoin R {x + (algebraMap _ _ r)}) (by membership) (by membership)

theorem adjoin_algebraMap_mul_eq_top {F : Type*} [Field F] [Algebra F S]
    {x : S} (hx : F[x] = ⊤) {r : F} (hr : r ≠ 0) :
    F[(algebraMap _ _ r) * x] = ⊤ := adjoin_eq_top_of_mem_adjoin hx <| by
    nth_rw 2 [show x = (algebraMap _ _ r⁻¹) * ((algebraMap _ _ r) * x) by
      rw [← mul_assoc, ← map_mul]; simp [hr]]
    exact Subalgebra.mul_mem (adjoin F {algebraMap _ _ r * x}) (by membership) (by membership)


-- TODO : general universal property for generators?
section liftEquiv

variable {T : Type*} [Ring T] [Algebra R T] (hx : R[x] = ⊤)

noncomputable def liftEquiv :
    { y : T // ∀ g : R[X], g.aeval x = 0 → g.aeval y = 0 } ≃ (S →ₐ[R] T) :=
  ((AlgHomEquiv R T).subtypeEquiv (by simp [le_iff_mem_imp_mem])).trans <|
  AlgHom.liftOfSurjective' _ (aeval_surjective hx)

@[simp]
theorem liftEquiv_symm_apply (φ : S →ₐ[R] T) :
    (liftEquiv hx).symm φ = φ x := by simp [liftEquiv, AlgHom.liftOfRightInverse_symm]

include hx in
theorem algHom_ext ⦃φ ψ : S →ₐ[R] T⦄ (h : φ x = ψ x) : φ = ψ := by
  rw [← Equiv.apply_eq_iff_eq (liftEquiv hx).symm]
  ext
  simp [h]

variable {y : T} (hy : ∀ g : R[X], g.aeval x = 0 → g.aeval y = 0)

@[simp]
theorem liftEquiv_aeval_apply (g : R[X]) : (liftEquiv hx ⟨_, hy⟩) (g.aeval x) = g.aeval y := by
  simpa [liftEquiv] using AlgHom.liftOfRightInverse_comp_apply ..

@[simp]
theorem liftEquiv_comp_aeval : (liftEquiv hx ⟨_, hy⟩).comp (aeval x) = aeval y := by
  simpa [liftEquiv] using AlgHom.liftOfRightInverse_comp ..

@[simp]
theorem liftEquiv_root : (liftEquiv hx ⟨_, hy⟩) x = y := by
  simpa using liftEquiv_aeval_apply hx hy X

-- TODO : liftEquiv_eq without unnecessary assumption

end liftEquiv

variable {g : R[X]}

theorem isUnit_iff_subsingleton_of_ker_aeval (h : RingHom.ker (aeval x) = Ideal.span {g}) :
    IsUnit g ↔ Subsingleton S := by
  rw [← Ideal.span_singleton_eq_top, ← h, ← RingHom.ker_coe_toRingHom, RingHom.ker_eq_top_iff]

alias ⟨subsingleton_of_ker_aeval, _⟩ := isUnit_iff_subsingleton_of_ker_aeval

theorem isUnit_of_ker_aeval [Subsingleton S] (h : RingHom.ker (aeval x) = Ideal.span {g}) :
    IsUnit g := (isUnit_iff_subsingleton_of_ker_aeval h).mpr inferInstance

theorem nontrivial_of_ker_aeval (h : RingHom.ker (aeval x) = Ideal.span {g}) (hg : ¬ IsUnit g) :
    Nontrivial S := by
  rw [isUnit_iff_subsingleton_of_ker_aeval h] at hg
  exact not_subsingleton_iff_nontrivial.mp hg

theorem not_isUnit_of_ker_aeval [Nontrivial S] (h : RingHom.ker (aeval x) = Ideal.span {g}) :
    ¬ IsUnit g := fun hc ↦ by
    rw [isUnit_iff_subsingleton_of_ker_aeval h] at hc
    exact false_of_nontrivial_of_subsingleton S

theorem aeval_eq_zero_iff_of_ker_aeval_eq_span_singleton
    (h : RingHom.ker (aeval x) = Ideal.span {g}) {f} : f.aeval x = 0 ↔ g ∣ f := by
  rw [← RingHom.mem_ker, h, Ideal.mem_span_singleton]

variable (x g)

@[mk_iff IsSimpleGenerator.def]
structure IsSimpleGenerator : Prop where
  adjoin_eq_top : R[x] = ⊤
  ker_aeval : RingHom.ker (aeval x) = Ideal.span {g}

namespace IsSimpleGenerator

variable {x g}

theorem aeval_eq_zero_iff (h : IsSimpleGenerator x g) {f : R[X]} : f.aeval x = 0 ↔ g ∣ f :=
  aeval_eq_zero_iff_of_ker_aeval_eq_span_singleton h.ker_aeval

theorem aeval_self (h : IsSimpleGenerator x g) : g.aeval x = 0 := by rw [h.aeval_eq_zero_iff]

variable {T : Type*} [Ring T] [Algebra R T]

theorem aeval_gen_eq_zero_iff (y : T) (h : IsSimpleGenerator x g) :
    g.aeval y = 0 ↔ ∀ f : R[X], f.aeval x = 0 → f.aeval y = 0 where
  mp hy f hf := aeval_eq_zero_of_dvd_aeval_eq_zero (by simpa [h.aeval_eq_zero_iff] using hf) hy
  mpr hy := by simpa using hy g (by simp [h.aeval_eq_zero_iff])

variable (h : IsSimpleGenerator x g)

section lift

noncomputable def liftEquiv :
    { y : T // g.aeval y = 0 } ≃ (S →ₐ[R] T) :=
  ((Equiv.refl _).subtypeEquiv fun y ↦ by simpa using h.aeval_gen_eq_zero_iff y).trans <|
  Algebra.liftEquiv h.adjoin_eq_top

@[simp]
theorem liftEquiv_symm_apply {φ : S →ₐ[R] T} :
    h.liftEquiv.symm φ = φ x := by simp [liftEquiv]

variable {y : T} (hy : g.aeval y = 0)

noncomputable def lift : S →ₐ[R] T := h.liftEquiv ⟨_, hy⟩

@[simp]
theorem lift_aeval (f : R[X]) : h.lift hy (f.aeval x) = f.aeval y := by
  simp [lift, liftEquiv]

@[simp]
theorem lift_root : h.lift hy x = y := by simpa using h.lift_aeval hy X

-- TODO : liftEquiv_eq without unnecessary assumption

@[simp]
/- Make `lift` the preferred spelling -/
theorem liftEquiv_apply (h : IsSimpleGenerator x g) {z : S} :
    h.liftEquiv ⟨y, hy⟩ z = h.lift hy z := rfl

end lift

section equiv

variable {S' : Type*} [Ring S'] [Algebra R S'] {x' : S'} {g' : R[X]}

section root

variable (h' : IsSimpleGenerator x' g') (hx : g'.aeval x = 0) (hx' : g.aeval x' = 0)

@[simps! -isSimp apply]
noncomputable def equivOfRoot : S ≃ₐ[R] S' :=
  AlgEquiv.ofAlgHom (h.lift hx') (h'.lift hx)
    (algHom_ext h'.adjoin_eq_top (by simp)) (algHom_ext h.adjoin_eq_top (by simp))

@[simp]
theorem equivOfRoot_symm : (equivOfRoot h h' hx hx').symm = equivOfRoot h' h hx' hx := by
  ext; simp [equivOfRoot]

@[simp]
theorem equivOfRoot_aeval (f : R[X]) : equivOfRoot h h' hx hx' (f.aeval x) = aeval x' f := by
  simp [equivOfRoot_apply]

@[simp]
theorem equivOfRoot_root : equivOfRoot h h' hx hx' x = x' := by simp [equivOfRoot_apply]

end root

section equal

variable (h' : IsSimpleGenerator x' g)

noncomputable def equiv : S ≃ₐ[R] S' :=
  equivOfRoot h h' h.aeval_self h'.aeval_self

@[simp]
theorem equiv_apply (z : S) :
    equiv h h' z = equivOfRoot h h' h.aeval_self h'.aeval_self z := by simp [equiv]

@[simp]
theorem equiv_symm : (equiv h h').symm = equiv h' h := by simp [equiv]

end equal

end equiv

section map

variable {T : Type*} [Ring T] [Algebra R T] (φ : S ≃ₐ[R] T)

theorem map (h : IsSimpleGenerator x g) : IsSimpleGenerator (φ x) g where
  adjoin_eq_top := by
    have : (R[x]).map φ.toAlgHom = ⊤ := by
      simp [h.adjoin_eq_top, AlgHom.range_eq_top, AlgEquiv.surjective]
    simpa [AlgHom.map_adjoin φ.toAlgHom {x}]
  ker_aeval := by
    rw [Polynomial.aeval_algEquiv, AlgHom.ker_coe, AlgHom.comp_toRingHom,
        AlgEquiv.toRingHom_toAlgHom, ← RingEquiv.toRingHom_eq_coe, RingHom.ker_equiv_comp,
        RingHom.ker_coe_toRingHom, h.ker_aeval]

@[simp]
theorem equivOfRoot_map :
    equivOfRoot h (h.map φ) h.aeval_self (by simpa [aeval_algEquiv] using h.aeval_self) = φ := by
  apply_fun AlgHom.ofClass using AlgEquiv.coe_toAlgHom_injective
  exact algHom_ext h.adjoin_eq_top (by simp)

end map

end Algebra.IsSimpleGenerator

open Algebra Polynomial

/-
## Lemmas about *integral* principal generators for an algebra
-/

variable {g : R[X]}

variable (x g) in
structure IsIntegralUnique : Prop where
  monic : g.Monic
  ker_aeval : RingHom.ker (aeval x : _ →ₐ[R] S) = Ideal.span {g}

namespace IsIntegralUnique

variable (x g) in
@[nontriviality]
theorem of_subsingleton [Subsingleton R] : IsIntegralUnique x g where
  monic := by simp [nontriviality]
  ker_aeval := by simp [nontriviality]

variable (R x) in
@[nontriviality]
theorem of_subsingleton_gen_one [Subsingleton S] : IsIntegralUnique x (1 : R[X]) where
  monic := by simp
  ker_aeval := by rw [← RingHom.ker_coe_toRingHom]; simp [nontriviality]

theorem of_ker_aeval_eq_span_minpoly
    (hx : IsIntegral R x) (h : RingHom.ker (aeval x) = Ideal.span {minpoly R x}) :
    IsIntegralUnique x (minpoly R x) where
  monic := minpoly.monic hx
  ker_aeval := h

theorem of_ker_aeval_eq_span' [IsDomain R] (hx : IsIntegral R x)
    (h : RingHom.ker (aeval x) = Ideal.span {g}) :
    have hu : IsUnit g.leadingCoeff :=
      (minpoly.monic hx).isUnit_leadingCoeff_of_dvd (by simp [← Ideal.mem_span_singleton, ← h])
    IsIntegralUnique x (C (↑hu.unit⁻¹ : R) * g) where
  monic := by
    generalize_proofs
    simpa [Units.smul_def, smul_eq_C_mul] using monic_of_isUnit_leadingCoeff_inv_smul ‹_›
  ker_aeval := by
    simpa [h, Ideal.span_singleton_eq_span_singleton] using
      associated_unit_mul_right _ _ (by simp)

-- TODO : avoid `generalize_proofs`?
theorem of_ker_aeval_eq_span [IsDomain R] [NormalizationMonoid R] (hx : IsIntegral R x)
    (h : RingHom.ker (aeval x) = Ideal.span {g}) :
    IsIntegralUnique x (normalize g) := by
  convert of_ker_aeval_eq_span' hx h
  generalize_proofs _ pf
  simp [normalize, pf, mul_comm]

theorem of_aeval_eq_zero_imp_minpoly_dvd (hx : IsIntegral R x)
    (h : ∀ {f}, f.aeval x = 0 → minpoly R x ∣ f) : IsIntegralUnique x (minpoly R x) where
  monic := minpoly.monic hx
  ker_aeval := by
    ext f
    simpa [Ideal.mem_span_singleton] using
      ⟨h, fun h' ↦ aeval_eq_zero_of_dvd_aeval_eq_zero h' (minpoly.aeval R x)⟩

theorem of_unique_of_degree_le_degree_minpoly (hx : IsIntegral R x)
    (h : ∀ f : R[X], f.Monic → f.aeval x = 0 → f.degree ≤ (minpoly R x).degree → f = minpoly R x) :
    IsIntegralUnique x (minpoly R x) := of_aeval_eq_zero_imp_minpoly_dvd hx <| fun {g} hg ↦ by
  nontriviality R
  have := degree_modByMonic_lt g (minpoly.monic hx)
  simpa [modByMonic_eq_zero_iff_dvd (minpoly.monic hx), ← Ideal.mem_span_singleton] using
    h (minpoly R x + g %ₘ minpoly R x)
    (Monic.add_of_left (minpoly.monic hx) ‹_›)
    (by simp_all [Polynomial.modByMonic_eq_sub_mul_div])
    (by rw [degree_add_eq_left_of_degree_lt ‹_›])

variable (h : IsIntegralUnique x g)

theorem aeval_eq_zero_iff (h : IsIntegralUnique x g) {f : R[X]} : f.aeval x = 0 ↔ g ∣ f :=
  aeval_eq_zero_iff_of_ker_aeval_eq_span_singleton h.ker_aeval

theorem aeval_gen (h : IsIntegralUnique x g) : g.aeval x = 0 := by rw [h.aeval_eq_zero_iff]

theorem isIntegral (h : IsIntegralUnique x g) : IsIntegral R x := ⟨g, h.monic, h.aeval_gen⟩

theorem gen_eq_one_iff_subsingleton (h : IsIntegralUnique x g) : g = 1 ↔ Subsingleton S := by
  rw [← isUnit_iff_subsingleton_of_ker_aeval h.ker_aeval, h.monic.isUnit_iff]

alias ⟨subsingleton, _⟩ := gen_eq_one_iff_subsingleton

set_option warning.simp.varHead false in
@[nontriviality]
theorem gen_eq_one [Subsingleton S] (h : IsIntegralUnique x g) : g = 1 :=
  h.gen_eq_one_iff_subsingleton.mpr inferInstance

theorem nontrivial (h : IsIntegralUnique x g) (hg : g ≠ 1) : Nontrivial S := by
  rw [ne_eq, h.gen_eq_one_iff_subsingleton] at hg
  exact not_subsingleton_iff_nontrivial.mp hg

theorem gen_ne_one [Nontrivial S] (h : IsIntegralUnique x g) : g ≠ 1 := fun hc ↦ by
  rw [h.gen_eq_one_iff_subsingleton] at hc
  exact false_of_nontrivial_of_subsingleton S

theorem natDegree_gen_pos [Nontrivial S] (h : IsIntegralUnique x g) : 0 < g.natDegree := by
  by_contra hg
  exact h.gen_ne_one (eq_one_of_monic_natDegree_zero h.monic (by lia))

theorem degree_gen_pos [Nontrivial S] (h : IsIntegralUnique x g) : 0 < g.degree :=
  natDegree_pos_iff_degree_pos.mp h.natDegree_gen_pos

theorem minpoly_eq_gen (h : IsIntegralUnique x g) : minpoly R x = g := by
  rw [eq_of_monic_of_dvd_of_natDegree_le h.monic (minpoly.monic h.isIntegral)]
  · simp [← Ideal.mem_span_singleton, ← h.ker_aeval]
  · exact Polynomial.natDegree_le_natDegree <| minpoly.min _ x h.monic <| by
      simp [h.aeval_eq_zero_iff]

theorem gen_unique (h : IsIntegralUnique x g) {g' : R[X]}
    (h' : IsIntegralUnique x g') : g = g' := by
  rw [← h.minpoly_eq_gen, ← h'.minpoly_eq_gen]

theorem irreducible_gen [IsDomain R] [IsDomain S] (h : IsIntegralUnique x g) : Irreducible g := by
  rw [← h.minpoly_eq_gen]
  exact minpoly.irreducible h.isIntegral

theorem isIntegralUnique_minpoly (h : IsIntegralUnique x g) : IsIntegralUnique x (minpoly R x) :=
  .of_ker_aeval_eq_span_minpoly h.isIntegral <| h.minpoly_eq_gen ▸ h.ker_aeval

theorem eq_gen_of_degree_le_degree_gen (h : IsIntegralUnique x g)
    {f : R[X]} (hmo : f.Monic) (hf : f.aeval x = 0) (fmin : f.degree ≤ g.degree) : f = g :=
  eq_of_monic_of_dvd_of_natDegree_le h.monic hmo
    (h.aeval_eq_zero_iff.mp hf) (natDegree_le_natDegree fmin)

theorem eq_gen_of_aeval_eq_zero_imp_degree_ge (h : IsIntegralUnique x g)
    {f : R[X]} (hmo : f.Monic) (hf : f.aeval x = 0)
    (hmin : ∀ k : R[X], k.Monic → k.aeval x = 0 → f.degree ≤ k.degree) : f = g :=
  eq_gen_of_degree_le_degree_gen h hmo hf <| hmin g h.monic h.aeval_gen

theorem eq_gen_of_ker_aeval_eq_span (h : IsIntegralUnique x g) {f : R[X]} (hf : f.Monic)
    (hker : RingHom.ker (aeval x) = Ideal.span {f}) : f = g :=
  eq_of_ideal_span_eq_of_monic hf h.monic (by simp [← hker, h.ker_aeval])

theorem modByMonic_gen_eq_iff_aeval_eq (h : IsIntegralUnique x g) (f₁ f₂ : R[X]) :
    f₁ %ₘ g = f₂ %ₘ g ↔ f₁.aeval x = f₂.aeval x := by
  rw [← sub_eq_zero, ← sub_modByMonic, modByMonic_eq_zero_iff_dvd h.monic,
      ← h.aeval_eq_zero_iff, map_sub, sub_eq_zero]

end IsIntegralUnique

variable (x g) in
structure IsIntegralUniqueGen : Prop extends
    IsSimpleGenerator x g, IsIntegralUnique x g

namespace IsIntegralUniqueGen

theorem isIntegralUniqueGen_minpoly (h : IsIntegralUniqueGen x g) :
    IsIntegralUniqueGen x (minpoly R x) where
  __ := h.isIntegralUnique_minpoly
  __ := h.toIsSimpleGenerator

-- TODO : improve proof
theorem of_basis [Module.Finite R S] {n} (B : Module.Basis (Fin n) R S)
    (hB : ∀ i, B i = x ^ (i : ℕ)) :
    IsIntegralUniqueGen x (X ^ n - ∑ i : Fin n, C (B.repr (x ^ n) i) * X ^ (i : ℕ)) where
  __ : IsIntegralUnique x _ := by
    nontriviality R
    rcases subsingleton_or_nontrivial S with (hS | hS)
    · have : n = 0 := by
        rw [← Module.finrank_zero_of_subsingleton (R := R) (M := S),
            Module.finrank_eq_card_basis B, Fintype.card_fin]
      rw! (castMode := .all) [this]
      simp [nontriviality]
    have n_pos : 0 < n := @Fin.pos' _ B.index_nonempty
    set f := X ^ n - ∑ i : Fin n, C (B.repr (x ^ n) i) * X ^ (i : ℕ) with f_def
    have aeval_f : f.aeval x = 0 := by
      suffices x ^ n - ∑ i, (B.repr (x ^ n)) i • x ^ (i : ℕ) = 0 by simpa [f, ← Algebra.smul_def]
      rw (occs := [1]) [sub_eq_zero, ← B.linearCombination_repr (x ^ n),
                        Finsupp.linearCombination_apply, Finsupp.sum_fintype] <;>
      simp [hB]
    have f_monic : f.Monic := by
        nontriviality R
        apply (monic_X_pow _).sub_of_left _
        simp [degree_sum_fin_lt]
    have f_deg : f.natDegree = n := natDegree_eq_of_degree_eq_some <| by
      rw [f_def, degree_sub_eq_left_of_degree_lt, degree_X_pow]
      simp [degree_sum_fin_lt]
    refine ⟨f_monic, ?_⟩
    ext g
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    refine ⟨fun hg ↦ ?_, fun h ↦ by apply aeval_eq_zero_of_dvd_aeval_eq_zero h aeval_f⟩
    nontriviality R
    have : (g %ₘ f).natDegree < n := by
      simpa [f_deg] using natDegree_modByMonic_lt g f_monic (fun hc ↦ by clear f_def; simp_all)
    rw [← modByMonic_eq_zero_iff_dvd f_monic,
        Polynomial.ext_iff_natDegree_le (n := n - 1) (by lia) (by simp)]
    rw [← aeval_modByMonic_eq_self_of_root aeval_f, ← B.forall_coord_eq_zero_iff,
        aeval_eq_sum_range' this, Finset.sum_range, Fin.forall_iff] at hg
    simp_rw [← hB, B.coord_apply, map_sum, map_smul, B.repr_self] at hg
    simpa [Finsupp.single_eq_pi_single, ← Nat.le_pred_iff_lt n_pos] using hg
  adjoin_eq_top := by
    rw [← toSubmodule_eq_top, _root_.eq_top_iff, ← B.span_eq, Submodule.span_le]
    grind [membership, Subalgebra.coe_toSubmodule, SetLike.mem_coe] -- TODO : tag `SetLike.mem_coe`

theorem of_adjoin_eq_top [Module.Finite R S] [Module.Free R S] (hx : R[x] = ⊤) :
    IsIntegralUniqueGen x (minpoly R x) := by
  refine IsIntegralUniqueGen.isIntegralUniqueGen_minpoly <| IsIntegralUniqueGen.of_basis
    (Module.Basis.mkOfSpanning (ι := Fin (Module.finrank R S)) (v := fun i ↦ x ^ (i : ℕ))
      (by simp) ?_) ?_
  · have := Submodule.span_range_natDegree_minpoly_eq_adjoin (IsIntegral.of_finite R x)
    simp only [Finset.coe_image, Finset.coe_range, hx, top_toSubmodule] at this
    rw [← this, show (fun i ↦ x ^ i.val) = (fun i ↦ x ^ i) ∘ Fin.val from rfl,
      Set.range_comp, Fin.range_val]
    exact Submodule.span_mono <| Set.image_mono <| by simpa using minpoly.natDegree_le (A := R) x
  · simp

variable (h : IsIntegralUniqueGen x g)

section repr

noncomputable def repr : S →ₗ[R] R[X] where
  toFun y := (Classical.choose (aeval_surjective h.adjoin_eq_top y)) %ₘ g
  map_add' y z := by
    simp_rw [← add_modByMonic, h.modByMonic_gen_eq_iff_aeval_eq, map_add,
        Classical.choose_spec (aeval_surjective h.adjoin_eq_top _)]
  map_smul' c y := by
    simp_rw [← smul_modByMonic, h.modByMonic_gen_eq_iff_aeval_eq, map_smul,
        Classical.choose_spec (aeval_surjective h.adjoin_eq_top _), RingHom.id_apply]

@[simp]
theorem aeval_repr (y : S) : (h.repr y).aeval x = y := by
  simp [repr, aeval_modByMonic_eq_self_of_root h.aeval_gen,
        Classical.choose_spec (aeval_surjective h.adjoin_eq_top _)]

@[simp]
theorem repr_aeval (f : R[X]) : h.repr (f.aeval x) = f %ₘ g := by
  simp [repr, h.modByMonic_gen_eq_iff_aeval_eq,
        Classical.choose_spec (aeval_surjective h.adjoin_eq_top _)]

theorem repr_aeval_eq_self_iff [Nontrivial R] (f : R[X]) :
    h.repr (f.aeval x) = f ↔ f.degree < g.degree := by
  simpa using modByMonic_eq_self_iff h.monic

theorem repr_aeval_eq_self {f : R[X]} (hf : f.degree < g.degree) :
    h.repr (f.aeval x) = f := by
  nontriviality R
  exact (h.repr_aeval_eq_self_iff _).mpr hf

@[simp]
theorem repr_root_pow {n : ℕ} (hdeg : n < g.natDegree) :
    h.repr (x ^ n) = X ^ n := by
  nontriviality R
  rw [← h.repr_aeval_eq_self (f := X ^ n) (by simpa using hdeg)]
  simp

@[simp]
theorem repr_root (hdeg : 1 < g.natDegree) : h.repr x = X := by
  simpa using h.repr_root_pow hdeg

@[simp]
theorem repr_one [Nontrivial S] : h.repr 1 = 1 := by
  simpa using h.repr_root_pow h.natDegree_gen_pos

@[simp]
theorem repr_algebraMap [Nontrivial S] (r : R) :
    h.repr (algebraMap R S r) = algebraMap R R[X] r := by
  simp [Algebra.algebraMap_eq_smul_one, smul_eq_C_mul]

@[simp]
theorem repr_ofNat [Nontrivial S] (n : ℕ) [Nat.AtLeastTwo n] :
    h.repr ofNat(n) = (n : R) := by simpa [OfNat.ofNat] using h.repr_algebraMap n

@[simp]
theorem repr_root_pow_algebraMap :
    h.repr (x ^ g.natDegree) = X ^ g.natDegree - g := by
  nontriviality R
  calc
    _ = h.repr ((X ^ g.natDegree).aeval x) := by simp
    _ = (X ^ g.natDegree - g) %ₘ g := by rw [repr_aeval]; simp [sub_modByMonic, h.monic]
    _ = X ^ g.natDegree - g := by
      rw [modByMonic_eq_self_iff h.monic]
      exact Polynomial.degree_sub_lt_right (by simp [degree_eq_natDegree h.monic.ne_zero])
        h.monic.ne_zero (by simp [h.monic.leadingCoeff])

theorem degree_repr_le [Nontrivial R] (y : S) :
    (h.repr y).degree < g.degree :=
  degree_modByMonic_lt _ h.monic

theorem natDegree_repr_le [Nontrivial S] (y : S) :
    (h.repr y).natDegree < g.natDegree := by
  exact natDegree_modByMonic_lt _ h.monic h.gen_ne_one

theorem repr_coeff_of_natDegree_le (y : S) {i : ℕ} (hi : g.natDegree ≤ i) :
    (h.repr y).coeff i = 0 := by
  nontriviality R
  grind [coeff_eq_zero_of_degree_lt, h.degree_repr_le y, degree_le_of_natDegree_le hi]

end repr

section lift

variable {T : Type*} [CommRing T] [IsDomain T] [Algebra R T]

noncomputable def liftEquivAroots :
    { y : T // y ∈ g.aroots T } ≃ (S →ₐ[R] T) :=
  ((Equiv.refl _).subtypeEquiv fun x ↦ by simp [map_monic_ne_zero h.monic]).trans h.liftEquiv

@[simp]
theorem liftEquivAroots_symm_apply (φ : S →ₐ[R] T) :
    h.liftEquivAroots.symm φ = φ x := by simp [liftEquivAroots, Equiv.refl]

@[simp]
theorem liftEquivAroots_apply_apply {y : T} (hy : y ∈ g.aroots T) (z : S) :
    h.liftEquivAroots ⟨y, hy⟩ z = h.lift (y := y) (by simp_all) z := by
  simp [liftEquivAroots, Equiv.refl]

noncomputable abbrev fintypeAlgHom : Fintype (S →ₐ[R] T) :=
  letI := Classical.decEq T
  Fintype.ofEquiv _ h.liftEquivAroots

end lift

section equiv

variable {S' : Type*} [Ring S'] [Algebra R S'] {x' : S'}

variable (h' : IsIntegralUniqueGen x' g)

noncomputable def equiv : S ≃ₐ[R] S' :=
  IsSimpleGenerator.equiv h.toIsSimpleGenerator h'.toIsSimpleGenerator

@[simp]
theorem equiv_apply (z : S) :
    equiv h h' z = IsSimpleGenerator.equiv
      h.toIsSimpleGenerator h'.toIsSimpleGenerator z := by
  simp [equiv]

@[simp]
theorem equiv_symm : (equiv h h').symm = equiv h' h := by simp [equiv]

end equiv

section map

variable {T : Type*} [Ring T] [Algebra R T] (φ : S ≃ₐ[R] T)

theorem map (h : IsIntegralUniqueGen x g) : IsIntegralUniqueGen (φ x) g where
  __ : IsSimpleGenerator (φ x) g := h.toIsSimpleGenerator.map φ
  monic := h.monic

@[simp]
theorem equivOfRoot_map : h.equivOfRoot (h.map φ).toIsSimpleGenerator
    h.aeval_gen (h.map φ).aeval_gen = φ := by
  apply_fun AlgHom.ofClass using AlgEquiv.coe_toAlgHom_injective
  exact algHom_ext h.adjoin_eq_top (by simp)

end map

section basis

open Module

-- TODO : `AddMonoidAlgebra.coeffLinearMap`?
noncomputable def coeff : S →ₗ[R] ℕ →₀ R :=
  { toFun := AddMonoidAlgebra.coeff,
    map_add' p q := by ext; simp, map_smul' c p := by ext; simp } ∘ₗ
  h.repr

theorem coeff_apply (z : S) : h.coeff z = (h.repr z).coeff := by simp [coeff]

theorem coeff_apply_of_natDegree_le (z : S) {i : ℕ} (hi : g.natDegree ≤ i) :
    h.coeff z i = 0 := by
  nontriviality R
  simpa [coeff_apply] using h.repr_coeff_of_natDegree_le z hi

theorem coeff_root_pow {n} (hn : n < g.natDegree) :
    h.coeff (x ^ n) = Finsupp.single n 1 := by
  ext i
  simp [coeff_apply, hn, Finsupp.single_apply, Eq.comm] -- TODO : fix properly (avoid Eq.comm)

theorem coeff_root_pow_natDegree {i : ℕ} (hi : i < g.natDegree) :
    h.coeff (x ^ g.natDegree) i = - g.coeff i := by
  simp [coeff_apply, show i ≠ g.natDegree by lia]

theorem coeff_root (hdeg : 1 < g.natDegree) : h.coeff x = Finsupp.single 1 1 := by
  rw [← h.coeff_root_pow hdeg, pow_one]

@[simp]
theorem coeff_one [Nontrivial S] : h.coeff 1 = Finsupp.single 0 1 := by
  simp [← h.coeff_root_pow h.natDegree_gen_pos]

@[simp]
theorem coeff_algebraMap [Nontrivial S] (r : R) :
    h.coeff (algebraMap R S r) = Finsupp.single 0 r := by
  ext i
  simp [coeff_apply, coeff_C, Finsupp.single_apply, Eq.comm] -- TODO : fix properly (avoid Eq.comm)

@[simp]
theorem coeff_ofNat [Nontrivial S] (n : ℕ) [Nat.AtLeastTwo n] :
    h.coeff ofNat(n) = Finsupp.single 0 (n : R) := by
  simpa [OfNat.ofNat] using h.coeff_algebraMap n

-- TODO : improve proof
noncomputable def basis : Basis (Fin g.natDegree) R S := .ofRepr
  { toFun y := (h.coeff y).comapDomain _ Fin.val_injective.injOn
    invFun f := Polynomial.aeval x ⟨f.mapDomain Fin.val⟩
    left_inv y := by
      simp only
      rw [Finsupp.mapDomain_comapDomain _ Fin.val_injective]
      · convert h.aeval_repr y
        simp [coeff_apply]
      · intro i hi
        contrapose hi
        simpa using h.coeff_apply_of_natDegree_le y (by simpa using hi)
    right_inv f := by
      nontriviality R
      ext i
      suffices ⟨f.mapDomain Fin.val⟩ %ₘ g =
               ⟨f.mapDomain Fin.val⟩ by
        convert Finsupp.comapDomain_apply Fin.val _ Fin.val_injective.injOn _
        -- TODO : Set.univ version of mapDomain_apply'
        simp [coeff_apply, this,
          f.mapDomain_apply' Set.univ (fun _ _ ↦ trivial) Fin.val_injective.injOn trivial]
      rw [Polynomial.modByMonic_eq_self_iff h.monic,
          degree_eq_natDegree h.monic.ne_zero, degree_lt_iff_coeff_zero]
      intro m hm
      simpa using Finsupp.mapDomain_of_notMem_range _ _ (by simpa)
    map_add' := by simp [Finsupp.comapDomain_add_of_injective Fin.val_injective]
    map_smul' := by simp [Finsupp.comapDomain_smul_of_injective Fin.val_injective] }

@[simp]
theorem coe_basis : ⇑h.basis = fun i : Fin g.natDegree ↦ x ^ (i : ℕ) := by
  simp [basis, Polynomial.single_eq_monomial]

theorem basis_apply (i) : h.basis i = x ^ (i : ℕ) := by simp

theorem root_pow_eq_basis_apply {i} (hdeg : i < g.natDegree) :
    x ^ i = h.basis ⟨i, hdeg⟩ := by simp

theorem root_eq_basis_one (hdeg : 1 < g.natDegree) : x = h.basis ⟨1, hdeg⟩ := by simp

theorem one_eq_basis_zero [Nontrivial S] :
    1 = h.basis ⟨0, h.natDegree_gen_pos⟩ := by simp

include h in
theorem free : Free R S := .of_basis h.basis

include h in
theorem finite : Module.Finite R S := .of_basis h.basis

include h in
theorem finrank_eq_natDegree [Nontrivial R] : finrank R S = g.natDegree := by
  rw [finrank_eq_card_basis h.basis, Fintype.card_fin]

include h in
theorem finrank_eq_degree [Nontrivial R] : finrank R S = g.degree := by
  rw [h.finrank_eq_natDegree, degree_eq_natDegree h.monic.ne_zero]

-- TODO : improve proof
protected theorem leftMulMatrix : Algebra.leftMulMatrix h.basis x =
    @Matrix.of (Fin g.natDegree) (Fin g.natDegree) _ fun i j ↦
      if ↑j + 1 = g.natDegree then -g.coeff i
      else if (i : ℕ) = j + 1 then 1
      else 0 := by
  nontriviality R
  rw [Algebra.leftMulMatrix_apply, ← LinearEquiv.eq_symm_apply]
  refine h.basis.ext fun k ↦ ?_
  rw [LinearMap.toMatrix_symm, Matrix.toLin_self]
  simp only [coe_lmul_eq_mul, coe_basis, LinearMap.mul_apply_apply, ← pow_succ', Matrix.of_apply,
             ite_smul, neg_smul, one_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_neg_distrib]
  split_ifs with h'
  · rw [h', eq_neg_iff_add_eq_zero, ← h.aeval_gen, aeval_eq_sum_range, add_comm,
        Finset.sum_range_succ, Finset.sum_range, coeff_natDegree,
        h.monic.leadingCoeff, one_smul]
  · rw [Fintype.sum_eq_single ⟨k + 1, by lia⟩]
    · simp
    intro l hl
    contrapose! hl
    ext
    simp_all

theorem basis_repr_eq_coeff (y : S) (i : Fin _) :
    h.basis.repr y i = h.coeff y ↑i := by
  simp [basis, coeff]

theorem coeff_eq_basis_repr_of_lt_natDegree (z : S) (i : ℕ) (hi : i < g.natDegree) :
    h.coeff z i = h.basis.repr z ⟨i, hi⟩ := by simp [basis_repr_eq_coeff]

theorem coeff_eq_basis_repr (z : S) (i : ℕ) :
    h.coeff z i = if hi : i < natDegree g then h.basis.repr z ⟨i, hi⟩ else 0 := by
  grind [coeff_apply_of_natDegree_le, coeff_eq_basis_repr_of_lt_natDegree]

theorem ext_elem ⦃y z : S⦄ (hyz : ∀ i < natDegree g, h.coeff y i = h.coeff z i) :
    y = z := h.basis.equivFun.injective (by ext; simp [hyz, basis_repr_eq_coeff])

theorem ext_elem_iff {y z : S} :
    y = z ↔ ∀ i < natDegree g, h.coeff y i = h.coeff z i := ⟨by grind, (h.ext_elem ·)⟩

theorem coeff_injective : Function.Injective h.coeff := fun _ _ hyz ↦ h.ext_elem (by simp [hyz])

end basis

end IsIntegralUniqueGen

theorem Algebra.isIntegralUniqueGen_minpoly_iff_finite_and_free (hx : R[x] = ⊤) :
    IsIntegralUniqueGen x (minpoly R x) ↔ Module.Finite R S ∧ Module.Free R S := by
  refine ⟨fun h ↦ ⟨h.finite, h.free⟩, fun ⟨_, _⟩ ↦ .of_adjoin_eq_top hx⟩

end element

section IsAdjoinRoot'

variable (S) (f : R[X])

structure IsAdjoinRoot' : Prop where
  exists_root : ∃ x : S, Algebra.IsSimpleGenerator x f

namespace IsAdjoinRoot'

variable {S f} (h : IsAdjoinRoot' S f)

noncomputable def root := h.exists_root.choose

theorem pe : Algebra.IsSimpleGenerator h.root f := h.exists_root.choose_spec

noncomputable def liftEquiv {T : Type*} [Ring T] [Algebra R T] :
    { y : T // f.aeval y = 0 } ≃ (S →ₐ[R] T) :=
  ((Equiv.refl _).subtypeEquiv (by simp)).trans h.pe.liftEquiv

noncomputable def lift {T : Type*} [Ring T] [Algebra R T] {y : T} (hy : f.aeval y = 0) :
    S →ₐ[R] T := h.pe.lift hy

noncomputable def equiv {T : Type*} [Ring T] [Algebra R T] (h' : IsAdjoinRoot' T f) :
    S ≃ₐ[R] T := h.pe.equiv h'.pe

theorem map (h : IsAdjoinRoot' S f) {T : Type*} [Ring T] [Algebra R T] (φ : S ≃ₐ[R] T) :
    IsAdjoinRoot' T f where
  exists_root := ⟨_, by simpa using (h.pe.map φ)⟩

end IsAdjoinRoot'

structure IsAdjoinRootMonic' : Prop extends IsAdjoinRoot' S f where
  f_monic : f.Monic

namespace IsAdjoinRootMonic'

variable {S f} (h : IsAdjoinRootMonic' S f)

theorem ofIsIntegralUniqueGen {x : S} (hx : IsIntegralUniqueGen x f) : IsAdjoinRootMonic' S f :=
  ⟨⟨x, hx.toIsSimpleGenerator⟩, hx.monic⟩

theorem pe : IsIntegralUniqueGen h.root f where
  __ := h.exists_root.choose_spec
  monic := h.f_monic

@[simp]
theorem minpoly_root : minpoly R h.root = f := h.pe.minpoly_eq_gen

include h in
theorem irreducible [IsDomain R] [IsDomain S] : Irreducible f := h.pe.irreducible_gen

include h in
theorem subsingleton (hf : f = 1) : Subsingleton S := h.pe.gen_eq_one_iff_subsingleton.mp hf

include h in
theorem nontrivial (hf : f ≠ 1) : Nontrivial S := by
  by_contra! _
  exact hf h.pe.gen_eq_one

noncomputable def liftEquivAroots {T : Type*} [CommRing T] [IsDomain T] [Algebra R T] :
    { y : T // y ∈ f.aroots T } ≃ (S →ₐ[R] T) := h.pe.liftEquivAroots

@[reducible]
noncomputable def fintypeAlgHom {T : Type*} [CommRing T] [IsDomain T] [Algebra R T] :
    Fintype (S →ₐ[R] T) := h.pe.fintypeAlgHom

theorem map (h : IsAdjoinRootMonic' S f) {T : Type*} [Ring T] [Algebra R T] (φ : S ≃ₐ[R] T) :
    IsAdjoinRootMonic' T f where
  __ := IsAdjoinRoot'.map h.toIsAdjoinRoot' φ
  f_monic := h.f_monic

include h in theorem free : Module.Free R S := h.pe.free

include h in theorem finite : Module.Finite R S := h.pe.finite

include h in
theorem finrank_eq_natDegree [Nontrivial R] : Module.finrank R S = f.natDegree :=
  h.pe.finrank_eq_natDegree

include h in
theorem finrank_eq_degree [Nontrivial R] : Module.finrank R S = f.degree :=
  h.pe.finrank_eq_degree

end IsAdjoinRootMonic'

end IsAdjoinRoot'
