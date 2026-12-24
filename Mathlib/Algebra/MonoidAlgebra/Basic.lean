/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Yury Kudryashov, Kim Morrison
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Algebra structure on monoid algebras
-/

@[expose] public section

open Finset

open Finsupp hiding single mapDomain

variable {R S T A B C M N O : Type*}

/-! ## Multiplicative monoids -/

namespace MonoidAlgebra

/-! ### Non-unital, non-associative algebra structure -/

section NonUnitalNonAssocAlgebra

variable (R) [Semiring R] [Mul M] [NonUnitalNonAssocSemiring A]

/-- A non-unital `R`-algebra homomorphism from `R[M]` is uniquely defined by its
values on the monomials `single a 1`. -/
@[to_additive (dont_translate := R) /--
A non-unital `R`-algebra homomorphism from `R[M]` is uniquely defined by its
values on the monomials `single a 1`. -/]
theorem nonUnitalAlgHom_ext [DistribMulAction R A] {φ₁ φ₂ : R[M] →ₙₐ[R] A}
    (h : ∀ x, φ₁ (single x 1) = φ₂ (single x 1)) : φ₁ = φ₂ :=
  NonUnitalAlgHom.to_distribMulActionHom_injective <|
    MonoidAlgebra.distribMulActionHom_ext' fun a => DistribMulActionHom.ext_ring (h a)

/-- See {library_note}`partially-applied ext lemmas`. -/
@[ext high]
theorem nonUnitalAlgHom_ext' [DistribMulAction R A] {φ₁ φ₂ : R[M] →ₙₐ[R] A}
    (h : φ₁.toMulHom.comp (ofMagma R M) = φ₂.toMulHom.comp (ofMagma R M)) : φ₁ = φ₂ :=
  nonUnitalAlgHom_ext R <| DFunLike.congr_fun h

set_option backward.isDefEq.respectTransparency false in
/-- The functor `M ↦ R[M]`, from the category of magmas to the category of non-unital,
non-associative algebras over `R` is adjoint to the forgetful functor in the other direction. -/
@[simps apply_apply symm_apply]
noncomputable def liftMagma [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    (M →ₙ* A) ≃ (R[M] →ₙₐ[R] A) where
  toFun f := {
    toAddMonoidHom :=
      (liftAddHom fun x ↦ (smulAddHom R A).flip (f x)).comp coeffAddEquiv.toAddMonoidHom
    map_smul' t' a := by simp [Finsupp.smul_sum, sum_smul_index', mul_smul]
    map_mul' a₁ a₂ := by
      simpa [mul_def, sum_sum_index, add_smul, Finsupp.mul_sum, Finsupp.sum_mul,
        smul_mul_smul_comm] using Finsupp.sum_comm ..
  }
  invFun F := F.toMulHom.comp (ofMagma R M)
  left_inv f := by ext; simp
  right_inv F := by ext; simp

end NonUnitalNonAssocAlgebra

/-! ### Algebra structure -/

section Algebra
variable [CommSemiring R] [Semiring A] [Algebra R A] [Monoid M] [Monoid N]

/-- The instance `Algebra R A[M]` whenever we have `Algebra R A`.

In particular this provides the instance `Algebra R R[M]`. -/
@[to_additive (dont_translate := R A)
/-- The instance `Algebra R A[M]` whenever we have `Algebra R A`.

In particular this provides the instance `Algebra R R[M]`. -/]
noncomputable instance algebra : Algebra R A[M] where
  algebraMap := singleOneRingHom.comp (algebraMap R A)
  smul_def' r a := by ext; simp [coeff_single_one_mul, Algebra.smul_def]
  commutes' r f := by ext; simp [coeff_single_one_mul, coeff_mul_single_one, Algebra.commutes]

/-- `MonoidAlgebra.single 1` as an `AlgHom` -/
@[to_additive (dont_translate := R A) (attr := simps! apply)
/-- `AddMonoidAlgebra.single 0` as an `AlgHom` -/]
noncomputable def singleOneAlgHom : A →ₐ[R] A[M] where
  __ := singleOneRingHom
  commutes' r := by ext; simp; rfl

@[to_additive (attr := simp)]
lemma coe_algebraMap : ⇑(algebraMap R A[M]) = single 1 ∘ algebraMap R A := rfl

lemma single_eq_algebraMap_mul_of (m : M) (r : R) :
    single m r = algebraMap R R[M] r * of R M m := by simp

theorem single_algebraMap_eq_algebraMap_mul_of (m : M) (r : R) :
    single m (algebraMap R A r) = algebraMap R A[M] r * of A M m := by simp

@[to_additive]
instance isLocalHom_singleOneAlgHom : IsLocalHom (singleOneAlgHom : A →ₐ[R] A[M]) where
  map_nonunit := isLocalHom_singleOneRingHom.map_nonunit

@[to_additive (dont_translate := R)]
instance isLocalHom_algebraMap [IsLocalHom (algebraMap R A)] :
    IsLocalHom (algebraMap R A[M]) where
  map_nonunit _ hx := .of_map _ _ <| isLocalHom_singleOneAlgHom (R := R).map_nonunit _ hx

variable (R M) in
/-- The trivial monoid algebra is the base ring. -/
@[to_additive (dont_translate := R A)
/-- The trivial monoid algebra is the base ring. -/]
noncomputable def uniqueAlgEquiv [Subsingleton M] : A[M] ≃ₐ[R] A where
  toRingEquiv := uniqueRingEquiv _
  map_smul' _ _ := by simp

set_option backward.isDefEq.respectTransparency.types false in
variable (R M) in
@[to_additive (dont_translate := A) (attr := simp)]
lemma uniqueAlgEquiv_symm_apply [Subsingleton M] (a : A) :
    (uniqueAlgEquiv R M).symm a = single 1 a := by ext; simp [uniqueAlgEquiv]

-- We want this lemma to fire before `uniqueAlgEquiv_symm_apply`.
@[to_additive (dont_translate := A) (attr := simp↓ high)]
lemma coeff_uniqueAlgEquiv_symm [Subsingleton M] (a : A) (m : M) :
    ((uniqueAlgEquiv R M).symm a).coeff m = a := by simp [Subsingleton.elim m 1]

variable (R M) in
@[to_additive (attr := simp)]
lemma ringEquivOfClass_uniqueAlgEquiv [Unique M] :
    .ofClass (uniqueAlgEquiv R (A := A) M) = uniqueRingEquiv (R := A) M := rfl

@[deprecated (since := "2026-11-23")] alias _root_.AddMonoidAlgebra.toRingEquiv_uniqueAlgEquiv :=
    AddMonoidAlgebra.ringEquivOfClass_uniqueAlgEquiv

@[to_additive existing, deprecated (since := "2026-11-22")] alias toRingEquiv_uniqueAlgEquiv :=
  ringEquivOfClass_uniqueAlgEquiv

variable (R M) in
@[to_additive (attr := simp)]
lemma ringEquivOfClass_symm_uniqueAlgEquiv [Unique M] :
    .ofClass (uniqueAlgEquiv R (A := A) M).symm = (uniqueRingEquiv (R := A) M).symm := rfl

@[deprecated (since := "2026-11-23")] alias
    _root_.AddMonoidAlgebra.toRingEquiv_symm_uniqueAlgEquiv :=
    AddMonoidAlgebra.ringEquivOfClass_symm_uniqueAlgEquiv

@[to_additive existing, deprecated (since := "2026-11-22")] alias toRingEquiv_symm_uniqueAlgEquiv :=
  ringEquivOfClass_symm_uniqueAlgEquiv

variable (R) in
/-- A product monoid algebra is a nested monoid algebra. -/
@[to_additive (dont_translate := R A)
/-- A product monoid algebra is a nested monoid algebra. -/]
noncomputable def curryAlgEquiv : A[M × N] ≃ₐ[R] A[N][M] where
  toRingEquiv := curryRingEquiv
  map_smul' _ r := by
    ext
    simp [curryRingEquiv, curryAddEquiv, curryAddEquiv]

@[to_additive (attr := simp)]
lemma curryAlgEquiv_single (m : M) (n : N) (a : A) :
    curryAlgEquiv R (single (m, n) a) = single m (single n a) := by simp [curryAlgEquiv]

set_option backward.isDefEq.respectTransparency.types false in
@[to_additive (attr := simp)]
lemma curryAlgEquiv_symm_single (m : M) (n : N) (a : A) :
    (curryAlgEquiv R).symm (single m <| single n a) = (single (m, n) a) := by
  simp [curryAlgEquiv]

end Algebra

variable (R A) in
/-- If `f : M → N` is a homomorphism between two magmas, then `MonoidAlgebra.mapDomain f`
is a non-unital algebra homomorphism between their magma algebras. -/
@[to_additive (dont_translate := R A) (attr := simps apply)
/-- If `f : M → N` is a homomorphism between two additive magmas,
then `AddMonoidAlgebra.mapDomain f` is a non-unital algebra homomorphism
between their additive magma algebras. -/]
noncomputable def mapDomainNonUnitalAlgHom [CommSemiring R] [Semiring A] [Algebra R A]
    [Mul M] [Mul N] (f : M →ₙ* N) : A[M] →ₙₐ[R] A[N] where
  __ := mapDomainNonUnitalRingHom A f
  map_mul' := mapDomain_mul f
  map_smul' _ _ := mapDomain_smul ..

variable (A) in
@[to_additive]
theorem mapDomain_algebraMap {F : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Monoid M] [Monoid N] [FunLike F M N] [MonoidHomClass F M N] (f : F) (r : R) :
    mapDomain f (algebraMap R A[M] r) = algebraMap R A[N] r := by
  simp only [coe_algebraMap, mapDomain_single, map_one, (· ∘ ·)]

section lift
variable [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  [Monoid M] [Monoid N] [Monoid O]

/-- `liftNCRingHom` as an `AlgHom`, for when `f` is an `AlgHom` -/
noncomputable def liftNCAlgHom (f : A →ₐ[R] B) (g : M →* B) (h_comm : ∀ x y, Commute (f x) (g y)) :
    A[M] →ₐ[R] B :=
  { liftNCRingHom f g h_comm with
    commutes' := by simp [liftNCRingHom] }

@[simp] lemma coe_liftNCAlgHom (f : A →ₐ[R] B) (g : M →* B) (h_comm) :
    ⇑(liftNCAlgHom f g h_comm) = liftNC f g := rfl

-- The priority must be `high`.
/-- A `R`-algebra homomorphism from `A[M]` is uniquely defined by its
values on the functions `single m 1` and `single 1 a`.

See {library_note}`partially-applied ext lemmas`. Note that the first assumption isn't written as an
equality of `MonoidHom`s because `of` doesn't additivise. -/
@[to_additive (dont_translate := R A B) (attr := ext high) /--
A `R`-algebra homomorphism from `A[M]` is uniquely defined by its
values on the functions `single m 1` and `single 1 a`.

See {library_note}`partially-applied ext lemmas`. Note that the first assumption isn't written as an
equality of `AddMonoidHom`s because `of` doesn't multiplicativise. -/]
lemma algHom_ext ⦃φ₁ φ₂ : A[M] →ₐ[R] B⦄ (single_one_right : ∀ m, φ₁ (single m 1) = φ₂ (single m 1))
    (single_one_left : φ₁.comp singleOneAlgHom = φ₂.comp singleOneAlgHom) :
    φ₁ = φ₂ := by
  ext x
  induction x using induction_linear with
  | zero => simp
  | add => simp_all
  | single m a => simpa [← map_mul] using congr($(single_one_right m) * $single_one_left a)

/-- Version of `algHom_ext` where both assumptions are written as equalities of bundled homs. -/
lemma algHom_ext' ⦃φ₁ φ₂ : A[M] →ₐ[R] B⦄
    (single_one_right : (φ₁ : A[M] →* B).comp (of A M) = (φ₂ : A[M] →* B).comp (of A M))
    (single_one_left : φ₁.comp singleOneAlgHom = φ₂.comp singleOneAlgHom) : φ₁ = φ₂ :=
  algHom_ext (congr($single_one_right ·)) single_one_left

set_option backward.isDefEq.respectTransparency false in
variable (R A M) in
/-- Any monoid homomorphism `M →* A` can be lifted to an algebra homomorphism `R[M] →ₐ[R] A`. -/
noncomputable def lift : (M →* A) ≃ (R[M] →ₐ[R] A) where
  toFun F := liftNCAlgHom (Algebra.ofId R A) F fun _ _ ↦ Algebra.commutes _ _
  invFun f := (f : R[M] →* A).comp (of R M)
  left_inv f := by ext; simp
  right_inv F := by ext; simp

theorem lift_apply' (F : M →* A) (f : R[M]) :
    lift R A M F f = f.coeff.sum fun a b => algebraMap R A b * F a :=
  rfl

theorem lift_apply (F : M →* A) (f : R[M]) :
    lift R A M F f = f.coeff.sum fun a b => b • F a := by simp only [lift_apply', Algebra.smul_def]

theorem lift_def (F : M →* A) : ⇑(lift R A M F) = liftNC (algebraMap R A) F := rfl

@[simp]
theorem lift_symm_apply (F : R[M] →ₐ[R] A) (m : M) : (lift R A M).symm F m = F (single m 1) := rfl

@[simp]
theorem lift_single (F : M →* A) (a b) : lift R A M F (single a b) = b • F a := by
  rw [lift_def, liftNC_single, Algebra.smul_def, AddMonoidHom.coe_ofClass]

theorem lift_of (F : M →* A) (m : M) : lift R A M F (of R M m) = F m := by simp

theorem lift_unique' (F : R[M] →ₐ[R] A) : F = lift R A M ((F : R[M] →* A).comp (of R M)) :=
  ((lift R A M).apply_symm_apply F).symm

/-- Decomposition of a `R`-algebra homomorphism from `R[M]` by
its values on `F (single a 1)`. -/
theorem lift_unique (F : R[M] →ₐ[R] A) (f : R[M]) :
    F f = f.coeff.sum fun a b => b • F (single a 1) := by
  conv_lhs =>
    rw [lift_unique' F]
    simp [lift_apply]

theorem lift_mapRingHom_algebraMap [CommSemiring S] [Algebra S A]
    [Algebra R S] [IsScalarTower R S A]
    (f : M →* A) (x : R[M]) :
    lift _ _ _ f (mapRingHom _ (algebraMap R S) x) = lift _ _ _ f x := by
  induction x using induction with
  | zero => simp
  | single_add a b f _ _ ih => simp [ih]

@[deprecated (since := "2026-06-18")]
alias lift_mapRangeRingHom_algebraMap := lift_mapRingHom_algebraMap

variable (R A) in
/-- If `f : M → N` is a monoid homomorphism, then `MonoidAlgebra.mapDomain f` is an algebra
homomorphism between their monoid algebras. -/
@[to_additive (dont_translate := R A) (attr := simps! apply)
/-- If `f : M → N` is an additive monoid homomorphism, then `MonoidAlgebra.mapDomain f` is an
algebra homomorphism between their additive monoid algebras. -/]
noncomputable def mapDomainAlgHom (f : M →* N) : A[M] →ₐ[R] A[N] where
  toRingHom := mapDomainRingHom A f
  commutes' := by simp

@[to_additive (dont_translate := A) (attr := simp)]
lemma mapDomainAlgHom_id : mapDomainAlgHom R A (.id M) = .id R A[M] := by ext <;> simp

@[to_additive (dont_translate := A) (attr := simp)]
lemma mapDomainAlgHom_comp (f : M →* N) (g : N →* O) :
    mapDomainAlgHom R A (g.comp f) = (mapDomainAlgHom R A g).comp (mapDomainAlgHom R A f) := by
  ext <;> simp

variable (R A) in
/-- If `e : M ≃* N` is a multiplicative equivalence between two monoids, then
`MonoidAlgebra.domCongr e` is an algebra equivalence between their monoid algebras. -/
@[to_additive (dont_translate := A)
/-- If `e : M ≃+ N` is an additive equivalence between two additive monoids, then
`AddMonoidAlgebra.domCongr e` is an algebra equivalence between their additive monoid algebras. -/]
noncomputable def domCongr (e : M ≃* N) : A[M] ≃ₐ[R] A[N] :=
  .ofCommutes (mapDomainRingEquiv A e) fun _ ↦ by ext; simp

@[to_additive (attr := simp)]
lemma coeff_domCongr (e : M ≃* N) (f : A[M]) (n : N) :
    (domCongr R A e f).coeff n = f.coeff (e.symm n) := by simp [domCongr]

@[deprecated (since := "2026-06-18")] alias domCongr_apply := coeff_domCongr

@[to_additive]
theorem domCongr_toAlgHom (e : M ≃* N) : (domCongr R A e).toAlgHom = mapDomainAlgHom R A e := rfl

@[to_additive (attr := simp)]
lemma domCongr_support (e : M ≃* N) (x : A[M]) :
    (domCongr R A e x).coeff.support = x.coeff.support.map e := by simp [domCongr, equivMapDomain]

@[to_additive (attr := simp)]
theorem domCongr_single (e : M ≃* N) (m : M) (a : A) :
    domCongr R A e (single m a) = single (e m) a := by simp [domCongr]

@[to_additive (attr := simp)]
lemma domCongr_comp_lsingle (e : M ≃* N) (m : M) :
    (domCongr R A e).toLinearMap ∘ₗ lsingle m = lsingle (e m) := by ext; simp

@[to_additive (attr := simp)]
theorem domCongr_refl : domCongr R A (.refl M) = .refl := by ext; simp

@[to_additive (attr := simp)]
theorem domCongr_symm (e : M ≃* N) : (domCongr R A e).symm = domCongr R A e.symm := rfl

@[to_additive (attr := simp)]
theorem trans_domCongr_domCongr (e : M ≃* N) (f : N ≃* O) :
    (domCongr R A e).trans (domCongr R A f) = domCongr R A (e.trans f) := by
  ext
  simp

/-- `MonoidAlgebra.domCongr` as a `MonoidHom` from `MulAut`. -/
@[simps]
noncomputable def domCongrAut : MulAut M →* A[M] ≃ₐ[R] A[M] where
  toFun := MonoidAlgebra.domCongr R A
  map_one' := by rw [MulAut.one_def, AlgEquiv.aut_one, domCongr_refl]
  map_mul' _ _ := by rw [MulAut.mul_def, AlgEquiv.aut_mul, trans_domCongr_domCongr]

variable (R) in
/-- Nested monoid algebras can be taken in an arbitrary order. -/
@[to_additive
/-- Nested monoid algebras can be taken in an arbitrary order. -/]
noncomputable def commAlgEquiv : A[M][N] ≃ₐ[R] A[N][M] :=
  (curryAlgEquiv _).symm.trans <| .trans (domCongr _ _ <| .prodComm ..) (curryAlgEquiv _)

@[to_additive (attr := simp)]
lemma symm_commAlgEquiv : (commAlgEquiv R : A[M][N] ≃ₐ[R] A[N][M]).symm = commAlgEquiv R := rfl

@[to_additive (attr := simp)]
lemma commAlgEquiv_single_single (m : M) (n : N) (a : A) :
    commAlgEquiv R (single m <| single n a) = single n (single m a) :=
  commRingEquiv_single_single ..

@[to_additive (dont_translate := A) (attr := simp)]
lemma commAlgEquiv_single_one (m : M) :
    commAlgEquiv R (single m (1 : A[N])) = single 1 (single m 1) := commRingEquiv_single_one ..

-- We want this lemma to be tried before `commAlgEquiv_single_single`.
@[to_additive (dont_translate := A) (attr := simp high)]
lemma commAlgEquiv_single_one_single (m : M) :
    commAlgEquiv R (single 1 <| single m 1) = (single m (1 : A[N])) :=
  commRingEquiv_single_one_single ..

end lift

section mapRange
variable [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C] [Monoid M] [Monoid N]

@[to_additive (attr := simp)]
lemma mapDomainRingHom_comp_algebraMap (f : M →* N) :
    (mapDomainRingHom A f).comp (algebraMap R A[M]) = algebraMap R A[N] := by ext; simp

@[to_additive (attr := simp)]
lemma mapRingHom_comp_algebraMap (f : R →+* S) :
    (mapRingHom (M := M) f).comp (algebraMap _ _) = (algebraMap _ _).comp f := by ext; simp

@[deprecated (since := "2026-06-18")]
alias mapRangeRingHom_comp_algebraMap := mapRingHom_comp_algebraMap

variable (M) in
/-- The algebra homomorphism of monoid algebras induced by a homomorphism of the base algebras. -/
@[to_additive (dont_translate := R)
/-- The algebra homomorphism of additive monoid algebras induced by a homomorphism of the base
algebras. -/]
noncomputable def mapAlgHom (f : A →ₐ[R] B) : A[M] →ₐ[R] B[M] where
  __ := mapRingHom M f
  commutes' := by simp

@[deprecated (since := "2026-06-18")] alias mapRangeAlgHom := mapAlgHom

variable (M) in
@[to_additive (attr := simp)]
lemma toRingHom_mapAlgHom (f : A →ₐ[R] B) :
    (mapAlgHom M f).toRingHom = mapRingHom M f.toRingHom := rfl

@[deprecated (since := "2026-06-18")] alias toRingHom_mapRangeAlgHom := toRingHom_mapAlgHom

@[to_additive (attr := simp)]
lemma coeff_mapAlgHom (f : A →ₐ[R] B) (x : A[M]) (m : M) :
    (mapAlgHom M f x).coeff m = f (x.coeff m) := by simp [mapAlgHom]

@[deprecated (since := "2026-06-18")] alias mapAlgHom_apply := coeff_mapAlgHom
@[deprecated (since := "2026-06-18")] alias mapRangeAlgHom_apply := coeff_mapAlgHom

@[to_additive (attr := simp)]
lemma mapAlgHom_single (f : A →ₐ[R] B) (m : M) (a : A) :
    mapAlgHom M f (single m a) = single m (f a) := by
  classical ext; simp [single_apply, apply_ite f]

@[to_additive (dont_translate := A) (attr := simp)]
lemma mapAlgHom_id : mapAlgHom M (.id R A) = .id R A[M] := by ext <;> simp

@[to_additive (dont_translate := A B C) (attr := simp)]
lemma mapRangeAlgHom_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    mapAlgHom M (g.comp f) = (mapAlgHom M g).comp (mapAlgHom M f) := by ext <;> simp

@[deprecated (since := "2026-06-18")] alias mapRangeAlgHom_single := mapAlgHom_single

variable (R M) in
/-- The algebra isomorphism of monoid algebras induced by an isomorphism of the base algebras. -/
@[to_additive (dont_translate := R) (attr := simps apply)
/-- The algebra isomorphism of additive monoid algebras induced by an isomorphism of the base
algebras. -/]
noncomputable def mapAlgEquiv (e : A ≃ₐ[R] B) : A[M] ≃ₐ[R] B[M] where
  __ := mapAlgHom M e.toAlgHom
  invFun := mapAlgHom M e.symm.toAlgHom
  left_inv _ := by aesop
  right_inv _ := by aesop

@[deprecated (since := "2026-06-18")] alias mapRangeAlgEquiv := mapAlgEquiv

@[to_additive (attr := simp)]
lemma symm_mapAlgEquiv (e : A ≃ₐ[R] B) : (mapAlgEquiv R M e).symm = mapAlgEquiv R M e.symm := rfl

@[deprecated (since := "2026-06-18")] alias symm_mapRangeAlgEquiv := symm_mapAlgEquiv

@[to_additive (attr := simp)]
lemma mapAlgEquiv_trans (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    mapAlgEquiv R M (e₁.trans e₂) = (mapAlgEquiv R M e₁).trans (mapAlgEquiv R M e₂) := by ext; simp

variable (R M) in
/-- `MonoidAlgebra.mapRangeAlgEquiv` as a `MonoidHom` from `A ≃ₐ[R] A`. -/
@[simps]
noncomputable def mapRangeAlgAut : (A ≃ₐ[R] A) →* A[M] ≃ₐ[R] A[M] where
  toFun f := mapAlgEquiv _ _ f
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

end mapRange

section

variable (R) in
/-- When `V` is a `R[M]`-module, multiplication by a group element `g` is a `R`-linear map. -/
noncomputable def GroupSMul.linearMap [Monoid M] [CommSemiring R] (V : Type*) [AddCommMonoid V]
    [Module R V]
    [Module R[M] V] [IsScalarTower R R[M] V] (g : M) : V →ₗ[R] V where
  toFun v := single g (1 : R) • v
  map_add' x y := smul_add (single g (1 : R)) x y
  map_smul' _c _x := smul_algebra_smul_comm _ _ _

variable (R) in
@[simp]
theorem GroupSMul.linearMap_apply [Monoid M] [CommSemiring R] (V : Type*) [AddCommMonoid V]
    [Module R V] [Module R[M] V] [IsScalarTower R R[M] V] (g : M) (v : V) :
    (GroupSMul.linearMap R V g) v = single g (1 : R) • v :=
  rfl

variable [Monoid M] [CommSemiring R] {V W : Type*} [AddCommMonoid V] [Module R V]
  [Module R[M] V] [IsScalarTower R R[M] V] [AddCommMonoid W]
  [Module R W] [Module R[M] W] [IsScalarTower R R[M] W]
  (f : V →ₗ[R] W)

/-- Build a `R[M]`-linear map from a `R`-linear map and evidence that it is `M`-equivariant. -/
def equivariantOfLinearOfComm
    (h : ∀ (g : M) (v : V), f (single g (1 : R) • v) = single g (1 : R) • f v) :
    V →ₗ[R[M]] W where
  toFun := f
  map_add' v v' := by simp
  map_smul' c v := by
    refine induction c ?_ ?_
    · simp
    · intro g r c' _nm _nz w
      dsimp at *
      simp only [add_smul, f.map_add, w, single_eq_algebraMap_mul_of, ← smul_smul]
      rw [algebraMap_smul, algebraMap_smul, f.map_smul, of_apply, h g v]

variable (h : ∀ (g : M) (v : V), f (single g (1 : R) • v) = single g (1 : R) • f v)

@[simp]
theorem equivariantOfLinearOfComm_apply (v : V) : (equivariantOfLinearOfComm f h) v = f v :=
  rfl

end

variable [CommMonoid M] [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- If `S` is an `R`-algebra, then `S[M]` is a `R[M]` algebra.

Warning: This produces a diamond for `Algebra R[M] S[M][M]` and another one for `Algebra R[M] R[M]`.
That's why it is not a global instance. -/
@[to_additive
/-- If `S` is an `R`-algebra, then `S[M]` is an `R[M]`-algebra.

Warning: This produces a diamond for `Algebra R[M] S[M][M]` and another one for `Algebra R[M] R[M]`.
That's why it is not a global instance. -/]
noncomputable abbrev algebraMonoidAlgebra : Algebra R[M] S[M] :=
  (mapRingHom M (algebraMap R S)).toAlgebra

scoped[AlgebraMonoidAlgebra] attribute [instance] MonoidAlgebra.algebraMonoidAlgebra
  AddMonoidAlgebra.algebraAddMonoidAlgebra

open scoped AlgebraMonoidAlgebra

@[to_additive (attr := simp)]
lemma algebraMap_def : algebraMap R[M] S[M] = mapRingHom M (algebraMap R S) := rfl

@[to_additive (dont_translate := R)]
lemma isScalarTower_monoidAlgebra [CommSemiring T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] : IsScalarTower R S[M] T[M] :=
  .of_algebraMap_eq' (mapAlgHom _ (IsScalarTower.toAlgHom R S T)).comp_algebraMap.symm

scoped[AlgebraMonoidAlgebra] attribute [instance] MonoidAlgebra.isScalarTower_monoidAlgebra
  AddMonoidAlgebra.vaddAssocClass_addMonoidAlgebra

end MonoidAlgebra

namespace AddMonoidAlgebra

/-! ### Non-unital, non-associative algebra structure -/

section NonUnitalNonAssocAlgebra

variable (R) [Semiring R] [Add M] [NonUnitalNonAssocSemiring A]

/-- See {library_note}`partially-applied ext lemmas`. -/
@[ext high]
theorem nonUnitalAlgHom_ext' [DistribMulAction R A] {φ₁ φ₂ : R[M] →ₙₐ[R] A}
    (h : φ₁.toMulHom.comp (ofMagma R M) = φ₂.toMulHom.comp (ofMagma R M)) : φ₁ = φ₂ :=
  nonUnitalAlgHom_ext R <| DFunLike.congr_fun h

set_option backward.isDefEq.respectTransparency false in
/-- The functor `M ↦ R[M]`, from the category of magmas to the category of
non-unital, non-associative algebras over `R` is adjoint to the forgetful functor in the other
direction. -/
@[simps apply_apply symm_apply]
noncomputable def liftMagma [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    (Multiplicative M →ₙ* A) ≃ (R[M] →ₙₐ[R] A) where
  toFun f := {
    toAddMonoidHom :=
      (liftAddHom fun x ↦ (smulAddHom R A).flip (f <| .ofAdd x)).comp coeffAddEquiv.toAddMonoidHom
    map_smul' t' a := by simp [Finsupp.smul_sum, sum_smul_index', mul_smul]
    map_mul' a₁ a₂ := by
      simpa [mul_def, sum_sum_index, add_smul, Finsupp.mul_sum, Finsupp.sum_mul,
        smul_mul_smul_comm] using Finsupp.sum_comm ..
  }
  invFun F := F.toMulHom.comp (ofMagma R M)
  left_inv f := by ext; simp
  right_inv F := by ext; simp

end NonUnitalNonAssocAlgebra

/-! ### Algebra structure -/

section lift

variable [CommSemiring R] [AddMonoid M] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- `liftNCRingHom` as an `AlgHom`, for when `f` is an `AlgHom` -/
noncomputable def liftNCAlgHom (f : A →ₐ[R] B) (g : Multiplicative M →* B)
    (h_comm : ∀ x y, Commute (f x) (g y)) :
    A[M] →ₐ[R] B :=
  { liftNCRingHom f g h_comm with
    commutes' := by simp [liftNCRingHom] }

@[simp] lemma coe_liftNCAlgHom (f : A →ₐ[R] B) (g : Multiplicative M →* B) (h_comm) :
    ⇑(liftNCAlgHom f g h_comm) = liftNC f g := rfl

/-- Version of `algHom_ext` where both assumptions are written as equalities of bundled homs. -/
lemma algHom_ext' ⦃φ₁ φ₂ : A[M] →ₐ[R] B⦄
    (single_one_right : (φ₁ : A[M] →* B).comp (of A M) = (φ₂ : A[M] →* B).comp (of A M))
    (single_one_left : φ₁.comp singleZeroAlgHom = φ₂.comp singleZeroAlgHom) : φ₁ = φ₂ :=
  algHom_ext (congr($single_one_right ·)) single_one_left

set_option backward.isDefEq.respectTransparency false in
variable (R M A) in
/-- Any monoid homomorphism `M →* A` can be lifted to an algebra homomorphism
`R[M] →ₐ[R] A`. -/
noncomputable def lift : (Multiplicative M →* A) ≃ (R[M] →ₐ[R] A) where
  toFun F := liftNCAlgHom (Algebra.ofId R A) F fun _ _ => Algebra.commutes _ _
  invFun f := (f : R[M] →* A).comp (of R M)
  left_inv f := by ext; simp
  right_inv F := by ext; simp

theorem lift_apply' (F : Multiplicative M →* A) (f : R[M]) :
    lift R A M F f = f.coeff.sum fun a b => algebraMap R A b * F (.ofAdd a) := rfl

theorem lift_apply (F : Multiplicative M →* A) (f : R[M]) :
    lift R A M F f = f.coeff.sum fun a b => b • F (.ofAdd a) := by
  simp only [lift_apply', Algebra.smul_def]

theorem lift_def (F : Multiplicative M →* A) :
    ⇑(lift R A M F) = liftNC ((algebraMap R A : R →+* A) : R →+ A) F :=
  rfl

@[simp]
theorem lift_symm_apply (F : R[M] →ₐ[R] A) (x : Multiplicative M) :
    (lift R A M).symm F x = F (single x.toAdd 1) :=
  rfl

theorem lift_of (F : Multiplicative M →* A) (x : Multiplicative M) :
    lift R A M F (of R M x) = F x := MonoidAlgebra.lift_of F x

@[simp]
theorem lift_single (F : Multiplicative M →* A) (a b) :
    lift R A M F (single a b) = b • F (Multiplicative.ofAdd a) :=
  MonoidAlgebra.lift_single F (.ofAdd a) b

lemma lift_of' (F : Multiplicative M →* A) (x : M) :
    lift R A M F (of' R M x) = F (Multiplicative.ofAdd x) :=
  lift_of F x

theorem lift_unique' (F : R[M] →ₐ[R] A) :
    F = lift R A M ((F : R[M] →* A).comp (of R M)) :=
  ((lift R A M).apply_symm_apply F).symm

/-- Decomposition of a `R`-algebra homomorphism from `R[M]` by
its values on `F (single a 1)`. -/
theorem lift_unique (F : R[M] →ₐ[R] A) (f : R[M]) :
    F f = f.coeff.sum fun m r => r • F (single m 1) := by
  conv_lhs =>
    rw [lift_unique' F]
    simp [lift_apply]

lemma lift_mapRingHom_algebraMap [CommSemiring S] [Algebra S A] [Algebra R S] [IsScalarTower R S A]
    (f : Multiplicative M →* A) (x : R[M]) :
    lift _ _ _ f (mapRingHom _ (algebraMap R S) x) = lift _ _ _ f x := by
  induction x using induction with
  | zero => simp
  | single_add a b f _ _ ih => simp [ih]

@[deprecated (since := "2026-06-18")]
alias lift_mapRangeRingHom_algebraMap := lift_mapRingHom_algebraMap

variable (R A) in
/-- `AddMonoidAlgebra.domCongr` as an `AddMonoidHom` from `AddAut`. -/
@[simps]
noncomputable def domCongrAut : AddAut M →+ Additive (A[M] ≃ₐ[R] A[M]) where
  toFun f := .ofMul (AddMonoidAlgebra.domCongr R A f)
  map_zero' := by ext; simp [AddAut.zero_def]
  map_add' _ _ := by ext; simp [AddAut.add_def]

end lift

section comapDomAlgAut

variable {G : Type*} [Group G] [AddMonoid M] [DistribMulAction G M] [CommSemiring R]

variable (R M G) in
/-- An action of `G` on `M` by additive automorphisms induces an action of `G` on `R[M]`
by `R`-algebra automorphisms, through the exponents. -/
noncomputable def comapDomAlgAut : G →* R[M] ≃ₐ[R] R[M] :=
  (AddMonoidHom.toMultiplicative (domCongrAut R R (M := M))).comp (DistribMulAction.toAddAut G M)

theorem comapDomAlgAut_apply (g : G) :
    comapDomAlgAut R M G g = domCongr R R (DistribMulAction.toAddEquiv M g) :=
  rfl

/--
The action of `G` on `R[M]` through the exponents, `(g • x).coeff m = x.coeff (g⁻¹ • m)`.

This is not an instance: for `M = R` it would conflict with actions on the coefficients.
-/
@[instance_reducible]
noncomputable def comapMulSemiringAction : MulSemiringAction G R[M] :=
  .compHom _ (comapDomAlgAut R M G)

attribute [local instance] comapMulSemiringAction

theorem comapSMul_def (g : G) (x : R[M]) : g • x = comapDomAlgAut R M G g x :=
  rfl

@[simp]
theorem coeff_comapSMul (g : G) (x : R[M]) (m : M) : (g • x).coeff m = x.coeff (g⁻¹ • m) := by
  simp [comapSMul_def, comapDomAlgAut_apply]

@[simp]
theorem comapSMul_single (g : G) (m : M) (r : R) : g • single m r = single (g • m) r := by
  simp [comapSMul_def, comapDomAlgAut_apply]

theorem comapSMulCommClass : SMulCommClass G R R[M] where
  smul_comm g r x := by simp [comapSMul_def]

end comapDomAlgAut

variable [CommSemiring R] [AddMonoid M] [Semiring A] [Algebra R A]

variable (R M) in
/-- `AddMonoidAlgebra.mapAlgEquiv` as an `AddMonoidHom` from `R ≃ₐ[k] R`. -/
@[simps]
noncomputable def mapAlgAut : (A ≃ₐ[R] A) →* A[M] ≃ₐ[R] A[M] where
  toFun f := mapAlgEquiv _ _ f
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

end AddMonoidAlgebra

variable [CommSemiring R] [Semiring A] [Algebra R A]

namespace AddMonoidAlgebra
variable [AddMonoid M]

variable (R A M) in
/-- The algebra equivalence between `AddMonoidAlgebra` and `MonoidAlgebra` in terms of
`Multiplicative`. -/
@[simps!]
noncomputable def toMultiplicativeAlgEquiv :
    AddMonoidAlgebra A M ≃ₐ[R] MonoidAlgebra A (Multiplicative M) where
  toRingEquiv := toMultiplicative A M
  map_smul' _ r := by ext; simp

@[simp]
lemma toMultiplicativeAlgEquiv_single (m : M) (a : A) :
    toMultiplicativeAlgEquiv R A M (single m a) = .single (.ofAdd m) a := by ext; simp

end AddMonoidAlgebra

namespace MonoidAlgebra
variable [Monoid M]

variable (R A M) in
/-- The algebra equivalence between `MonoidAlgebra` and `AddMonoidAlgebra` in terms of
`Additive`. -/
@[simps!]
noncomputable def toAdditiveAlgEquiv : MonoidAlgebra A M ≃ₐ[R] AddMonoidAlgebra A (Additive M) :=
  .ofCommutes (toAdditive A M) fun r ↦ by simp [toAdditive]

@[simp]
lemma toAdditiveAlgEquiv_single (m : M) (a : A) :
    toAdditiveAlgEquiv R A M (single m a) = .single (.ofMul m) a := by ext; simp

end MonoidAlgebra
