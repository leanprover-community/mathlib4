/-
Copyright (c) 2026 Bingyu Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bingyu Xia
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.TotalMonoidAlgebra.Defs
public import Mathlib.Order.Filter.TendstoCofinite
public import Mathlib.Tactic.Continuity

/-!
# Maps of total monoid algebras

This file defines maps of total monoid algebras along both the ring and monoid arguments.
-/

@[expose] public noncomputable section

variable {ι F R S T M N O : Type*}

namespace TotalMonoidAlgebra

open Function Filter

section Semiring
variable [Semiring R] [Semiring S] [Semiring T]
variable (f : M → N) [TendstoCofinite f] {m : M} {r : R}

/-- Given a function `f : M → N` between magmas, return the corresponding map `R⟦M⟧ → R⟦N⟧` obtained
by summing the coefficients along each fiber of `f`. -/
@[to_additive (attr := simps -fullyApplied)
/-- Given a function `f : M → N` between additive types, return the corresponding map `R⟦M⟧ → R⟦N⟧`
obtained by summing the coefficients along each fiber of `f`. -/]
def mapDomain (x : R⟦M⟧) : R⟦N⟧ :=
  .ofCoeff (TendstoCofinite.mapDomain f x.coeff)

@[to_additive (attr := simp)]
lemma mapDomain_zero : mapDomain f (0 : R⟦M⟧) = 0 := by ext; simp

@[to_additive]
lemma mapDomain_add (x y : R⟦M⟧) : mapDomain f (x + y) = mapDomain f x + mapDomain f y := by
  ext; simp [TendstoCofinite.mapDomain_add]

@[to_additive (attr := simp)]
lemma mapDomain_single [DecidableEq M] [DecidableEq N] :
    mapDomain f (single m r) = single (f m) r := by ext; simp

@[to_additive]
lemma mapDomain_injective (hf : Injective f) : Injective (mapDomain (R := R) f) :=
  ofCoeff_injective.comp <| (TendstoCofinite.mapDomain_injective hf).comp coeff_injective

@[to_additive (dont_translate := R) (attr := simp) mapDomain_one]
theorem mapDomain_one [One M] [One N] [DecidableEq M] [DecidableEq N]
    {F : Type*} [FunLike F M N] [OneHomClass F M N] (f : F) [TendstoCofinite f] :
    mapDomain f (1 : R⟦M⟧) = (1 : R⟦N⟧) := by
  simp [one_def]

/-- Given a map `f : R →+ S`, return the corresponding map `R⟦M⟧ → S⟦M⟧` obtained by mapping
each coefficient along `f`. -/
@[to_additive
/-- Given a map `f : R →+ S`, return the corresponding map `R⟦M⟧ → S⟦M⟧` obtained by mapping
each coefficient along `f`. -/]
def map (f : R →+ S) (x : R⟦M⟧) : S⟦M⟧ := .ofCoeff ((⇑f).comp x.coeff)

@[to_additive (attr := simp)]
lemma coeff_map (f : R →+ S) (x : R⟦M⟧) : (map f x).coeff = (⇑f).comp x.coeff := rfl

/-- This isn't marked as simp to avoid looping with unfolding `coeff`. -/
@[to_additive /-- This isn't marked as simp to avoid looping with unfolding `coeff`. -/]
lemma ofCoeff_comp (f : R →+ S) (x : M → R) : ofCoeff ((⇑f).comp x) = map f (ofCoeff x) := rfl

@[to_additive (attr := simp)]
protected lemma map_zero (f : R →+ S) : map f (0 : R⟦M⟧) = 0 := by ext; simp

@[to_additive]
protected lemma map_add (f : R →+ S) (x y : R⟦M⟧) : map f (x + y) = map f x + map f y := by
  ext; simp

@[to_additive]
protected lemma map_sum (f : R →+ S) (s : Finset ι) (x : ι → R⟦M⟧) :
    map f (∑ i ∈ s, x i) = ∑ i ∈ s, map f (x i) := by ext; simp

@[to_additive (attr := simp)]
lemma map_single [DecidableEq M] (f : R →+ S) (r : R) (m : M) :
    map f (single m r) = single m (f r) := by ext; simp [Pi.single_apply]; grind

@[to_additive (attr := simp)]
lemma map_id (x : R⟦M⟧) : map (.id R) x = x := by ext; simp

@[to_additive (attr := simp)]
lemma map_map (f : S →+ T) (g : R →+ S) (x : R⟦M⟧) : map f (map g x) = map (f.comp g) x := by
  ext; simp

@[to_additive]
lemma range_map (f : R →+ S) :
    Set.range (map (M := M) f) = {x | ∀ i, x.coeff i ∈ Set.range f} := by
  ext y; constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x.coeff i, rfl⟩
  · intro hy
    choose x hx using hy
    refine ⟨ofCoeff x, ?_⟩
    ext i; exact hx i

/-- `MonoidAlgebra.map` of a surjective function is surjective. -/
@[to_additive /-- `AddMonoidAlgebra.map` of an surjective function is surjective. -/]
lemma map_surjective (f : R →+ S) (he : Surjective f) : Surjective (map (M := M) f) := by
  rw [← Set.range_eq_univ, range_map]
  ext y
  simp only [Set.mem_range, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro m
  exact he (y.coeff m)

@[to_additive (attr := simp) (dont_translate := R S) map_one]
protected lemma map_one [DecidableEq M] [One M] (f : R →+* S) :
    map f (1 : R⟦M⟧) = (1 : S⟦M⟧) := by ext; simp [one_def]

/-- Pullback the coefficients of an element of `R⟦N⟧` under a map `f : M → N`.

Coefficients not in the range of `f` are dropped. -/
@[to_additive
/-- Pullback the coefficients of an element of `R⟦N⟧` under a map `f : M → N`.

Coefficients not in the range of `f` are dropped. -/]
def comapDomain (x : R⟦N⟧) : R⟦M⟧ := .ofCoeff (x.coeff.comp f)

@[to_additive (attr := simp)]
lemma coeff_comapDomain (f : M → N) (x : R⟦N⟧) : (comapDomain f x).coeff = x.coeff.comp f := rfl

@[to_additive (attr := simp)]
lemma comapDomain_zero (f : M → N) : comapDomain f (0 : R⟦N⟧) = 0 := by ext; simp

@[to_additive (attr := simp)]
lemma comapDomain_add (f : M → N) (x y : R⟦N⟧) :
    comapDomain f (x + y) = comapDomain f x + comapDomain f y := by ext; simp

@[to_additive (attr := simp)]
lemma comapDomain_single_of_notMem_range (f : M → N) {r : R} {n : N} (hn : n ∉ Set.range f)
    [DecidableEq N] : comapDomain f (single n r) = 0 := by ext; simp_all

@[to_additive (attr := simp)]
lemma comapDomain_single_map {f : M → N} (m : M) (r : R) [DecidableEq M] [DecidableEq N]
    (hf : Injective f) : comapDomain f (single (f m) r) = single m r := by
  ext; simp [Pi.single_apply, hf.eq_iff]

@[to_additive]
lemma mapDomain_comapDomain {e : M ↪ N} {x : R⟦N⟧} (hx : x.coeff.support ⊆ Set.range e) :
    mapDomain e (comapDomain e x) = x :=
  coeff_injective (TendstoCofinite.mapDomain_embedding_comp_self e hx)

/-- `comapDomain` as an `AddMonoidHom`. -/
@[to_additive (attr := simps) comapDomainAddMonoidHom /-- `comapDomain` as an `AddMonoidHom`. -/]
def comapDomainAddMonoidHom (f : M → N) : R⟦N⟧ →+ R⟦M⟧ where
  toFun := comapDomain f
  map_zero' := by simp
  map_add' := by simp

section Mul
variable [Mul M] [HasMulAntidiagonal M] [Mul N] [HasMulAntidiagonal N]
variable [Mul O] [HasMulAntidiagonal O]
variable [FunLike F M N] [MulHomClass F M N]

@[to_additive (dont_translate := R) mapDomain_mul]
lemma mapDomain_mul (f : F) [TendstoCofinite f] (x y : R⟦M⟧) :
    mapDomain f (x * y) = mapDomain f x * mapDomain f y := by
  ext n
  simp only [coeff_mapDomain, TendstoCofinite.mapDomain, coeff_mul]
  simp_rw [sum_mul_sum, ← sum_product', sum_sigma']
  refine sum_bij (fun p _ ↦ ⟨(f p.2.1, f p.2.2), p.2⟩) ?_ ?_ ?_ ?_
  all_goals intros; simp_all [Sigma.ext_iff]
  grind

variable (R) in
/-- If `f : G → H` is a multiplicative homomorphism between two monoids with finite fibers,
then `TotalMonoidAlgebra.mapDomain f` is a ring homomorphism between their total monoid algebras. -/
@[to_additive (attr := simps) /--
If `f : G → H` is a multiplicative homomorphism between two additive monoids with finite fibers,
then `TotalAddMonoidAlgebra.mapDomain f` is a ring homomorphism between
their additive monoid algebras. -/]
def mapDomainNonUnitalRingHom (f : M →ₙ* N) [TendstoCofinite f] : R⟦M⟧ →ₙ+* R⟦N⟧ where
  toFun := mapDomain f
  map_zero' := mapDomain_zero f
  map_add' := mapDomain_add f
  map_mul' := mapDomain_mul f

@[to_additive (dont_translate := R) (attr := simp)]
lemma mapDomainNonUnitalRingHom_id :
    letI : TendstoCofinite (MulHom.id M) := by simpa using TendstoCofinite.id
    mapDomainNonUnitalRingHom R (.id M) = .id R⟦M⟧ := by ext; simp

@[to_additive (dont_translate := R) (attr := simp)]
lemma mapDomainNonUnitalRingHom_comp (f : N →ₙ* O) (g : M →ₙ* N)
    [TendstoCofinite f] [TendstoCofinite g] :
    letI : TendstoCofinite (f.comp g) := by simpa using TendstoCofinite.comp ..
    mapDomainNonUnitalRingHom R (f.comp g) =
      (mapDomainNonUnitalRingHom R f).comp (mapDomainNonUnitalRingHom R g) := by
  ext; simp

variable (R) in
/-- Equivalent monoids have additively isomorphic monoid algebras.

`MonoidAlgebra.mapDomain` as an `AddEquiv`. -/
@[to_additive (dont_translate := R)
/-- Equivalent additive monoids have additively isomorphic additive monoid algebras.

`AddMonoidAlgebra.mapDomain` as an `AddEquiv`. -/]
def mapDomainAddEquiv (e : M ≃ N) : R⟦M⟧ ≃+ R⟦N⟧ where
  toFun x := x.mapDomain e
  invFun x := x.mapDomain e.symm
  left_inv x := by ext; simp [← TendstoCofinite.mapDomain_comp]
  right_inv x := by ext; simp [← TendstoCofinite.mapDomain_comp]
  map_add' x y := by ext; simp

@[to_additive (attr := simp)]
lemma coeff_mapDomainAddEquiv (e : M ≃ N) (x : R⟦M⟧) :
    (mapDomainAddEquiv R e x).coeff = x.coeff.comp e.symm := by
  ext; simp [mapDomainAddEquiv, TendstoCofinite.mapDomain_equiv_apply]

@[to_additive (attr := simp)]
lemma mapDomainAddEquiv_single [DecidableEq M] [DecidableEq N] (e : M ≃ N) (r : R) (m : M) :
    mapDomainAddEquiv R e (single m r) = single (e m) r := by simp [mapDomainAddEquiv]

@[to_additive (attr := simp)]
lemma symm_mapDomainAddEquiv (e : M ≃ N) :
    (mapDomainAddEquiv R e).symm = mapDomainAddEquiv R e.symm := rfl

@[to_additive (attr := simp)]
lemma mapDomainAddEquiv_trans (e₁ : M ≃ N) (e₂ : N ≃ O) :
    mapDomainAddEquiv R (e₁.trans e₂) =
      (mapDomainAddEquiv R e₁).trans (mapDomainAddEquiv R e₂) := by ext; simp

variable (M) in
/-- Additively isomorphic rings have additively isomorphic total monoid algebras.

`MonoidAlgebra.map` as an `AddEquiv`. -/
@[to_additive (dont_translate := R S)
/-- Additively isomorphic rings have additively isomorphic additive total monoid algebras.

`AddMonoidAlgebra.map` as an `AddEquiv`. -/]
def mapAddEquiv (e : R ≃+ S) : R⟦M⟧ ≃+ S⟦M⟧ where
  toFun := .map e
  invFun := .map e.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' := TotalMonoidAlgebra.map_add _

@[to_additive (attr := simp)]
lemma coeff_mapAddEquiv (e : R ≃+ S) (x : R⟦M⟧) (m : M) :
    (mapAddEquiv M e x).coeff m = e (x.coeff m) := by simp [mapAddEquiv]

@[to_additive (attr := simp)]
lemma mapAddEquiv_single [DecidableEq M] (e : R ≃+ S) (r : R) (m : M) :
    mapAddEquiv M e (single m r) = single m (e r) := by simp [mapAddEquiv]

@[to_additive (attr := simp)]
lemma symm_mapAddEquiv (e : R ≃+ S) :
    (mapAddEquiv M e).symm = mapAddEquiv M e.symm := rfl

@[to_additive (attr := simp)]
lemma mapAddEquiv_trans (e₁ : R ≃+ S) (e₂ : S ≃+ T) :
    mapAddEquiv M (e₁.trans e₂) = (mapAddEquiv M e₁).trans (mapAddEquiv M e₂) := by
  ext; simp

@[to_additive (attr := simp) (dont_translate := R S) map_mul]
protected lemma map_mul (f : R →+* S) (x y : R⟦M⟧) :
    map (f : R →+ S) (x * y) = map f x * map f y := by ext; simp [mul_def]

end Mul

variable [Monoid M] [Monoid N] [Monoid O]
variable [DecidableEq M] [DecidableEq N] [DecidableEq O]
variable [HasMulAntidiagonal M] [HasMulAntidiagonal N] [HasMulAntidiagonal O]

variable (R) in
/-- If `f : G → H` is a multiplicative homomorphism between two monoids, then
`TotalMonoidAlgebra.mapDomain f` is a ring homomorphism between their total monoid algebras. -/
@[to_additive (attr := simps) /--
If `f : G → H` is a multiplicative homomorphism between two additive monoids, then
`TotalAddMonoidAlgebra.mapDomain f` is a ring homomorphism between
their total additive monoid algebras. -/]
def mapDomainRingHom (f : M →* N) [TendstoCofinite f] : R⟦M⟧ →+* R⟦N⟧ where
  toFun := mapDomain f
  map_zero' := mapDomain_zero _
  map_add' := mapDomain_add _
  map_one' := mapDomain_one f
  map_mul' := mapDomain_mul f

@[to_additive (dont_translate := R) (attr := simp)]
lemma mapDomainRingHom_id :
    letI : TendstoCofinite (MonoidHom.id M) := by simpa using TendstoCofinite.id
    mapDomainRingHom R (.id M) = .id R⟦M⟧ := by ext; simp

@[to_additive (dont_translate := R) (attr := simp)]
lemma mapDomainRingHom_comp (f : N →* O) (g : M →* N)
    [TendstoCofinite f] [TendstoCofinite g] :
    letI : TendstoCofinite (f.comp g) := by simpa using TendstoCofinite.comp ..
    mapDomainRingHom R (f.comp g) = (mapDomainRingHom R f).comp (mapDomainRingHom R g) := by
  ext; simp

-- line 297

end Semiring

end TotalMonoidAlgebra

-------------------------------------

-- Mathlib\Algebra\TotalMonoidAlgebra\Basic.lean

/- chore: Mathlib\Algebra\MonoidAlgebra\Basic.lean

line 94: use `rfl`

line 135 141: use [Subsingleton M]

line 148: add `additive`

line 153 : remove `algebraMap` `Algebra.algebraMap` `singleAddHom` `curryAddEquiv`

-/

/-!
# Algebra structure on total monoid algebras

-/

namespace TotalMonoidAlgebra

section Algebra

variable {R A M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
variable [DecidableEq M] [Monoid M] [HasMulAntidiagonal M]
variable [DecidableEq N] [Monoid N] [HasMulAntidiagonal N]

/-- The instance `Algebra R A⟦M⟧` whenever we have `Algebra R A`.

In particular this provides the instance `Algebra R R⟦M⟧`. -/
@[to_additive (dont_translate := R A)
/-- The instance `Algebra R A⟦M⟧` whenever we have `Algebra R A`.

In particular this provides the instance `Algebra R R⟦M⟧`. -/]
instance algebra : Algebra R A⟦M⟧ where
  algebraMap := singleOneRingHom.comp (algebraMap R A)
  smul_def' r a := by ext; simp [coeff_single_one_mul, Algebra.smul_def]
  commutes' r f := by ext; simp [coeff_single_one_mul, coeff_mul_single_one, Algebra.commutes]

/-- The coefficient algebra embedded as constant monomials. -/
@[to_additive (dont_translate := R A) (attr := simps! apply)
/-- The coefficient algebra embedded as constant monomials. -/]
def singleOneAlgHom : A →ₐ[R] A⟦M⟧ where
  __ := singleOneRingHom
  commutes' _ := rfl

@[to_additive (attr := simp)]
lemma coe_algebraMap : ⇑(algebraMap R A⟦M⟧) = single 1 ∘ algebraMap R A := rfl

lemma single_eq_algebraMap_mul_of (m : M) (r : R) :
    single m r = algebraMap R R⟦M⟧ r * of R M m := by simp

theorem single_algebraMap_eq_algebraMap_mul_of (m : M) (r : R) :
    single m (algebraMap R A r) = algebraMap R A⟦M⟧ r * of A M m := by simp

@[to_additive]
instance isLocalHom_singleOneAlgHom : IsLocalHom (singleOneAlgHom : A →ₐ[R] A⟦M⟧) where
  map_nonunit := isLocalHom_singleOneRingHom.map_nonunit

@[to_additive (dont_translate := R)]
instance isLocalHom_algebraMap [IsLocalHom (algebraMap R A)] :
    IsLocalHom (algebraMap R A⟦M⟧) where
  map_nonunit _ hx := .of_map _ _ <| isLocalHom_singleOneAlgHom (R := R).map_nonunit _ hx

variable (R M) in
/-- The trivial total monoid algebra is the base ring. -/
@[to_additive (dont_translate := R A)
/-- The trivial total additive monoid algebra is the base ring. -/]
def uniqueAlgEquiv [Subsingleton M] : A⟦M⟧ ≃ₐ[R] A where
  toRingEquiv := uniqueRingEquiv _
  map_smul' _ _ := by simp

set_option backward.isDefEq.respectTransparency.types false in
variable (R M) in
@[to_additive (dont_translate := A) (attr := simp)]
lemma uniqueAlgEquiv_symm_apply [Subsingleton M] (a : A) :
    (uniqueAlgEquiv R M).symm a = single 1 a := by ext; simp [uniqueAlgEquiv, Pi.single_apply]

-- We want this lemma to fire before `uniqueAlgEquiv_symm_apply`.
@[to_additive (dont_translate := A) (attr := simp↓ high)]
lemma coeff_uniqueAlgEquiv_symm [Subsingleton M] (a : A) (m : M) :
    ((uniqueAlgEquiv R M).symm a).coeff m = a := by simp [Subsingleton.elim m 1]

variable (R M) in
@[to_additive (attr := simp)]
lemma toRingEquiv_uniqueAlgEquiv [Subsingleton M] :
    RingEquiv.ofClass (uniqueAlgEquiv R (A := A) M) =
      uniqueRingEquiv (R := A) M := rfl

variable (R M) in
@[to_additive (attr := simp)]
lemma toRingEquiv_symm_uniqueAlgEquiv [Subsingleton M] :
    RingEquiv.ofClass (uniqueAlgEquiv R (A := A) M).symm =
      (uniqueRingEquiv (R := A) M).symm := rfl

variable (R) in
/-- A product total monoid algebra is a nested total monoid algebra. -/
@[to_additive (dont_translate := R A)
/-- A product total additive monoid algebra is a nested total additive monoid algebra. -/]
def curryAlgEquiv : A⟦M × N⟧ ≃ₐ[R] A⟦N⟧⟦M⟧ where
  toRingEquiv := curryRingEquiv
  map_smul' _ _ := by ext; simp [curryRingEquiv, curryAddEquiv]

@[to_additive (attr := simp)]
lemma curryAlgEquiv_single (m : M) (n : N) (a : A) :
    curryAlgEquiv R (single (m, n) a) = single m (single n a) := by simp [curryAlgEquiv]

set_option backward.isDefEq.respectTransparency.types false in
@[to_additive (attr := simp)]
lemma curryAlgEquiv_symm_single (m : M) (n : N) (a : A) :
    (curryAlgEquiv R).symm (single m <| single n a) = single (m, n) a := by
  simp [curryAlgEquiv]

end Algebra

end TotalMonoidAlgebra
