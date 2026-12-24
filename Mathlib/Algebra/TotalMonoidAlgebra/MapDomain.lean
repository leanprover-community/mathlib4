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

open Finset Function Filter

namespace TotalMonoidAlgebra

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

@[to_additive]
lemma map_injective {f : R →+ S} (hf : Injective f) : Injective (map (M := M) f) := by
  intro x y h
  ext m
  exact hf (congrArg (coeff · m) h)

@[to_additive]
lemma map_inj {p q} {f : R →+ S} (hf : Injective f) :
    map (M := M) f p = map f q ↔ p = q := (map_injective hf).eq_iff

@[to_additive]
lemma map_injective_iff [Nonempty M] (f : R →+ S) :
    Injective (map (M := M) f) ↔ Injective f := by
  refine ⟨fun h ↦ ?_, map_injective⟩
  rw [← injective_comp_left_iff (α := M)]
  exact coeff_injective.comp (h.comp ofCoeff_injective)

@[to_additive]
lemma map_eq_zero_iff {f : R →+ S} (hf : Injective f) (x : R⟦M⟧) :
    map f x = 0 ↔ x = 0 := by
  rw [← TotalMonoidAlgebra.map_zero f, map_inj hf]

/-- `TotalMonoidAlgebra.map` of a surjective function is surjective. -/
@[to_additive /-- `TotalAddMonoidAlgebra.map` of an surjective function is surjective. -/]
lemma map_surjective {f : R →+ S} (he : Surjective f) : Surjective (map (M := M) f) := by
  rw [← Set.range_eq_univ, range_map]
  ext y
  simp only [Set.mem_range, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro m
  exact he (y.coeff m)

@[to_additive]
lemma map_surjective_iff [Nonempty M] (f : R →+ S) :
    Surjective (map (M := M) f) ↔ Surjective f := by
  refine ⟨fun h ↦ ?_, map_surjective⟩
  rw [← surjective_comp_left_iff (α := M)]
  exact coeffEquiv.surjective.comp (h.comp coeffEquiv.symm.surjective)

/-- `TotalMonoidAlgebra.map` of a surjective function is surjective. -/
@[to_additive /-- `TotalAddMonoidAlgebra.map` of an surjective function is surjective. -/]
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
their total additive monoid algebras. -/]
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
/-- Equivalent monoids have additively isomorphic total monoid algebras.

`TotalMonoidAlgebra.mapDomain` as an `AddEquiv`. -/
@[to_additive (dont_translate := R)
/-- Equivalent additive monoids have additively isomorphic total additive monoid algebras.

`TotalAddMonoidAlgebra.mapDomain` as an `AddEquiv`. -/]
def mapDomainAddEquiv (e : M ≃ N) : R⟦M⟧ ≃+ R⟦N⟧ where
  toFun x := x.mapDomain e
  invFun x := x.mapDomain e.symm
  left_inv x := by ext; simp [← TendstoCofinite.mapDomain_comp]
  right_inv x := by ext; simp [← TendstoCofinite.mapDomain_comp]
  map_add' := mapDomain_add e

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

`TotalMonoidAlgebra.map` as an `AddEquiv`. -/
@[to_additive (dont_translate := R S)
/-- Additively isomorphic rings have additively isomorphic additive total monoid algebras.

`TotalAddMonoidAlgebra.map` as an `AddEquiv`. -/]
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

variable (M) in
/-- The ring homomorphism of total monoid algebras induced by a homomorphism of the base rings. -/
@[to_additive (dont_translate := R S)
/-- The ring homomorphism of total additive monoid algebras induced by
a homomorphism of the base rings. -/]
noncomputable def mapRingHom (f : R →+* S) : R⟦M⟧ →+* S⟦M⟧ where
  toFun := .map f
  map_zero' := TotalMonoidAlgebra.map_zero _
  map_add' := TotalMonoidAlgebra.map_add _
  map_one' := TotalMonoidAlgebra.map_one _
  map_mul' := TotalMonoidAlgebra.map_mul _

@[to_additive]
lemma coe_mapRingHom (f : R →+* S) : ⇑(mapRingHom M f) = map f := rfl

@[to_additive (attr := simp)]
lemma coeff_mapRingHom (f : R →+* S) (x : R⟦M⟧) (m : M) :
    (mapRingHom M f x).coeff m = f (x.coeff m) := by simp [mapRingHom]

@[to_additive (attr := simp)]
lemma mapRingHom_single (f : R →+* S) (a : M) (b : R) :
    mapRingHom M f (single a b) = single a (f b) := by simp [mapRingHom]

@[to_additive (dont_translate := R) (attr := simp)]
lemma mapRingHom_id : mapRingHom M (.id R) = .id R⟦M⟧ := by ext; simp

@[to_additive (dont_translate := R S T) (attr := simp)]
lemma mapRingHom_comp (f : S →+* T) (g : R →+* S) :
    mapRingHom M (f.comp g) = (mapRingHom M f).comp (mapRingHom M g) := by
  ext; simp

@[to_additive (dont_translate := R S)]
lemma mapRingHom_comp_mapDomainRingHom (f : R →+* S) (g : M →* N) [TendstoCofinite g] :
    (mapRingHom N f).comp (mapDomainRingHom R g) =
      (mapDomainRingHom S g).comp (mapRingHom M f) := by
  ext; simp [TendstoCofinite.mapDomain_apply]

variable (R) in
/-- Isomorphic monoids have isomorphic total monoid algebras. -/
@[to_additive (dont_translate := R)
/-- Isomorphic monoids have isomorphic total additive monoid algebras. -/]
def mapDomainRingEquiv (e : M ≃* N) : R⟦M⟧ ≃+* R⟦N⟧ :=
  letI : TendstoCofinite e := ⟨e.injective.tendsto_cofinite⟩
  letI : TendstoCofinite e.symm := ⟨e.symm.injective.tendsto_cofinite⟩
  .ofRingHom (mapDomainRingHom R e) (mapDomainRingHom R e.symm)
    (by simp [← mapDomainRingHom_comp]) (by simp [← mapDomainRingHom_comp])

@[to_additive (attr := simp)]
lemma coeff_mapDomainRingEquiv (e : M ≃* N) (x : R⟦M⟧) :
    (mapDomainRingEquiv R e x).coeff = x.coeff ∘ ⇑e.symm := coeff_mapDomainAddEquiv ..

@[to_additive (attr := simp)]
lemma mapDomainRingEquiv_single (e : M ≃* N) (r : R) (m : M) :
    mapDomainRingEquiv R e (single m r) = single (e m) r := by simp [mapDomainRingEquiv]

@[to_additive]
lemma toRingHom_mapDomainRingEquiv (e : M ≃* N) :
    letI : TendstoCofinite e := tendstoCofinite_of_injective (MulEquiv.injective e)
    (mapDomainRingEquiv R e).toRingHom = mapDomainRingHom R e := rfl

@[to_additive (attr := simp)]
lemma symm_mapDomainRingEquiv (e : M ≃* N) :
    (mapDomainRingEquiv R e).symm = mapDomainRingEquiv R e.symm := rfl

@[to_additive (attr := simp)]
lemma mapDomainRingEquiv_trans (e₁ : M ≃* N) (e₂ : N ≃* O) :
    mapDomainRingEquiv R (e₁.trans e₂) =
      (mapDomainRingEquiv R e₁).trans (mapDomainRingEquiv R e₂) := by ext; simp

variable (M) in
/-- Isomorphic rings have isomorphic total monoid algebras. -/
@[to_additive (dont_translate := R S)
/-- Isomorphic rings have isomorphic total additive monoid algebras. -/]
def mapRingEquiv (e : R ≃+* S) : R⟦M⟧ ≃+* S⟦M⟧ :=
  .ofRingHom (mapRingHom M e.toRingHom) (mapRingHom M e.symm.toRingHom)
    (by simp [← mapRingHom_comp]) (by simp [← mapRingHom_comp])

@[to_additive (attr := simp)]
lemma coeff_mapRingEquiv (e : R ≃+* S) (x : R⟦M⟧) (m : M) :
    (mapRingEquiv M e x).coeff m = e (x.coeff m) := by simp [mapRingEquiv]

@[to_additive (attr := simp)]
lemma mapRingEquiv_single (e : R ≃+* S) (r : R) (m : M) :
    mapRingEquiv M e (single m r) = single m (e r) := by simp [mapRingEquiv]

@[to_additive]
lemma toRingHom_mapRingEquiv (e : R ≃+* S) :
    (mapRingEquiv M e).toRingHom = mapRingHom M e.toRingHom := rfl

@[to_additive (attr := simp)]
lemma symm_mapRingEquiv (e : R ≃+* S) :
    (mapRingEquiv M e).symm = mapRingEquiv M e.symm := rfl

@[to_additive (attr := simp)]
lemma mapRingEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    mapRingEquiv M (e₁.trans e₂) =
      (mapRingEquiv M e₁).trans (mapRingEquiv M e₂) := by ext; simp

/-- Nested total monoid algebras can be taken in an arbitrary order. -/
@[to_additive (dont_translate := R)
/-- Nested total additive monoid algebras can be taken in an arbitrary order. -/]
def commRingEquiv : R⟦M⟧⟦N⟧ ≃+* R⟦N⟧⟦M⟧ :=
  curryRingEquiv.symm.trans <| .trans (mapDomainRingEquiv _ <| .prodComm ..) curryRingEquiv

@[to_additive (attr := simp)]
lemma symm_commRingEquiv : (commRingEquiv : R⟦M⟧⟦N⟧ ≃+* R⟦N⟧⟦M⟧).symm = commRingEquiv := rfl

@[to_additive (attr := simp)]
lemma commRingEquiv_single_single (m : M) (n : N) (r : R) :
    commRingEquiv (single m <| single n r) = single n (single m r) := by simp [commRingEquiv]

@[to_additive (dont_translate := R) (attr := simp)]
lemma commRingEquiv_single_one (m : M) :
    commRingEquiv (single m (1 : R⟦N⟧)) = single 1 (single m 1) := commRingEquiv_single_single ..

-- We want this to have higher priority than `commRingEquiv_single_single`
@[to_additive (dont_translate := R) (attr := simp high)]
lemma commRingEquiv_single_one_single (m : M) :
    commRingEquiv (single 1 <| single m 1) = (single m (1 : R⟦N⟧)) := commRingEquiv_single_single ..

end Semiring

section Ring
variable [Ring R] [Ring S]

@[to_additive]
protected lemma map_neg (f : R →+ S) (x : R⟦M⟧) : map f (-x) = -map f x := by ext; simp

@[to_additive]
protected lemma map_sub (f : R →+ S) (x y : R⟦M⟧) : map f (x - y) = map f x - map f y := by
  ext; simp

end Ring

end TotalMonoidAlgebra

/-!
# Conversions between `TotalAddMonoidAlgebra` and `TotalMonoidAlgebra`
-/

namespace TotalAddMonoidAlgebra

variable [Semiring R] [Add M] [HasAntidiagonal M]

variable (R M) in
/-- The equivalence between `TotalAddMonoidAlgebra` and `TotalMonoidAlgebra` in terms of
`Multiplicative`. -/
@[simps]
def toMultiplicative : TotalAddMonoidAlgebra R M ≃+* TotalMonoidAlgebra R (Multiplicative M) where
  toFun x := .ofCoeff <| x.coeff.comp Multiplicative.toAdd
  invFun x := .ofCoeff <| x.coeff.comp Multiplicative.ofAdd
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := by
    ext
    simp [coeff_mul, TotalMonoidAlgebra.coeff_mul, mulAntidiagonal]
    rfl

@[simp]
lemma toMultiplicative_single [DecidableEq M] (m : M) (r : R) :
    toMultiplicative R M (single m r) = .single (.ofAdd m) r := by
  ext; simp [toMultiplicative, Pi.single_apply]
  rfl

end TotalAddMonoidAlgebra

namespace TotalMonoidAlgebra

variable [Semiring R] [Mul M] [HasMulAntidiagonal M]

variable (R M) in
/-- The equivalence between `TotalMonoidAlgebra` and `TotalAddMonoidAlgebra`
in terms of `Additive`. -/
@[simps]
def toAdditive : TotalMonoidAlgebra R M ≃+* TotalAddMonoidAlgebra R (Additive M) where
  toFun x := .ofCoeff <| x.coeff.comp Additive.toMul
  invFun x := .ofCoeff <| x.coeff.comp Additive.ofMul
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := by
    ext
    simp [coeff_mul, TotalAddMonoidAlgebra.coeff_mul, antidiagonal]
    rfl

@[simp]
lemma toAdditive_single [DecidableEq M] (m : M) (r : R) :
    toAdditive R M (single m r) = .single (.ofMul m) r := by
  ext; simp [toAdditive, Pi.single_apply]
  rfl

end TotalMonoidAlgebra
