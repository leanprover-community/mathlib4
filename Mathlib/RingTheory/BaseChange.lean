/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Chosen base changes of modules

This file introduces a typeclass `Module.BaseChange A M B M'` that chooses a model `M'` of the
base change `B ⊗[A] M`, i.e. an `A`-linear map `ι A B : M →ₗ[A] M'` with `IsBaseChange B (ι A B)`.

Unlike `B ⊗[A] M`, the module `M'` can be chosen with good definitional properties (for
instance `ℂ` as the base change of `ℚ`), and one module `M'` can be a base change of several
`A`-forms `M`. Everything below is derived from the structure map `ι A B`.

## Main definitions

* `Module.BaseChange A M B M'` : the typeclass, with structure map `Module.BaseChange.ι A B`.
  Its field `toLinearMap` is not meant to be used directly.
* `Module.BaseChange.submodule B U` : the base change `B • U ⊆ M'` of a submodule `U ≤ M`, the
  `B`-span of its image.
* `Module.BaseChange.map B f` : the base change `M' →ₗ[B] N'` of an `A`-linear map `f : M → N`.
* `Module.BaseChange.semilinearMap A M σ hσ` : the base change `M' →ₛₗ[σ] M'` of a ring
  endomorphism `σ` of `B` fixing `A`; for instance complex conjugation.

## Instances

* `Module.BaseChange.tensorProduct` : the base change `B ⊗[A] M`.
* `Module.BaseChange.prod` : the base change of a product is the product of the base changes.
-/

public section

open scoped TensorProduct

namespace Module

/-- `M'` is a chosen model of the base change `B ⊗[A] M`: there is an `A`-linear map
`M →ₗ[A] M'` exhibiting `M'` as the base change of `M` along `A → B`. -/
class BaseChange (A M B M' : Type*)
    [CommSemiring A] [CommSemiring B] [Algebra A B]
    [AddCommMonoid M] [Module A M]
    [AddCommMonoid M'] [Module A M'] [Module B M'] [IsScalarTower A B M'] where
  /-- The structure map. Use `Module.BaseChange.ι` instead. -/
  toLinearMap : M →ₗ[A] M'
  /-- The structure map exhibits `M'` as the base change of `M`. Use
  `Module.BaseChange.isBaseChange` instead. -/
  isBaseChange' : IsBaseChange B toLinearMap

namespace BaseChange

section Basic

variable {A M B M' : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A M'] [Module B M']
  [IsScalarTower A B M']

variable (A B) in
/-- The structure map `ι A B : M →ₗ[A] M'` of a base change. This is the public name of the
field `BaseChange.toLinearMap`, with `A` and `B` explicit (`B` cannot be inferred from the type);
all lemmas are stated in terms of `ι`. -/
@[expose] def ι [c : BaseChange A M B M'] : M →ₗ[A] M' :=
  c.toLinearMap

/-- Two base change structures with the same structure map are equal. -/
@[ext]
theorem ext {s₁ s₂ : BaseChange A M B M'}
    (h : ι A B (c := s₁) = ι A B (c := s₂)) : s₁ = s₂ := by
  obtain ⟨f, hf⟩ := s₁
  obtain ⟨g, hg⟩ := s₂
  obtain rfl : f = g := h
  rfl

variable [BaseChange A M B M']

variable (A M B M') in
/-- The structure map exhibits `M'` as the base change of `M`. -/
theorem isBaseChange : IsBaseChange B (ι A B : M →ₗ[A] M') :=
  isBaseChange'

end Basic

/-! ### Instances -/

section Instances

variable {A M B M' N N' : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A M'] [Module B M']
  [IsScalarTower A B M'] [AddCommMonoid N] [Module A N] [AddCommMonoid N'] [Module A N']
  [Module B N'] [IsScalarTower A B N']

variable (A M B) in
/-- The base change `B ⊗[A] M`, with structure map `m ↦ 1 ⊗ₜ m`. -/
instance tensorProduct : BaseChange A M B (B ⊗[A] M) where
  toLinearMap := TensorProduct.mk A B M 1
  isBaseChange' := TensorProduct.isBaseChange A M B

/-- Not a `simp` lemma: `ι` is the `simp` normal form, so that lemmas about `ι` apply. -/
theorem ι_tensorProduct (m : M) : ι A B (M' := B ⊗[A] M) m = 1 ⊗ₜ m := rfl

instance prod [BaseChange A M B M'] [BaseChange A N B N'] : BaseChange A (M × N) B (M' × N') where
  toLinearMap := (ι A B : M →ₗ[A] M').prodMap (ι A B : N →ₗ[A] N')
  isBaseChange' := .prodMap _ _ (isBaseChange A M B M') (isBaseChange A N B N')

@[simp]
theorem ι_prod [BaseChange A M B M'] [BaseChange A N B N'] (x : M × N) :
    ι A B (M' := M' × N') x = (ι A B (M' := M') x.1, ι A B (M' := N') x.2) := rfl

theorem ι_prod_eq_prodMap [BaseChange A M B M'] [BaseChange A N B N'] :
    ι A B (M := M × N) (M' := M' × N') = (ι A B (M' := M')).prodMap (ι A B (M' := N')) := rfl

end Instances

/-! ### Submodules -/

section Submodule

variable {A M B M' N N' : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A M'] [Module B M']
  [IsScalarTower A B M'] [BaseChange A M B M']

variable (B) in
/-- The base change of a submodule `U ≤ M` to a `B`-submodule of `M'`: the `B`-span of the image
of `U`. For `M' = B ⊗[A] M` this is `Submodule.baseChange` (`submodule_tensorProduct`). -/
def submodule (U : Submodule A M) : Submodule B M' :=
  Submodule.span B (ι A B '' (U : Set M))

theorem submodule_eq_span (U : Submodule A M) :
    submodule B (M' := M') U = Submodule.span B (ι A B '' (U : Set M)) := (rfl)

variable (B M') in
theorem monotone_submodule : Monotone (submodule B (A := A) (M := M) (M' := M')) :=
  fun _ _ h ↦ Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 h))

@[gcongr]
theorem submodule_mono {U U' : Submodule A M} (h : U ≤ U') :
    submodule B (M' := M') U ≤ submodule B U' :=
  monotone_submodule B M' h

theorem ι_mem_submodule {U : Submodule A M} {m : M} (hm : m ∈ U) :
    ι A B m ∈ submodule B (M' := M') U :=
  Submodule.subset_span ⟨m, hm, rfl⟩

@[simp]
theorem submodule_bot : submodule B (M' := M') (⊥ : Submodule A M) = ⊥ := by
  rw [submodule_eq_span, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  rw [(Submodule.mem_bot A).1 hx, map_zero]

theorem submodule_prod [AddCommMonoid N] [Module A N] [AddCommMonoid N'] [Module A N']
    [Module B N'] [IsScalarTower A B N'] [BaseChange A N B N']
    (U : Submodule A M) (U' : Submodule A N) :
    submodule B (M' := M' × N') (U.prod U') =
      (submodule B (M' := M') U).prod (submodule B (M' := N') U') := by
  rw [submodule_eq_span, submodule_eq_span, submodule_eq_span, Submodule.prod_coe,
    ι_prod_eq_prodMap, LinearMap.coe_prodMap, Set.prodMap_image_prod]
  apply Submodule.span_prod_eq <;> exact ⟨0, zero_mem _, map_zero _⟩

@[simp]
theorem submodule_tensorProduct (U : Submodule A M) :
    submodule B (M' := B ⊗[A] M) U = U.baseChange B := by
  rw [Submodule.baseChange_eq_span, submodule_eq_span, Submodule.map_coe]
  rfl

end Submodule

/-! ### Maps -/

section Map

variable {A M B M' N N' P P' : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A M'] [Module B M']
  [IsScalarTower A B M'] [BaseChange A M B M']
  [AddCommMonoid N] [Module A N] [AddCommMonoid N'] [Module A N'] [Module B N']
  [IsScalarTower A B N'] [BaseChange A N B N']
  [AddCommMonoid P] [Module A P] [AddCommMonoid P'] [Module A P'] [Module B P']
  [IsScalarTower A B P'] [BaseChange A P B P']

variable (B) in
/-- The base change `M' →ₗ[B] N'` of an `A`-linear map `f : M →ₗ[A] N`, from the universal
property of `ι A B : M → M'`. -/
noncomputable def map (f : M →ₗ[A] N) : M' →ₗ[B] N' :=
  (isBaseChange A M B M').lift ((ι A B : N →ₗ[A] N').comp f)

@[simp]
theorem map_ι (f : M →ₗ[A] N) (m : M) :
    map B (M' := M') (N' := N') f (ι A B m) = ι A B (f m) :=
  IsBaseChange.lift_eq _ _ _

@[simp]
theorem map_id : map B (M' := M') (N' := M') (LinearMap.id : M →ₗ[A] M) = LinearMap.id :=
  (isBaseChange A M B M').algHom_ext _ _ fun m ↦ by simp

theorem map_comp (g : N →ₗ[A] P) (f : M →ₗ[A] N) :
    map B (M' := M') (N' := P') (g ∘ₗ f) = map B (M' := N') g ∘ₗ map B f :=
  (isBaseChange A M B M').algHom_ext _ _ fun m ↦ by simp

/-- A `B`-linear map `g` extending `f` (that is, `g ∘ ι = ι ∘ f`) is the base change of `f`. -/
theorem eq_map {f : M →ₗ[A] N} {g : M' →ₗ[B] N'} (hg : ∀ m, g (ι A B m) = ι A B (f m)) :
    g = map B f :=
  (isBaseChange A M B M').algHom_ext _ _ fun m ↦ by simp [hg]

/-- A `B`-linear map compatible with `ι` along `f` sends `submodule B U` into `submodule B U'`
whenever `f` sends `U` into `U'`. -/
theorem map_submodule_le {f : M →ₗ[A] N} {g : M' →ₗ[B] N'}
    (hg : ∀ m, g (ι A B m) = ι A B (f m))
    {U : Submodule A M} {U' : Submodule A N} (hU : U.map f ≤ U') :
    (submodule B (M' := M') U).map g ≤ submodule B U' := by
  rw [submodule_eq_span, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  rw [hg]
  exact ι_mem_submodule (hU ⟨m, hm, rfl⟩)

end Map

/-! ### Base change of ring endomorphisms -/

section Semilinear

/-- `M'` with `B` acting through a ring endomorphism `σ` (an auxiliary type synonym). -/
private def Twist {B : Type*} [NonAssocSemiring B] (_σ : B →+* B) (M' : Type*) : Type _ := M'

variable {A M B M' N N' : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A M'] [Module B M']
  [IsScalarTower A B M'] [BaseChange A M B M']
  {σ : B →+* B} (hσ : ∀ a : A, σ (algebraMap A B a) = algebraMap A B a)

namespace Twist

private instance : AddCommMonoid (Twist σ M') := inferInstanceAs (AddCommMonoid M')

/-- The `B`-module structure on `Twist σ M'`, through `σ`. Only a local instance. -/
private abbrev module : Module B (Twist σ M') := Module.compHom M' σ

attribute [local instance] module

/-- The `A`-module structure on `Twist σ M'`, restricted from `module`. Only a local instance;
as a global instance it would form a diamond with `module` for `A = B`. -/
private abbrev moduleOf : Module A (Twist σ M') := Module.compHom (Twist σ M') (algebraMap A B)

attribute [local instance] moduleOf

omit [Module A M'] [IsScalarTower A B M'] [BaseChange A M B M'] in
private theorem isScalarTower : IsScalarTower A B (Twist σ M') where
  smul_assoc a b x := by
    rw [Algebra.smul_def]
    exact mul_smul (algebraMap A B a) b x

end Twist

attribute [local instance] Twist.module Twist.moduleOf Twist.isScalarTower

/-- The structure map into `Twist σ M'`; it is `A`-linear since `σ` fixes `A`. -/
private noncomputable def ιTwist : M →ₗ[A] Twist σ M' where
  toFun m := (ι A B m : M')
  map_add' _ _ := map_add (ι A B : M →ₗ[A] M') _ _
  map_smul' a m := by
    change (ι A B (a • m) : M') = σ (algebraMap A B a) • (ι A B m : M')
    rw [hσ, algebraMap_smul, map_smul]

variable (A M) in
/-- The base change `M' →ₛₗ[σ] M'` of a ring endomorphism `σ` of `B` fixing `A`: the unique
`σ`-semilinear map fixing the image of `M` (`Module.BaseChange.semilinearMap_unique`). -/
noncomputable def semilinearMap : M' →ₛₗ[σ] M' where
  toFun x := show M' from (isBaseChange A M B M').lift (ιTwist hσ) x
  map_add' := map_add ((isBaseChange A M B M').lift (ιTwist hσ))
  map_smul' b x := by
    rw [LinearMap.map_smul]
    rfl

@[simp]
theorem semilinearMap_ι (m : M) : semilinearMap A M hσ (ι A B m : M') = ι A B m := by
  simp only [semilinearMap, LinearMap.coe_mk]
  exact (isBaseChange A M B M').lift_eq (ιTwist hσ) m

/-- The base change of `σ` is the unique `σ`-semilinear map fixing the image of `M`. -/
theorem semilinearMap_unique (g : M' →ₛₗ[σ] M') (hg : ∀ m : M, g (ι A B m) = ι A B m) :
    g = semilinearMap A M hσ := by
  ext x
  refine (isBaseChange A M B M').inductionOn x (fun m ↦ ?_) (fun b x ih ↦ ?_)
    (fun x y hx hy ↦ ?_)
  · simp [hg]
  · rw [map_smulₛₗ, map_smulₛₗ, ih]
  · rw [map_add, map_add, hx, hy]

/-- A `B`-linear map compatible with `ι` commutes with the base changes of `σ`. -/
theorem map_semilinearMap [AddCommMonoid N] [Module A N] [AddCommMonoid N'] [Module A N']
    [Module B N'] [IsScalarTower A B N'] [BaseChange A N B N']
    {f : M →ₗ[A] N} {g : M' →ₗ[B] N'} (hg : ∀ m, g (ι A B m) = ι A B (f m)) (x : M') :
    g (semilinearMap A M hσ x) = semilinearMap A N hσ (g x) := by
  refine (isBaseChange A M B M').inductionOn x (fun m ↦ ?_) (fun b x ih ↦ ?_)
    (fun x y hx hy ↦ ?_)
  · simp [hg]
  · simp [map_smulₛₗ, ih]
  · simp [hx, hy]

/-- The base change of `σ` on a product is componentwise. -/
@[simp]
theorem semilinearMap_prod [AddCommMonoid N] [Module A N] [AddCommMonoid N'] [Module A N']
    [Module B N'] [IsScalarTower A B N'] [BaseChange A N B N'] (x : M' × N') :
    semilinearMap A (M × N) hσ x = (semilinearMap A M hσ x.1, semilinearMap A N hσ x.2) := by
  refine (isBaseChange A (M × N) B (M' × N')).inductionOn x (fun m ↦ ?_) (fun b x ih ↦ ?_)
    (fun x y hx hy ↦ ?_)
  · rw [semilinearMap_ι]
    simp only [ι_prod, semilinearMap_ι]
  · simp [map_smulₛₗ, ih]
  · simp [hx, hy]

end Semilinear

end BaseChange

end Module

end
