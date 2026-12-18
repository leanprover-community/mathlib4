/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Chosen base changes of modules

This file introduces a typeclass `Module.BaseChange A M B M'` that chooses a model `M'` of the
base change `B ⊗[A] M`, i.e. an `A`-linear map `ι A B : M →ₗ[A] M'` with `IsBaseChange B (ι A B)`.

Unlike `B ⊗[A] M`, the module `M'` can be chosen with good definitional properties (for
instance `ℂ` as the base change of `ℚ`), and one module `M'` can be a base change of several
`A`-forms `M`.

The class only *chooses* the map, so that it can be found by instance search from the types. All
constructions from it are `IsBaseChange` API, applied to `Module.BaseChange.isBaseChange A M B M'`.

## Main definitions

* `Module.BaseChange A M B M'` : the typeclass, with structure map `Module.BaseChange.ι A B`.
  Its field `toLinearMap` is not meant to be used directly.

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

end BaseChange

end Module

end
