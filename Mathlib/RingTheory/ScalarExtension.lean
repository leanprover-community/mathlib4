/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Scalar extension (base change) typeclass

This file introduces a typeclass `ScalarExtension A M B M'` that witnesses that `M'` is a model
of the base change `B ⊗[A] M`, i.e. there is an `A`-linear map `M →ₗ[A] M'` exhibiting `M'`
as the base change of `M` along the ring map `A → B`.

Unlike `B ⊗[A] M`, the module `M'` can be chosen with good definitional properties (for
instance `ℂ` as the base change of `ℝ` or of `ℚ`), while the API of `IsBaseChange` stays
available through `ScalarExtension.isBaseChange`.

## Main definitions

* `ScalarExtension A M B M'` : a typeclass asserting that `M'` is a base change of `M` along
  `A → B`, witnessed by an `A`-linear map `toExt : M →ₗ[A] M'` satisfying `IsBaseChange B toExt`.
* `ScalarExtension.prod` : the base change of a product is the product of the base changes.
-/

public section

/-- `M'` is a model of `B ⊗[A] M`, i.e. there is an `A`-linear map `M →ₗ[A] M'` that
exhibits `M'` as the base change of `M` along `A → B`. -/
class ScalarExtension (A M B M' : Type*)
    [CommSemiring A] [CommSemiring B] [Algebra A B]
    [AddCommMonoid M] [Module A M]
    [AddCommMonoid M'] [Module A M'] [Module B M'] [IsScalarTower A B M'] where
  /-- The canonical `A`-linear map `M →ₗ[A] M'`. -/
  toExt : M →ₗ[A] M'
  /-- `toExt` exhibits `M'` as the base change of `M` along `A → B`. -/
  isBaseChange : IsBaseChange B toExt

namespace ScalarExtension

variable {A M B M' N N' : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A M'] [Module B M']
  [IsScalarTower A B M'] [AddCommMonoid N] [Module A N] [AddCommMonoid N'] [Module A N']
  [Module B N'] [IsScalarTower A B N']

/-- Two scalar extension structures with the same structure map are equal. -/
theorem ext {s₁ s₂ : ScalarExtension A M B M'} (h : s₁.toExt = s₂.toExt) : s₁ = s₂ := by
  cases s₁; cases s₂; congr

instance prod [ScalarExtension A M B M'] [ScalarExtension A N B N'] :
    ScalarExtension A (M × N) B (M' × N') where
  toExt := (toExt (B := B) (M' := M')).prodMap (toExt (B := B) (M' := N'))
  isBaseChange := .prodMap _ _ isBaseChange isBaseChange

@[simp]
theorem toExt_prod [ScalarExtension A M B M'] [ScalarExtension A N B N'] (x : M × N) :
    toExt (A := A) (B := B) (M' := M' × N') x =
      (toExt (A := A) (B := B) (M' := M') x.1, toExt (A := A) (B := B) (M' := N') x.2) := rfl

theorem toExt_prod_eq_prodMap [ScalarExtension A M B M'] [ScalarExtension A N B N'] :
    toExt (A := A) (B := B) (M := M × N) (M' := M' × N') =
      (toExt (B := B) (M' := M')).prodMap (toExt (B := B) (M' := N')) := rfl

end ScalarExtension

end
