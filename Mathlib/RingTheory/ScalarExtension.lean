/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.RingTheory.IsTensorProduct

/-!
# Scalar extension (base change) typeclass

This file introduces a typeclass `ScalarExtension A M B M'` that witnesses that `M'` is a model
of the base change `B ⊗[A] M`, i.e. there is an `A`-linear map `M →ₗ[A] M'` exhibiting `M'`
as the base change of `M` along the ring map `A → B`.

## Main definitions

* `ScalarExtension A M B M'` : a typeclass asserting that `M'` is a base change of `M` along
  `A → B`, witnessed by an `A`-linear map `toExt : M →ₗ[A] M'` satisfying `IsBaseChange B toExt`.
-/

@[expose] public section

/-- `M'` is a model of `B ⊗[A] M`, i.e. there is an `A`-linear map `M →ₗ[A] M'` that
exhibits `M'` as the base change of `M` along `A → B`. -/
class ScalarExtension (A M B M' : Type*)
    [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] [Module B M'] [IsScalarTower A B M'] where
  /-- The canonical `A`-linear map `M →ₗ[A] M'`. -/
  toExt : M →ₗ[A] M'
  /-- `toExt` exhibits `M'` as the base change of `M` along `A → B`. -/
  isBaseChange : IsBaseChange B toExt

end
