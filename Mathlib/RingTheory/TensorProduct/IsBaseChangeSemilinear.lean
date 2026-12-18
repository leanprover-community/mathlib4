/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Base change of ring endomorphisms

Let `f : M →ₗ[A] N` exhibit `N` as the base change of `M` along `A → B`, and let `σ` be a ring
endomorphism of `B` fixing (the image of) `A`. Then `σ ⊗ id` on `B ⊗[A] M` transports to a
`σ`-semilinear map `N →ₛₗ[σ] N`, the unique one fixing the image of `f`. For `A = ℝ` (or any
`A → ℝ`), `B = ℂ` and `σ` complex conjugation, this is the complex conjugation of a
complexification.

## Main definitions

* `IsBaseChange.semilinearMap h hσ : N →ₛₗ[σ] N` : the base change of `σ`.

## Main statements

* `IsBaseChange.semilinearMap_unique` : it is the unique `σ`-semilinear map fixing `f`.
* `IsBaseChange.map_semilinearMap` : it commutes with base changes of linear maps.
* `IsBaseChange.semilinearMap_prodMap` : on products it is componentwise.
-/

public section

open TensorProduct

namespace IsBaseChange

variable {A B M N M' N' : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N] [Module B N]
  [IsScalarTower A B N] {f : M →ₗ[A] N} (h : IsBaseChange B f)
  {σ : B →+* B} (hσ : ∀ a : A, σ (algebraMap A B a) = algebraMap A B a)

/-- The base change `N →ₛₗ[σ] N` of a ring endomorphism `σ` of `B` fixing `A`: under the
identification `B ⊗[A] M ≃ N` of `IsBaseChange.equiv`, it is `σ ⊗ id`. It is the unique
`σ`-semilinear map fixing the image of `f` (`IsBaseChange.semilinearMap_unique`). -/
noncomputable def semilinearMap : N →ₛₗ[σ] N :=
  let σA : B →ₗ[A] B :=
    { toFun := σ
      map_add' := map_add σ
      map_smul' a c := by simp [Algebra.smul_def, hσ] }
  let τ : B ⊗[A] M →ₗ[A] B ⊗[A] M := σA.rTensor M
  { toFun x := h.equiv (τ (h.equiv.symm x))
    map_add' x y := by simp only [map_add]
    map_smul' b x := by
      have hτ (t : B ⊗[A] M) : τ (b • t) = σ b • τ t := by
        induction t using TensorProduct.inductionOn with
        | tmul c m => simp [τ, σA, smul_tmul']
        | add s t hs ht => simp only [smul_add, map_add, hs, ht]
      simp only [map_smul, hτ] }

@[simp]
theorem semilinearMap_apply (m : M) : h.semilinearMap hσ (f m) = f m := by
  simp [semilinearMap]

/-- The base change of `σ` is the unique `σ`-semilinear map fixing the image of `f`. -/
theorem semilinearMap_unique (g : N →ₛₗ[σ] N) (hg : ∀ m, g (f m) = f m) :
    g = h.semilinearMap hσ := by
  ext x
  induction x using h.inductionOn with
  | tmul m => simp [hg]
  | smul b x ih => rw [map_smulₛₗ, map_smulₛₗ, ih]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable [AddCommMonoid M'] [Module A M'] [AddCommMonoid N'] [Module A N'] [Module B N']
  [IsScalarTower A B N'] {f' : M' →ₗ[A] N'} (h' : IsBaseChange B f')

/-- A `B`-linear map compatible with the structure maps commutes with the base changes of `σ`. -/
theorem map_semilinearMap {φ : M →ₗ[A] M'} {g : N →ₗ[B] N'} (hg : ∀ m, g (f m) = f' (φ m))
    (x : N) : g (h.semilinearMap hσ x) = h'.semilinearMap hσ (g x) := by
  induction x using h.inductionOn with
  | tmul m => simp [hg]
  | smul b x ih => simp [map_smulₛₗ, ih]
  | add x y hx hy => simp [hx, hy]

/-- The base change of `σ` on a product is componentwise. -/
@[simp]
theorem semilinearMap_prodMap (x : N × N') :
    (prodMap f f' h h').semilinearMap hσ x = (h.semilinearMap hσ x.1, h'.semilinearMap hσ x.2) := by
  induction x using (prodMap f f' h h').inductionOn with
  | tmul m =>
    rw [semilinearMap_apply]
    simp only [LinearMap.prodMap_apply, semilinearMap_apply]
  | smul b x ih => simp [map_smulₛₗ, ih]
  | add x y hx hy => simp [hx, hy]

end IsBaseChange

end
