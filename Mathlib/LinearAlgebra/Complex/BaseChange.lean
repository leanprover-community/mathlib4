/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.BaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeSemilinear

/-!
# Complex conjugation on complexifications

Let `K` be a commutative semiring with `K → ℝ → ℂ`, and let `VC` be a base change of the
`K`-module `V` to `ℂ` (`[Module.BaseChange K V ℂ VC]`). The complex conjugation
`Module.BaseChange.conj K V : VC ≃ₛₗ[starRingEnd ℂ] VC` is the unique conjugate-linear map
fixing the image of `V`: the base change of `starRingEnd ℂ`.

The conjugation depends on the `K`-form `V`, not only on `VC`: this is why it is not a `Star`
instance on `VC`.

## Main definitions

* `Module.BaseChange.conj K V` : complex conjugation of `VC` fixing `V`.

## Main statements

* `Module.BaseChange.conj_unique` : the conjugation is the unique semilinear map fixing `V`.
* `Module.BaseChange.conj_conj` : the conjugation is an involution.
* `Module.BaseChange.map_conj` : the base change of a `K`-linear map commutes with conjugation.
* `Module.BaseChange.conj_prod` : conjugation on a product is componentwise.
-/

public section

/-- Complex conjugation fixes the image of `K → ℂ` when it factors through `ℝ`. -/
@[simp]
theorem Complex.conj_algebraMap {K : Type*} [CommSemiring K] [Algebra K ℝ] [Algebra K ℂ]
    [IsScalarTower K ℝ ℂ] (k : K) : starRingEnd ℂ (algebraMap K ℂ k) = algebraMap K ℂ k := by
  rw [IsScalarTower.algebraMap_apply K ℝ ℂ k, Complex.coe_algebraMap, Complex.conj_ofReal]

namespace Module.BaseChange

variable (K V : Type*) {VC : Type*} [CommSemiring K] [Algebra K ℝ] [Algebra K ℂ]
  [IsScalarTower K ℝ ℂ] [AddCommMonoid V] [Module K V] [AddCommMonoid VC] [Module K VC]
  [Module ℂ VC] [IsScalarTower K ℂ VC] [BaseChange K V ℂ VC]

/-- Complex conjugation on a base change `VC` of `V` to `ℂ`: the base change of `starRingEnd ℂ`
(`IsBaseChange.semilinearMap`), i.e. the unique conjugate-linear map fixing the image of `V`
(`Module.BaseChange.conj_unique`). It is an involution (`Module.BaseChange.conj_conj`). -/
noncomputable def conj : VC ≃ₛₗ[starRingEnd ℂ] VC :=
  .ofInvolutive ((isBaseChange K V ℂ VC).semilinearMap Complex.conj_algebraMap) fun x ↦ by
    induction x using (isBaseChange K V ℂ VC).inductionOn with
    | tmul v => simp
    | smul s x ih => simp [map_smulₛₗ, ih]
    | add x y hx hy => simp [hx, hy]

variable {K V}

theorem conj_apply (x : VC) :
    conj K V x = (isBaseChange K V ℂ VC).semilinearMap Complex.conj_algebraMap x := (rfl)

@[simp]
theorem conj_ι (v : V) : conj K V (ι K ℂ v : VC) = ι K ℂ v := by
  simp [conj_apply]

/-- Conjugation is the unique semilinear map fixing the image of `V`. -/
theorem conj_unique (σ : VC →ₛₗ[starRingEnd ℂ] VC) (hσ : ∀ v : V, σ (ι K ℂ v) = ι K ℂ v) :
    σ = (conj K V).toLinearMap :=
  (isBaseChange K V ℂ VC).semilinearMap_unique _ σ hσ

/-- Conjugation agrees with any semilinear map fixing the image of `V`. -/
theorem conj_apply_eq (σ : VC →ₛₗ[starRingEnd ℂ] VC) (hσ : ∀ v : V, σ (ι K ℂ v) = ι K ℂ v)
    (x : VC) : conj K V x = σ x := by
  rw [conj_unique σ hσ]
  rfl

@[simp]
theorem conj_conj (x : VC) : conj K V (conj K V x) = x :=
  (conj K V).apply_symm_apply x

@[simp]
theorem conj_symm_apply (x : VC) : (conj K V).symm x = conj K V x := by
  rw [LinearEquiv.symm_apply_eq, conj_conj]

variable {V' VC' : Type*} [AddCommMonoid V'] [Module K V'] [AddCommMonoid VC'] [Module K VC']
  [Module ℂ VC'] [IsScalarTower K ℂ VC'] [BaseChange K V' ℂ VC']

/-- A `ℂ`-linear map compatible with `ι` commutes with complex conjugation. -/
theorem map_conj {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ι K ℂ v) = ι K ℂ (f v)) (x : VC) :
    g (conj K V x) = conj K V' (g x) :=
  (isBaseChange K V ℂ VC).map_semilinearMap _ (isBaseChange K V' ℂ VC') hg x

/-- Conjugation on a product is componentwise. -/
@[simp]
theorem conj_prod (x : VC × VC') :
    conj K (V × V') x = (conj K V x.1, conj K V' x.2) :=
  (isBaseChange K V ℂ VC).semilinearMap_prodMap _ (isBaseChange K V' ℂ VC') x

end Module.BaseChange

end
