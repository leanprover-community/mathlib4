/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeSemilinear

/-!
# Complex conjugation on complexifications

Let `K` be a commutative semiring with `K → ℝ → ℂ`, and let `VC` be a base change of the
`K`-module `V` to `ℂ` (`[Module.BaseChange K V ℂ VC]`). The complex conjugation
`Module.BaseChange.conjₛₗ K V : VC ≃ₛₗ[starRingEnd ℂ] VC` is the unique conjugate-linear map
fixing the image of `V`: the base change of `starRingEnd ℂ`.

The conjugation depends on the `K`-form `V`, not only on `VC`: this is why it is not a `Star`
instance on `VC`. It is specific to `ℂ`; for a general ring endomorphism `σ` of `B` see
`IsBaseChange.semilinearMap`.

## Main definitions

* `Module.BaseChange.conjₛₗ K V` : complex conjugation of `VC` fixing `V`.

## Main statements

* `Module.BaseChange.conjₛₗ_unique` : the conjugation is the unique semilinear map fixing `V`.
* `Module.BaseChange.conjₛₗ_conjₛₗ` : the conjugation is an involution.
* `Module.BaseChange.map_conjₛₗ` : the base change of a `K`-linear map commutes with conjugation.
## References

This follows `TauCeti.Hodge.latticeConj` and its lemmas in the Tau Ceti project
(`TauCeti/Geometry/Hodge/Conjugation.lean`, commit `ee9a02b7`).
-/

public section

namespace Module.BaseChange

variable (K V : Type*) {VC : Type*} [CommSemiring K] [Algebra K ℝ] [Algebra K ℂ]
  [IsScalarTower K ℝ ℂ] [AddCommMonoid V] [Module K V] [AddCommMonoid VC] [Module K VC]
  [Module ℂ VC] [IsScalarTower K ℂ VC] [BaseChange K V ℂ VC]

/-- Complex conjugation on a base change `VC` of `V` to `ℂ`: the base change of `starRingEnd ℂ`
(`IsBaseChange.semilinearMap`), i.e. the unique conjugate-linear map fixing the image of `V`
(`Module.BaseChange.conjₛₗ_unique`). It is an involution (`Module.BaseChange.conjₛₗ_conjₛₗ`). -/
noncomputable def conjₛₗ : VC ≃ₛₗ[starRingEnd ℂ] VC :=
  .ofInvolutive ((isBaseChange K V ℂ VC).semilinearMap Complex.conj_algebraMap) fun x ↦ by
    induction x using (isBaseChange K V ℂ VC).inductionOn with
    | tmul v => simp
    | smul s x ih => simp [map_smulₛₗ, ih]
    | add x y hx hy => simp [hx, hy]

variable {K V}

theorem conjₛₗ_apply (x : VC) :
    conjₛₗ K V x = (isBaseChange K V ℂ VC).semilinearMap Complex.conj_algebraMap x := (rfl)

@[simp]
theorem conjₛₗ_ι (v : V) : conjₛₗ K V (ι K ℂ v : VC) = ι K ℂ v := by
  simp [conjₛₗ_apply]

/-- Conjugation is the unique semilinear map fixing the image of `V`. -/
theorem conjₛₗ_unique (σ : VC →ₛₗ[starRingEnd ℂ] VC) (hσ : ∀ v : V, σ (ι K ℂ v) = ι K ℂ v) :
    σ = (conjₛₗ K V).toLinearMap :=
  (isBaseChange K V ℂ VC).semilinearMap_unique _ σ hσ

@[simp]
theorem conjₛₗ_conjₛₗ (x : VC) : conjₛₗ K V (conjₛₗ K V x) = x :=
  (conjₛₗ K V).apply_symm_apply x

@[simp]
theorem conjₛₗ_symm_apply (x : VC) : (conjₛₗ K V).symm x = conjₛₗ K V x := by
  rw [LinearEquiv.symm_apply_eq, conjₛₗ_conjₛₗ]

variable {V' VC' : Type*} [AddCommMonoid V'] [Module K V'] [AddCommMonoid VC'] [Module K VC']
  [Module ℂ VC'] [IsScalarTower K ℂ VC'] [BaseChange K V' ℂ VC']

/-- A `ℂ`-linear map compatible with `ι` commutes with complex conjugation. -/
theorem map_conjₛₗ {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ι K ℂ v) = ι K ℂ (f v)) (x : VC) :
    g (conjₛₗ K V x) = conjₛₗ K V' (g x) :=
  (isBaseChange K V ℂ VC).map_semilinearMap _ (isBaseChange K V' ℂ VC') hg x

end Module.BaseChange

end
