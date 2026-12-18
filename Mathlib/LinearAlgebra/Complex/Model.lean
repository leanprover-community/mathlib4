/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.HodgeTheory.Filtration.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.RingTheory.ScalarExtension

/-!
# Complex models for real vector spaces

This file defines two typeclasses for vector spaces that arise as complexifications:

## Main definitions

* `ComplexModel K V VC` : `VC` is a complex model of the `K`-vector space `V`, i.e. there is
  a `K`-linear map `toExt : V →ₗ[K] VC` making `VC` the base change of `V` from `K` to `ℂ`,
  together with an `OrderHom` `extend : Submodule K V →o Submodule ℂ VC` sending each
  `K`-subspace to its `ℂ`-span.

* `Complexification K V VC` : `VC` is a complexification of the `K`-vector space `V`
  (where `K` embeds in `ℝ ⊂ ℂ`), i.e. a `ComplexModel` together with a complex conjugation
  involution `conjEquiv : VC ≃ₛₗ[starRingEnd ℂ] VC` that fixes the image of `V`.

## Derived definitions

* `ComplexModel.weightC k` : the complexified weight filtration, the `ℂ`-span of `W k` in `VC`.
* `Complexification.conjF p` : the conjugate Hodge filtration, the image of `F p` under conjugation.
-/

open scoped Complex.SMul

@[expose] public section

/-! ### ComplexModel -/

/-- `VC` is a **complex model** of the `K`-vector space `V`: the base change `ℂ ⊗[K] V ≅ VC`,
witnessed by a `K`-linear map `toExt : V →ₗ[K] VC` and a compatible `OrderHom`
`extend : Submodule K V →o Submodule ℂ VC` such that `extend U = ℂ`-span of `toExt '' U`. -/
class ComplexModel (K V VC : Type*)
    [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    extends ScalarExtension K V ℂ VC where
  /-- The extension of a `K`-subspace to a `ℂ`-subspace. -/
  extend : Submodule K V →o Submodule ℂ VC
  /-- The extended subspace equals the `ℂ`-span of the image. -/
  extend_eq (U : Submodule K V) : (extend U : Submodule ℂ VC) = Submodule.span ℂ (toExt '' ↑U)

/-! ### ComplexModel derived definitions -/

namespace ComplexModel

variable {K V VC : Type*}
  [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
  [ComplexModel K V VC] [WeightFiltration K V]

/-- The complexified weight filtration: the extension of `W k` to `VC`. -/
def weightC (k : ℤ) : Submodule ℂ VC :=
  extend (K := K) (V := V) (VC := VC) (WeightFiltration.W (K := K) (V := V) k)

theorem monotone_weightC : Monotone (weightC (K := K) (V := V) (VC := VC)) :=
  fun _ _ h => (extend (K := K) (V := V) (VC := VC)).monotone (WeightFiltration.monotone h)

section Maps

variable {V' VC' Q : Type*} [AddCommGroup V'] [Module K V']
  [AddCommGroup VC'] [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC'] [ComplexModel K V' VC']
  [AddCommGroup Q] [Module ℂ Q]

omit [WeightFiltration K V] in
/-- `ℂ`-linear maps out of a complex model are determined by their values on `toExt`. -/
theorem linearMap_ext {g₁ g₂ : VC →ₗ[ℂ] Q}
    (h : ∀ v : V, g₁ (ScalarExtension.toExt (A := K) (B := ℂ) v) =
      g₂ (ScalarExtension.toExt (A := K) (B := ℂ) v)) : g₁ = g₂ :=
  (ScalarExtension.isBaseChange (A := K) (B := ℂ) (M := V) (M' := VC)).algHom_ext g₁ g₂ h

omit [WeightFiltration K V] in
/-- The `ℂ`-linear extension of a `K`-linear map, from the universal property of `toExt`. -/
noncomputable def mapC (f : V →ₗ[K] V') : VC →ₗ[ℂ] VC' :=
  (ScalarExtension.isBaseChange (A := K) (B := ℂ) (M := V) (M' := VC)).lift
    ((ScalarExtension.toExt (A := K) (B := ℂ) (M := V') (M' := VC')).comp f)

omit [WeightFiltration K V] in
@[simp]
theorem mapC_toExt (f : V →ₗ[K] V') (v : V) :
    mapC (VC := VC) (VC' := VC') f (ScalarExtension.toExt (A := K) (B := ℂ) v) =
      ScalarExtension.toExt (A := K) (B := ℂ) (f v) :=
  IsBaseChange.lift_eq _ _ _

omit [WeightFiltration K V] in
/-- A `ℂ`-linear map compatible with `toExt` along `f` sends `extend U` into `extend U'`
whenever `f` sends `U` into `U'`. -/
theorem map_extend_le {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ScalarExtension.toExt (A := K) (B := ℂ) v) =
      ScalarExtension.toExt (A := K) (B := ℂ) (f v))
    {U : Submodule K V} {U' : Submodule K V'} (hU : U.map f ≤ U') :
    (extend (K := K) (V := V) (VC := VC) U).map g ≤ extend (K := K) (V := V') (VC := VC') U' := by
  rw [extend_eq, extend_eq, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [hg]
  exact Submodule.subset_span ⟨f v, hU ⟨v, hv, rfl⟩, rfl⟩

end Maps

end ComplexModel

/-! ### Complexification -/

/-- `VC` is a **complexification** of the `K`-vector space `V` (where `K` embeds in `ℝ ⊂ ℂ`):
it is a `ComplexModel` together with a complex conjugation involution
`conjEquiv : VC ≃ₛₗ[starRingEnd ℂ] VC` that is an involution and fixes the image of `V`.

Note: `Algebra K ℂ` is derived from `[Algebra K ℝ]` via `Complex.instAlgebraOfReal`. -/
class Complexification (K V VC : Type*)
    [Field K] [Algebra K ℝ] [IsScalarTower K ℝ ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    extends ComplexModel K V VC where
  /-- Complex conjugation on `VC`, semilinear over `starRingEnd ℂ`. -/
  conjEquiv : VC ≃ₛₗ[starRingEnd ℂ] VC
  /-- Conjugation is an involution. -/
  conj_conj (x : VC) : conjEquiv (conjEquiv x) = x
  /-- Conjugation fixes the image of `V`. -/
  conj_toExt (v : V) : conjEquiv (toExt v) = toExt v

/-! ### Complexification derived definitions -/

namespace Complexification

variable {K V VC : Type*}
  [Field K] [Algebra K ℝ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
  [inst : Complexification K V VC] [HodgeFiltration VC]

/-- The conjugate Hodge filtration: the image of `F p` under complex conjugation. -/
def conjF (p : ℤ) : Submodule ℂ VC :=
  (HodgeFiltration.F (VC := VC) p).map inst.conjEquiv.toLinearMap

theorem antitone_conjF : Antitone (conjF (inst := inst)) :=
  fun _ _ h => Submodule.map_mono (HodgeFiltration.antitone h)

section Maps

variable {V' VC' : Type*} [AddCommGroup V'] [Module K V']
  [AddCommGroup VC'] [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC']
  [inst' : Complexification K V' VC']

omit [HodgeFiltration VC] in
/-- A `ℂ`-linear map compatible with `toExt` commutes with complex conjugation. -/
theorem map_conjEquiv {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ScalarExtension.toExt (A := K) (B := ℂ) v) =
      ScalarExtension.toExt (A := K) (B := ℂ) (f v)) (x : VC) :
    g (inst.conjEquiv x) = inst'.conjEquiv (g x) := by
  refine (ScalarExtension.isBaseChange (A := K) (B := ℂ) (M := V) (M' := VC)).inductionOn x
    (fun v ↦ ?_) (fun s x ih ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [inst.conj_toExt, hg, inst'.conj_toExt]
  · simp [map_smulₛₗ, ih]
  · simp [hx, hy]

/-- A `ℂ`-linear map compatible with `toExt` respects the conjugate Hodge filtrations,
provided it respects the Hodge filtrations. -/
theorem map_conjF_le [HodgeFiltration VC'] {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ScalarExtension.toExt (A := K) (B := ℂ) v) =
      ScalarExtension.toExt (A := K) (B := ℂ) (f v))
    {p : ℤ} (hF : (HodgeFiltration.F (VC := VC) p).map g ≤ HodgeFiltration.F (VC := VC') p) :
    (conjF (inst := inst) p).map g ≤ conjF (inst := inst') p := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨g x, hF ⟨x, hx, rfl⟩, (map_conjEquiv hg x).symm⟩

end Maps

end Complexification

end
