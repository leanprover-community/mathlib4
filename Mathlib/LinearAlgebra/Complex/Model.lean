/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.RingTheory.ScalarExtension

/-!
# Complex models and complexifications

A *complex model* of a vector space `V` over a field `K` (with `K → ℂ`) is a complex vector space
`VC` together with a `K`-linear map `V → VC` exhibiting `VC` as the base change `ℂ ⊗[K] V`.
If `K → ℂ` factors through `ℝ`, a *complexification* is a complex model together with the
complex conjugation of `VC` fixing the image of `V`.

Both are typeclasses on the pair `(V, VC)`, so that one space `V` can have several models and a
model can be chosen with good definitional properties (e.g. `ℂ` as a model of `K`).

## Main definitions

* `ComplexModel K V VC` : `VC` is a complex model of `V`, with structure map
  `ComplexModel.ι K : V →ₗ[K] VC` and extension of subspaces
  `ComplexModel.extend : Submodule K V →o Submodule ℂ VC` (the `ℂ`-span).
* `ComplexModel.mapC f` : the `ℂ`-linear extension `VC →ₗ[ℂ] VC'` of `f : V →ₗ[K] V'`.
* `Complexification K V VC` : a complex model together with the complex conjugation
  `conjEquiv : VC ≃ₛₗ[starRingEnd ℂ] VC` fixing the image of `V`.

## Main statements

* `ComplexModel.ext_of_toExt`, `Complexification.ext_of_toExt` : the stored data is determined
  by the structure map.
* `Complexification.conj_unique` : the conjugation is the unique semilinear map fixing `V`.
* `Complexification.map_conjEquiv` : the complexification of a `K`-linear map commutes with
  conjugation.

## Implementation notes

The extension `extend` and the conjugation `conjEquiv` are determined by `toExt`, but are stored
as data so that concrete models can provide definitionally convenient versions (for instance
`⊥ ↦ ⊥`, `U ↦ ⊤` for the one-dimensional model `ℂ` of `K`). Use `ComplexModel.copy` to replace
them by propositionally equal terms.
-/

public section

/-! ### Complex models -/

/-- `VC` is a **complex model** of the `K`-vector space `V`: the base change `ℂ ⊗[K] V ≅ VC`,
witnessed by a `K`-linear map `toExt : V →ₗ[K] VC`, together with the extension of subspaces
`extend U = Submodule.span ℂ (toExt '' U)`, stored as data. -/
class ComplexModel (K V VC : Type*)
    [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    extends ScalarExtension K V ℂ VC where
  /-- The extension of a `K`-subspace to a `ℂ`-subspace. -/
  extend : Submodule K V →o Submodule ℂ VC
  /-- The extended subspace equals the `ℂ`-span of the image. -/
  extend_eq (U : Submodule K V) : (extend U : Submodule ℂ VC) = Submodule.span ℂ (toExt '' ↑U)

namespace ComplexModel

section

variable {K V VC : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]

/-- The structure map `ι K : V →ₗ[K] VC` of a complex model. -/
abbrev ι (K : Type*) {V VC : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    [ComplexModel K V VC] : V →ₗ[K] VC :=
  ScalarExtension.toExt (B := ℂ)

/-- A complex model from a map exhibiting `VC` as a base change, with `extend` the `ℂ`-span. -/
abbrev ofIsBaseChange (f : V →ₗ[K] VC) (hf : IsBaseChange ℂ f) : ComplexModel K V VC where
  toExt := f
  isBaseChange := hf
  extend := ⟨fun U ↦ Submodule.span ℂ (f '' U), fun _ _ h ↦ Submodule.span_mono (Set.image_mono h)⟩
  extend_eq _ := rfl

/-- Replace `extend` by a propositionally equal map. -/
abbrev copy (c : ComplexModel K V VC) (extend' : Submodule K V →o Submodule ℂ VC)
    (h : extend' = c.extend) : ComplexModel K V VC where
  toScalarExtension := c.toScalarExtension
  extend := extend'
  extend_eq := h ▸ c.extend_eq

/-- A complex model is determined by its structure map. -/
theorem ext_of_toExt {c₁ c₂ : ComplexModel K V VC}
    (h : c₁.toScalarExtension.toExt = c₂.toScalarExtension.toExt) : c₁ = c₂ := by
  rcases c₁ with @⟨s₁, e₁, he₁⟩
  rcases c₂ with @⟨s₂, e₂, he₂⟩
  obtain rfl : s₁ = s₂ := ScalarExtension.ext h
  obtain rfl : e₁ = e₂ := OrderHom.ext _ _ (funext fun U ↦ (he₁ U).trans (he₂ U).symm)
  rfl

theorem copy_eq (c : ComplexModel K V VC) (extend' : Submodule K V →o Submodule ℂ VC)
    (h : extend' = c.extend) : c.copy extend' h = c :=
  ext_of_toExt rfl

variable [ComplexModel K V VC]

theorem toExt_mem_extend {U : Submodule K V} {v : V} (hv : v ∈ U) :
    ι K v ∈ extend (VC := VC) U := by
  rw [extend_eq]
  exact Submodule.subset_span ⟨v, hv, rfl⟩

@[simp]
theorem extend_bot : extend (K := K) (V := V) (VC := VC) ⊥ = ⊥ := by
  rw [extend_eq, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  rw [(Submodule.mem_bot K).1 hx, map_zero]

/-! ### Maps -/

variable {V' V'' VC' VC'' Q : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup V'']
  [Module K V''] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC']
  [ComplexModel K V' VC'] [AddCommGroup VC''] [Module K VC''] [Module ℂ VC'']
  [IsScalarTower K ℂ VC''] [ComplexModel K V'' VC''] [AddCommGroup Q] [Module ℂ Q]

/-- The `ℂ`-linear extension of a `K`-linear map, from the universal property of `toExt`. -/
noncomputable def mapC (f : V →ₗ[K] V') : VC →ₗ[ℂ] VC' :=
  (ScalarExtension.isBaseChange (A := K) (B := ℂ) (M := V) (M' := VC)).lift
    ((ι K (VC := VC')).comp f)

@[simp]
theorem mapC_toExt (f : V →ₗ[K] V') (v : V) :
    mapC (VC := VC) (VC' := VC') f (ι K v) = ι K (f v) :=
  IsBaseChange.lift_eq _ _ _

@[simp]
theorem mapC_id : mapC (VC := VC) (VC' := VC) (LinearMap.id : V →ₗ[K] V) = LinearMap.id :=
  (ScalarExtension.isBaseChange (A := K) (B := ℂ) (M := V) (M' := VC)).algHom_ext _ _
    fun v ↦ by simp

theorem mapC_comp (g : V' →ₗ[K] V'') (f : V →ₗ[K] V') :
    mapC (VC := VC) (VC' := VC'') (g ∘ₗ f) = mapC (VC := VC') g ∘ₗ mapC f :=
  (ScalarExtension.isBaseChange (A := K) (B := ℂ) (M := V) (M' := VC)).algHom_ext _ _
    fun v ↦ by simp

/-- A `ℂ`-linear map compatible with `toExt` along `f` sends `extend U` into `extend U'`
whenever `f` sends `U` into `U'`. -/
theorem map_extend_le {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ι K v) = ι K (f v))
    {U : Submodule K V} {U' : Submodule K V'} (hU : U.map f ≤ U') :
    (extend (VC := VC) U).map g ≤ extend (VC := VC') U' := by
  rw [extend_eq, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [hg]
  exact toExt_mem_extend (hU ⟨v, hv, rfl⟩)

end

/-! ### Products -/

section Prod

variable {K V VC V' VC' : Type*} [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [IsScalarTower K ℂ VC] [ComplexModel K V VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']
  [IsScalarTower K ℂ VC'] [ComplexModel K V' VC']

instance prod : ComplexModel K (V × V') (VC × VC') where
  toScalarExtension := inferInstance
  extend := ⟨fun U : Submodule K (V × V') ↦
      Submodule.span ℂ (ScalarExtension.toExt (A := K) (B := ℂ) '' (U : Set (V × V'))),
    fun _ _ h ↦ Submodule.span_mono (Set.image_mono h)⟩
  extend_eq _ := rfl

@[simp]
theorem toExt_prod (x : V × V') :
    ι K (VC := VC × VC') x = (ι K (VC := VC) x.1, ι K (VC := VC') x.2) := rfl

theorem extend_prod (U : Submodule K V) (U' : Submodule K V') :
    extend (VC := VC × VC') (U.prod U') = (extend (VC := VC) U).prod (extend (VC := VC') U') := by
  rw [extend_eq, extend_eq, extend_eq, Submodule.prod_coe, ScalarExtension.toExt_prod_eq_prodMap,
    LinearMap.coe_prodMap, Set.prodMap_image_prod]
  apply Submodule.span_prod_eq <;> exact ⟨0, zero_mem _, map_zero _⟩

end Prod

end ComplexModel

/-! ### Complexifications -/

/-- `VC` is a **complexification** of the `K`-vector space `V` (where `K → ℂ` factors through
`ℝ`): a `ComplexModel` together with a complex conjugation `conjEquiv : VC ≃ₛₗ[starRingEnd ℂ] VC`
that fixes the image of `V`. The conjugation is determined by these properties
(`Complexification.conj_unique`) and is an involution (`Complexification.conj_conj`). -/
class Complexification (K V VC : Type*)
    [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    extends ComplexModel K V VC where
  /-- Complex conjugation on `VC`, semilinear over `starRingEnd ℂ`. -/
  conjEquiv : VC ≃ₛₗ[starRingEnd ℂ] VC
  /-- Conjugation fixes the image of `V`. -/
  conj_toExt (v : V) : conjEquiv (toExt v) = toExt v

namespace Complexification

open ComplexModel (ι)

variable {K V VC : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]

section

variable [inst : Complexification K V VC]

@[simp]
theorem conjEquiv_ι (v : V) : inst.conjEquiv (ι K v) = ι K v :=
  inst.conj_toExt v

/-- Conjugation is the unique semilinear map fixing the image of `V`. -/
theorem conj_unique (σ : VC →ₛₗ[starRingEnd ℂ] VC) (hσ : ∀ v : V, σ (ι K v) = ι K v) :
    σ = inst.conjEquiv.toLinearMap := by
  ext x
  refine (ScalarExtension.isBaseChange (A := K) (B := ℂ) (M := V) (M' := VC)).inductionOn x
    (fun v ↦ ?_) (fun s x ih ↦ ?_) (fun x y hx hy ↦ ?_)
  · simpa using hσ v
  · simpa [map_smulₛₗ] using congrArg (starRingEnd ℂ s • ·) ih
  · simp_all

@[simp]
theorem conj_conj (x : VC) : inst.conjEquiv (inst.conjEquiv x) = x := by
  refine (ScalarExtension.isBaseChange (A := K) (B := ℂ) (M := V) (M' := VC)).inductionOn x
    (fun v ↦ ?_) (fun s x ih ↦ ?_) (fun x y hx hy ↦ ?_)
  · simp
  · simp [map_smulₛₗ, ih]
  · simp [hx, hy]

@[simp]
theorem conjEquiv_symm_apply (x : VC) : inst.conjEquiv.symm x = inst.conjEquiv x := by
  rw [LinearEquiv.symm_apply_eq, conj_conj]

/-- Two complexifications with the same structure map are equal. -/
theorem ext_of_toExt {c : Complexification K V VC}
    (h : inst.toScalarExtension.toExt = c.toScalarExtension.toExt) : inst = c := by
  rcases inst with @⟨m₁, σ₁, h₁⟩
  rcases c with @⟨m₂, σ₂, h₂⟩
  obtain rfl : m₁ = m₂ := ComplexModel.ext_of_toExt h
  obtain rfl : σ₁ = σ₂ := LinearEquiv.toLinearMap_injective
    (conj_unique (inst := { toComplexModel := m₁, conjEquiv := σ₂, conj_toExt := h₂ })
      σ₁.toLinearMap h₁)
  rfl

end

/-! ### Maps -/

section Maps

variable {V' VC' : Type*} [AddCommGroup V'] [Module K V']
  [AddCommGroup VC'] [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC']
  [inst : Complexification K V VC] [inst' : Complexification K V' VC']

/-- A `ℂ`-linear map compatible with `toExt` commutes with complex conjugation. -/
theorem map_conjEquiv {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ι K v) = ι K (f v)) (x : VC) :
    g (inst.conjEquiv x) = inst'.conjEquiv (g x) := by
  refine (ScalarExtension.isBaseChange (A := K) (B := ℂ) (M := V) (M' := VC)).inductionOn x
    (fun v ↦ ?_) (fun s x ih ↦ ?_) (fun x y hx hy ↦ ?_)
  · simp [hg]
  · simp [map_smulₛₗ, ih]
  · simp [hx, hy]

end Maps

/-! ### Products -/

section Prod

variable {V' VC' : Type*} [AddCommGroup V'] [Module K V']
  [AddCommGroup VC'] [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC']
  [inst : Complexification K V VC] [inst' : Complexification K V' VC']

/-- Componentwise complex conjugation on `VC × VC'`. -/
def conjProd : (VC × VC') ≃ₛₗ[starRingEnd ℂ] (VC × VC') :=
  { inst.conjEquiv.toAddEquiv.prodCongr inst'.conjEquiv.toAddEquiv with
    map_smul' := fun c _ ↦ Prod.ext (inst.conjEquiv.map_smulₛₗ c _)
      (inst'.conjEquiv.map_smulₛₗ c _) }

theorem conjProd_apply (x : VC × VC') :
    conjProd (K := K) (V := V) (V' := V') x = (inst.conjEquiv x.1, inst'.conjEquiv x.2) := (rfl)

instance prod : Complexification K (V × V') (VC × VC') where
  conjEquiv := conjProd (K := K) (V := V) (V' := V')
  conj_toExt v := by
    rw [conjProd_apply]
    exact Prod.ext (inst.conj_toExt v.1) (inst'.conj_toExt v.2)

@[simp]
theorem conjEquiv_prod (x : VC × VC') :
    (prod (K := K) (V := V) (V' := V')).conjEquiv x =
      (inst.conjEquiv x.1, inst'.conjEquiv x.2) := conjProd_apply (K := K) (V := V) (V' := V') x

end Prod

end Complexification

end
