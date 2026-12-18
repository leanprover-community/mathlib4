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
# Complex models and complex conjugation

A *complex model* of a vector space `V` over a field `K` (with `K → ℂ`) is a complex vector space
`VC` together with a `K`-linear map `V → VC` exhibiting `VC` as the base change `ℂ ⊗[K] V`. This
is the typeclass `ScalarExtension K V ℂ VC`; this file provides the API of complex models on top
of it. Everything here is derived from the structure map: there is no further data.

If `K → ℂ` factors through `ℝ`, the complex conjugation `ComplexModel.conj K V : VC ≃ₛₗ VC` is the
unique conjugate-linear map fixing the image of `V`.

## Main definitions

* `ComplexModel.ι K : V →ₗ[K] VC` : the structure map.
* `ComplexModel.extend : Submodule K V →o Submodule ℂ VC` : the `ℂ`-span of the image.
* `ComplexModel.mapC f` : the `ℂ`-linear extension `VC →ₗ[ℂ] VC'` of `f : V →ₗ[K] V'`.
* `ComplexModel.conj K V : VC ≃ₛₗ[starRingEnd ℂ] VC` : complex conjugation fixing `V`.

## Main statements

* `ComplexModel.conj_unique` : the conjugation is the unique semilinear map fixing `V`.
* `ComplexModel.conj_conj` : the conjugation is an involution.
* `ComplexModel.map_conj` : the complexification of a `K`-linear map commutes with conjugation.
* `ComplexModel.conj_prod` : conjugation on a product is componentwise.

## Implementation notes

The conjugation is obtained from the universal property of base change, applied to the
`K`-linear map `V → VC` with target `VC` with `ℂ` acting through conjugation (the auxiliary type
synonym `ComplexModel.ConjModule VC`). Concrete descriptions (e.g. `star` on the model `ℂ` of
`K`) are lemmas, proved with `conj_unique`.
-/

public section

namespace ComplexModel

section Model

variable {K V VC : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V]
  [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
  [ScalarExtension K V ℂ VC]

variable (K) in
/-- The structure map `ι K : V →ₗ[K] VC` of a complex model. -/
abbrev ι : V →ₗ[K] VC :=
  ScalarExtension.toExt (B := ℂ)

variable (K V) in
/-- The structure map exhibits `VC` as the base change of `V`. -/
theorem isBaseChange : IsBaseChange ℂ (ι K (V := V) (VC := VC)) :=
  ScalarExtension.isBaseChange

/-- The extension of a `K`-subspace of `V` to a `ℂ`-subspace of `VC`: the `ℂ`-span of its
image. -/
def extend : Submodule K V →o Submodule ℂ VC where
  toFun U := Submodule.span ℂ (ι K '' (U : Set V))
  monotone' _ _ h := Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 h))

theorem extend_eq (U : Submodule K V) :
    extend (VC := VC) U = Submodule.span ℂ (ι K '' (U : Set V)) := (rfl)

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

variable {V' V'' VC' VC'' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup V'']
  [Module K V''] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC']
  [ScalarExtension K V' ℂ VC'] [AddCommGroup VC''] [Module K VC''] [Module ℂ VC'']
  [IsScalarTower K ℂ VC''] [ScalarExtension K V'' ℂ VC'']

/-- The `ℂ`-linear extension of a `K`-linear map, from the universal property of `ι`. -/
noncomputable def mapC (f : V →ₗ[K] V') : VC →ₗ[ℂ] VC' :=
  (isBaseChange K V).lift ((ι K (VC := VC')).comp f)

@[simp]
theorem mapC_toExt (f : V →ₗ[K] V') (v : V) :
    mapC (VC := VC) (VC' := VC') f (ι K v) = ι K (f v) :=
  IsBaseChange.lift_eq _ _ _

@[simp]
theorem mapC_id : mapC (VC := VC) (VC' := VC) (LinearMap.id : V →ₗ[K] V) = LinearMap.id :=
  (isBaseChange K V (VC := VC)).algHom_ext _ _ fun v ↦ by simp

theorem mapC_comp (g : V' →ₗ[K] V'') (f : V →ₗ[K] V') :
    mapC (VC := VC) (VC' := VC'') (g ∘ₗ f) = mapC (VC := VC') g ∘ₗ mapC f :=
  (isBaseChange K V (VC := VC)).algHom_ext _ _ fun v ↦ by simp

/-- A `ℂ`-linear map compatible with `ι` along `f` sends `extend U` into `extend U'`
whenever `f` sends `U` into `U'`. -/
theorem map_extend_le {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ι K v) = ι K (f v))
    {U : Submodule K V} {U' : Submodule K V'} (hU : U.map f ≤ U') :
    (extend (VC := VC) U).map g ≤ extend (VC := VC') U' := by
  rw [extend_eq, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [hg]
  exact toExt_mem_extend (hU ⟨v, hv, rfl⟩)

/-! ### Products -/

@[simp]
theorem ι_prod (x : V × V') :
    ι K (VC := VC × VC') x = (ι K (VC := VC) x.1, ι K (VC := VC') x.2) := rfl

theorem ι_prod_eq_prodMap :
    ι K (V := V × V') (VC := VC × VC') = (ι K (VC := VC)).prodMap (ι K (VC := VC')) := rfl

theorem extend_prod (U : Submodule K V) (U' : Submodule K V') :
    extend (VC := VC × VC') (U.prod U') = (extend (VC := VC) U).prod (extend (VC := VC') U') := by
  rw [extend_eq, extend_eq, extend_eq, Submodule.prod_coe, ι_prod_eq_prodMap,
    LinearMap.coe_prodMap, Set.prodMap_image_prod]
  apply Submodule.span_prod_eq <;> exact ⟨0, zero_mem _, map_zero _⟩

end Model

/-! ### Complex conjugation -/

theorem starRingEnd_algebraMap {K : Type*} [CommSemiring K] [Algebra K ℝ] [Algebra K ℂ]
    [IsScalarTower K ℝ ℂ] (k : K) : starRingEnd ℂ (algebraMap K ℂ k) = algebraMap K ℂ k := by
  rw [IsScalarTower.algebraMap_apply K ℝ ℂ k, Complex.coe_algebraMap, Complex.conj_ofReal]

/-- `VC` with `ℂ` acting through complex conjugation. This is an auxiliary type used to construct
`ComplexModel.conj`; its module structures are only local instances. -/
@[expose] def ConjModule (VC : Type*) : Type _ := VC

namespace ConjModule

variable (K : Type*) {VC : Type*} [CommSemiring K] [Algebra K ℂ] [AddCommGroup VC] [Module ℂ VC]

instance : AddCommGroup (ConjModule VC) := inferInstanceAs (AddCommGroup VC)

/-- The identification of `VC` with `ConjModule VC`. -/
def equiv : VC ≃+ ConjModule VC := AddEquiv.refl _

/-- The conjugate `ℂ`-action on `ConjModule VC`. -/
abbrev module : Module ℂ (ConjModule VC) := Module.compHom VC (starRingEnd ℂ)

attribute [local instance] module

/-- The `K`-action on `ConjModule VC`, restricted from the conjugate `ℂ`-action. -/
abbrev moduleOf : Module K (ConjModule VC) := Module.compHom (ConjModule VC) (algebraMap K ℂ)

attribute [local instance] moduleOf

theorem isScalarTower : IsScalarTower K ℂ (ConjModule VC) where
  smul_assoc k z x := by
    rw [Algebra.smul_def]
    exact mul_smul (algebraMap K ℂ k) z x

end ConjModule

section Conj

variable (K V : Type*) {VC : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [IsScalarTower K ℂ VC] [ScalarExtension K V ℂ VC]

attribute [local instance] ConjModule.module ConjModule.moduleOf ConjModule.isScalarTower

/-- The structure map into `ConjModule VC`; it is `K`-linear since `K → ℂ` factors through `ℝ`. -/
noncomputable def ιConj : V →ₗ[K] ConjModule VC where
  toFun v := ConjModule.equiv (ι K v : VC)
  map_add' _ _ := by simp
  map_smul' k v := by
    change (ι K (k • v) : VC) = starRingEnd ℂ (algebraMap K ℂ k) • (ι K v : VC)
    rw [starRingEnd_algebraMap, algebraMap_smul, map_smul]

/-- Complex conjugation on `VC` as a semilinear map. Use `ComplexModel.conj` instead. -/
noncomputable def conjAux : VC →ₛₗ[starRingEnd ℂ] VC where
  toFun x := ConjModule.equiv.symm ((isBaseChange K V (VC := VC)).lift (ιConj K V) x)
  map_add' _ _ := by simp
  map_smul' z x := by
    rw [LinearMap.map_smul]
    rfl

variable {K V}

@[simp]
theorem conjAux_ι (v : V) : conjAux K V (ι K v : VC) = ι K v := by
  simp only [conjAux, LinearMap.coe_mk, AddHom.coe_mk]
  rw [IsBaseChange.lift_eq]
  rfl

theorem conjAux_unique (σ : VC →ₛₗ[starRingEnd ℂ] VC) (hσ : ∀ v : V, σ (ι K v) = ι K v) :
    σ = conjAux K V := by
  ext x
  refine (isBaseChange K V).inductionOn x (fun v ↦ ?_) (fun s x ih ↦ ?_) (fun x y hx hy ↦ ?_)
  · simp [hσ]
  · rw [map_smulₛₗ, map_smulₛₗ, ih]
  · rw [map_add, map_add, hx, hy]

theorem conjAux_conjAux (x : VC) : conjAux K V (conjAux K V x) = x := by
  refine (isBaseChange K V).inductionOn x (fun v ↦ ?_) (fun s x ih ↦ ?_) (fun x y hx hy ↦ ?_)
  · simp
  · simp [map_smulₛₗ, ih]
  · simp [hx, hy]

variable (K V) in
/-- Complex conjugation on a complex model `VC` of `V`: the unique conjugate-linear map fixing
the image of `V` (`ComplexModel.conj_unique`). It is an involution (`ComplexModel.conj_conj`). -/
noncomputable def conj : VC ≃ₛₗ[starRingEnd ℂ] VC :=
  .ofInvolutive (conjAux K V) conjAux_conjAux

@[simp]
theorem conj_ι (v : V) : conj K V (ι K v : VC) = ι K v :=
  conjAux_ι v

/-- Conjugation is the unique semilinear map fixing the image of `V`. -/
theorem conj_unique (σ : VC →ₛₗ[starRingEnd ℂ] VC) (hσ : ∀ v : V, σ (ι K v) = ι K v) :
    σ = (conj K V).toLinearMap :=
  conjAux_unique σ hσ

/-- Conjugation agrees with any semilinear map fixing the image of `V`. -/
theorem conj_apply_eq (σ : VC →ₛₗ[starRingEnd ℂ] VC) (hσ : ∀ v : V, σ (ι K v) = ι K v)
    (x : VC) : conj K V x = σ x := by
  rw [conj_unique σ hσ]
  rfl

@[simp]
theorem conj_conj (x : VC) : conj K V (conj K V x) = x :=
  conjAux_conjAux x

@[simp]
theorem conj_symm_apply (x : VC) : (conj K V).symm x = conj K V x := by
  rw [LinearEquiv.symm_apply_eq, conj_conj]

/-! ### Maps -/

variable {V' VC' : Type*} [AddCommGroup V'] [Module K V']
  [AddCommGroup VC'] [Module K VC'] [Module ℂ VC'] [IsScalarTower K ℂ VC']
  [ScalarExtension K V' ℂ VC']

/-- A `ℂ`-linear map compatible with `ι` commutes with complex conjugation. -/
theorem map_conj {f : V →ₗ[K] V'} {g : VC →ₗ[ℂ] VC'}
    (hg : ∀ v : V, g (ι K v) = ι K (f v)) (x : VC) :
    g (conj K V x) = conj K V' (g x) := by
  refine (isBaseChange K V).inductionOn x (fun v ↦ ?_) (fun s x ih ↦ ?_) (fun x y hx hy ↦ ?_)
  · simp [hg]
  · simp [map_smulₛₗ, ih]
  · simp [hx, hy]

/-! ### Products -/

/-- Conjugation on a product is componentwise. -/
@[simp]
theorem conj_prod (x : VC × VC') :
    conj K (V × V') x = (conj K V x.1, conj K V' x.2) := by
  refine (isBaseChange K (V × V')).inductionOn x (fun v ↦ ?_) (fun s x ih ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [conj_ι]
    simp only [ι_prod, conj_ι]
  · simp [map_smulₛₗ, ih]
  · simp [hx, hy]

end Conj

end ComplexModel

end
