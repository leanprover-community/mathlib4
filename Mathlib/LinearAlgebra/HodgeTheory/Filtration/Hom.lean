/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.HodgeTheory.Filtration.Complexified

/-!
# Morphisms of filtered complex models

A morphism between `K`-vector spaces `V`, `V'` with weight filtrations and complex models
`VC`, `VC'` with Hodge filtrations is a `K`-linear map `V → V'` respecting the weight filtrations
whose complexification `VC → VC'` respects the Hodge filtrations. For real mixed Hodge structures
these are exactly the morphisms of mixed Hodge structures (compatibility with the conjugate
filtrations is automatic, see `MixedHodgeHom.map_conjF_le`); morphisms of complex mixed Hodge
structures (`ComplexMixedHodgeHom`) also respect the opposite filtrations.

## Main definitions

* `MixedHodgeHom K V VC V' VC'` : the morphisms, with the complexified map stored as data.
* `MixedHodgeHom.mk'` : the morphism with complexification `ComplexModel.mapC f`.
* `MixedHodgeHom.id`, `MixedHodgeHom.comp` : identity and composition.

## Implementation notes

The complexified map `toComplex` is determined by `toLinearMap`
(`MixedHodgeHom.toComplex_eq_mapC`, `MixedHodgeHom.toLinearMap_injective`), but is stored so that
concrete constructions can provide a definitionally convenient complexification; use
`MixedHodgeHom.copy` to replace it by a propositionally equal map.
-/

public section

open ComplexModel (ι)

section

variable (K V VC V' VC' : Type*) [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [IsScalarTower K ℂ VC] [ScalarExtension K V ℂ VC] [WeightFiltration K V] [HodgeFiltration VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']
  [IsScalarTower K ℂ VC'] [ScalarExtension K V' ℂ VC'] [WeightFiltration K V'] [HodgeFiltration VC']

/-- A **morphism of mixed Hodge structures**: a `K`-linear map respecting the weight
filtrations, together with its complexification, which respects the Hodge filtrations. -/
structure MixedHodgeHom where
  /-- The underlying `K`-linear map. -/
  toLinearMap : V →ₗ[K] V'
  /-- The complexified map. -/
  toComplex : VC →ₗ[ℂ] VC'
  /-- The complexified map extends `toLinearMap`. -/
  toComplex_ι (v : V) : toComplex (ι K v) = ι K (toLinearMap v)
  /-- The map respects the weight filtrations. -/
  map_W_le (k : ℤ) : (WeightFiltration.W K V k).map toLinearMap ≤ WeightFiltration.W K V' k
  /-- The complexified map respects the Hodge filtrations. -/
  map_F_le (p : ℤ) : (HodgeFiltration.F VC p).map toComplex ≤ HodgeFiltration.F VC' p

end

namespace MixedHodgeHom

attribute [simp] toComplex_ι

variable {K V VC V' VC' V'' VC'' V''' VC''' : Type*} [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [IsScalarTower K ℂ VC] [ScalarExtension K V ℂ VC] [WeightFiltration K V] [HodgeFiltration VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']
  [IsScalarTower K ℂ VC'] [ScalarExtension K V' ℂ VC'] [WeightFiltration K V'] [HodgeFiltration VC']
  [AddCommGroup V''] [Module K V''] [AddCommGroup VC''] [Module K VC''] [Module ℂ VC'']
  [IsScalarTower K ℂ VC''] [ScalarExtension K V'' ℂ VC''] [WeightFiltration K V'']
  [HodgeFiltration VC'']
  [AddCommGroup V'''] [Module K V'''] [AddCommGroup VC'''] [Module K VC'''] [Module ℂ VC''']
  [IsScalarTower K ℂ VC'''] [ScalarExtension K V''' ℂ VC'''] [WeightFiltration K V''']
  [HodgeFiltration VC''']

/-- The complexified map is the `ℂ`-linear extension of the underlying map. -/
theorem toComplex_eq_mapC (f : MixedHodgeHom K V VC V' VC') :
    f.toComplex = ComplexModel.mapC f.toLinearMap :=
  (ScalarExtension.isBaseChange (A := K) (B := ℂ) (M := V) (M' := VC)).algHom_ext _ _
    fun v ↦ by simp

theorem toLinearMap_injective :
    Function.Injective (toLinearMap : MixedHodgeHom K V VC V' VC' → V →ₗ[K] V') := by
  intro f g h
  have hc : f.toComplex = g.toComplex := by rw [toComplex_eq_mapC, toComplex_eq_mapC, h]
  cases f; cases g; cases h; cases hc; rfl

instance : FunLike (MixedHodgeHom K V VC V' VC') V V' where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective (DFunLike.coe_injective h)

instance : LinearMapClass (MixedHodgeHom K V VC V' VC') K V V' where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp]
theorem coe_toLinearMap (f : MixedHodgeHom K V VC V' VC') : ⇑f.toLinearMap = f := rfl

@[simp]
theorem coe_mk (f : V →ₗ[K] V') (g : VC →ₗ[ℂ] VC') (hg hW hF) :
    ⇑(⟨f, g, hg, hW, hF⟩ : MixedHodgeHom K V VC V' VC') = f := rfl

@[ext]
theorem ext {f g : MixedHodgeHom K V VC V' VC'} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext _ _ h

theorem toComplex_apply_ι (f : MixedHodgeHom K V VC V' VC') (v : V) :
    f.toComplex (ι K v) = ι K (f v) :=
  f.toComplex_ι v

/-- The complexified map respects the complexified weight filtrations. -/
theorem map_weightC_le (f : MixedHodgeHom K V VC V' VC') (k : ℤ) :
    (ComplexModel.weightC K V (VC := VC) k).map f.toComplex ≤ ComplexModel.weightC K V' k :=
  ComplexModel.map_weightC_le f.toComplex_ι (f.map_W_le k)

/-- Build a morphism from a `K`-linear map, with the complexification `ComplexModel.mapC f`. -/
@[expose] noncomputable def mk' (f : V →ₗ[K] V')
    (map_W_le : ∀ k, (WeightFiltration.W K V k).map f ≤ WeightFiltration.W K V' k)
    (map_F_le : ∀ p, (HodgeFiltration.F VC p).map (ComplexModel.mapC f) ≤ HodgeFiltration.F VC' p) :
    MixedHodgeHom K V VC V' VC' :=
  ⟨f, ComplexModel.mapC f, ComplexModel.mapC_toExt f, map_W_le, map_F_le⟩

@[simp]
theorem mk'_toLinearMap (f : V →ₗ[K] V') (hW hF) :
    (mk' (VC := VC) (VC' := VC') f hW hF).toLinearMap = f := rfl

@[simp]
theorem mk'_toComplex (f : V →ₗ[K] V') (hW hF) :
    (mk' (VC := VC) (VC' := VC') f hW hF).toComplex = ComplexModel.mapC f := rfl

/-- Replace the underlying maps by propositionally equal ones. -/
@[expose] def copy (f : MixedHodgeHom K V VC V' VC') (f' : V →ₗ[K] V') (hf' : f' = f.toLinearMap)
    (g' : VC →ₗ[ℂ] VC') (hg' : g' = f.toComplex) : MixedHodgeHom K V VC V' VC' where
  toLinearMap := f'
  toComplex := g'
  toComplex_ι := hf' ▸ hg' ▸ f.toComplex_ι
  map_W_le := hf' ▸ f.map_W_le
  map_F_le := hg' ▸ f.map_F_le

@[simp]
theorem coe_copy (f : MixedHodgeHom K V VC V' VC') (f' : V →ₗ[K] V') (hf' : f' = f.toLinearMap)
    (g' : VC →ₗ[ℂ] VC') (hg' : g' = f.toComplex) : ⇑(f.copy f' hf' g' hg') = f' := rfl

theorem copy_eq (f : MixedHodgeHom K V VC V' VC') (f' : V →ₗ[K] V') (hf' : f' = f.toLinearMap)
    (g' : VC →ₗ[ℂ] VC') (hg' : g' = f.toComplex) : f.copy f' hf' g' hg' = f :=
  toLinearMap_injective hf'

variable (K V VC) in
/-- The identity morphism. -/
@[expose] def id : MixedHodgeHom K V VC V VC where
  toLinearMap := .id
  toComplex := .id
  toComplex_ι _ := rfl
  map_W_le _ := (Submodule.map_id _).le
  map_F_le _ := (Submodule.map_id _).le

@[simp]
theorem coe_id : ⇑(id K V VC) = _root_.id := rfl

theorem id_apply (v : V) : id K V VC v = v := rfl

@[simp]
theorem toComplex_id : (id K V VC).toComplex = LinearMap.id := rfl

/-- Composition of morphisms. -/
@[expose] def comp (g : MixedHodgeHom K V' VC' V'' VC'') (f : MixedHodgeHom K V VC V' VC') :
    MixedHodgeHom K V VC V'' VC'' where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  toComplex := g.toComplex ∘ₗ f.toComplex
  toComplex_ι v := by simp
  map_W_le k := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_W_le k)).trans (g.map_W_le k)
  map_F_le p := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_F_le p)).trans (g.map_F_le p)

@[simp]
theorem coe_comp (g : MixedHodgeHom K V' VC' V'' VC'') (f : MixedHodgeHom K V VC V' VC') :
    ⇑(g.comp f) = g ∘ f := rfl

theorem comp_apply (g : MixedHodgeHom K V' VC' V'' VC'') (f : MixedHodgeHom K V VC V' VC')
    (v : V) : g.comp f v = g (f v) := rfl

@[simp]
theorem toComplex_comp (g : MixedHodgeHom K V' VC' V'' VC'') (f : MixedHodgeHom K V VC V' VC') :
    (g.comp f).toComplex = g.toComplex ∘ₗ f.toComplex := rfl

@[simp]
theorem id_comp (f : MixedHodgeHom K V VC V' VC') : (id K V' VC').comp f = f := rfl

@[simp]
theorem comp_id (f : MixedHodgeHom K V VC V' VC') : f.comp (id K V VC) = f := rfl

theorem comp_assoc (h : MixedHodgeHom K V'' VC'' V''' VC''') (g : MixedHodgeHom K V' VC' V'' VC'')
    (f : MixedHodgeHom K V VC V' VC') : (h.comp g).comp f = h.comp (g.comp f) := rfl

end MixedHodgeHom

end
