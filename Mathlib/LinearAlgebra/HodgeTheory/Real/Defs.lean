/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.Complex.Model
public import Mathlib.LinearAlgebra.HodgeTheory.Filtration.Basic
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Defs

/-!
# Layer 1b: real mixed Hodge structures

This file defines `IsMixedHodge`, the layer-1b typeclass for **real mixed Hodge structures**
(over a real field `K`).  The opposite filtration `F''` is derived from the Hodge filtration
via complex conjugation, and is not an explicit parameter.

## Main definitions

* `IsMixedHodge K V VC` : a `K`-vector space `V` with complexification `VC`, weight filtration
  on `V`, and Hodge filtration on `VC`, such that the triple `(weightC, F, conjF)` is a
  `IsMixedHodgeTriple`.  Here `conjF p = conj '' (F p)` is the conjugate Hodge filtration
  derived from the `Complexification` structure.
-/

@[expose] public section

/-- A **real mixed Hodge structure** (over a real field `K`): a `K`-vector space `V` with
complexification `VC`, weight filtration on `V`, and Hodge filtration on `VC`, such that
the triple `(weightC, F, conjF)` is a `IsMixedHodgeTriple`.

The opposite filtration is `conjF p = conj '' (F p)`, where `conj` is the complex conjugation
on `VC` coming from the `Complexification` instance. -/
class IsMixedHodge (K V VC : Type*)
    [Field K] [Algebra K ℝ] [IsScalarTower K ℝ ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    [inst : Complexification K V VC] [WeightFiltration K V] [HodgeFiltration VC] : Prop where
  /-- The triple `(weightC, F, conjF)` satisfies the mixed Hodge structure axioms. -/
  triple : IsMixedHodgeTriple
      (ComplexModel.weightC (K := K) (V := V) (VC := VC))
      (HodgeFiltration.F (VC := VC))
      (Complexification.conjF (inst := inst))

/-! ### Morphisms -/

section Hom

variable (K V VC V' VC' : Type*) [Field K] [Algebra K ℝ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [IsScalarTower K ℂ VC] [inst : Complexification K V VC] [WeightFiltration K V]
  [HodgeFiltration VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']
  [IsScalarTower K ℂ VC'] [inst' : Complexification K V' VC'] [WeightFiltration K V']
  [HodgeFiltration VC']

/-- A **morphism of mixed Hodge structures** (layer 1b): a `K`-linear map together with its
complexification, respecting the weight and Hodge filtrations.  The complexification is
determined by `toLinearMap` (see `MixedHodgeHom.ext`); it is stored for definitional control.
Compatibility with the conjugate filtration is the theorem `MixedHodgeHom.map_conjF_le`. -/
structure MixedHodgeHom where
  /-- The underlying `K`-linear map. -/
  toLinearMap : V →ₗ[K] V'
  /-- The complexified map. -/
  toComplex : VC →ₗ[ℂ] VC'
  toComplex_toExt (v : V) : toComplex (ScalarExtension.toExt (A := K) (B := ℂ) v) =
    ScalarExtension.toExt (A := K) (B := ℂ) (toLinearMap v)
  map_weight_le (k : ℤ) :
    (WeightFiltration.W (K := K) (V := V) k).map toLinearMap ≤ WeightFiltration.W (V := V') k
  map_F_le (p : ℤ) :
    (HodgeFiltration.F (VC := VC) p).map toComplex ≤ HodgeFiltration.F (VC := VC') p

namespace MixedHodgeHom

variable {K V VC V' VC'}

theorem toLinearMap_injective :
    Function.Injective (toLinearMap : MixedHodgeHom K V VC V' VC' → V →ₗ[K] V') := by
  rintro ⟨f, g, hg, -, -⟩ ⟨f', g', hg', -, -⟩ (rfl : f = f')
  obtain rfl : g = g' := ComplexModel.linearMap_ext (K := K) (V := V) fun v ↦ by rw [hg, hg']
  rfl

instance : FunLike (MixedHodgeHom K V VC V' VC') V V' where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective (DFunLike.coe_injective h)

instance : LinearMapClass (MixedHodgeHom K V VC V' VC') K V V' where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp]
theorem coe_toLinearMap (f : MixedHodgeHom K V VC V' VC') : ⇑f.toLinearMap = f := rfl

@[ext]
theorem ext {f g : MixedHodgeHom K V VC V' VC'} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext _ _ h

/-- Build a morphism from a `K`-linear map, with the complexification `ComplexModel.mapC f`. -/
noncomputable def mk' (f : V →ₗ[K] V')
    (map_weight_le : ∀ k, (WeightFiltration.W (K := K) (V := V) k).map f ≤
      WeightFiltration.W (V := V') k)
    (map_F_le : ∀ p, (HodgeFiltration.F (VC := VC) p).map (ComplexModel.mapC f) ≤
      HodgeFiltration.F (VC := VC') p) :
    MixedHodgeHom K V VC V' VC' :=
  ⟨f, ComplexModel.mapC f, ComplexModel.mapC_toExt f, map_weight_le, map_F_le⟩

/-- Replace the underlying maps by propositionally equal ones. -/
def copy (f : MixedHodgeHom K V VC V' VC') (f' : V →ₗ[K] V') (hf' : f' = f.toLinearMap)
    (g' : VC →ₗ[ℂ] VC') (hg' : g' = f.toComplex) : MixedHodgeHom K V VC V' VC' where
  toLinearMap := f'
  toComplex := g'
  toComplex_toExt := hf' ▸ hg' ▸ f.toComplex_toExt
  map_weight_le := hf' ▸ f.map_weight_le
  map_F_le := hg' ▸ f.map_F_le

theorem copy_eq (f : MixedHodgeHom K V VC V' VC') (f' : V →ₗ[K] V') (hf' : f' = f.toLinearMap)
    (g' : VC →ₗ[ℂ] VC') (hg' : g' = f.toComplex) : f.copy f' hf' g' hg' = f :=
  toLinearMap_injective hf'

/-- A morphism of mixed Hodge structures respects the conjugate Hodge filtrations. -/
theorem map_conjF_le (f : MixedHodgeHom K V VC V' VC') (p : ℤ) :
    (Complexification.conjF (inst := inst) p).map f.toComplex ≤
      Complexification.conjF (inst := inst') p :=
  Complexification.map_conjF_le f.toComplex_toExt (f.map_F_le p)

/-- The complexification of a morphism is a morphism of the underlying triples. -/
theorem toIsTripleHom (f : MixedHodgeHom K V VC V' VC') :
    IsTripleHom (ComplexModel.weightC (K := K) (V := V) (VC := VC)) (HodgeFiltration.F (VC := VC))
      (Complexification.conjF (inst := inst))
      (ComplexModel.weightC (K := K) (V := V') (VC := VC')) (HodgeFiltration.F (VC := VC'))
      (Complexification.conjF (inst := inst')) f.toComplex where
  map_W k := ComplexModel.map_extend_le f.toComplex_toExt (f.map_weight_le k)
  map_F := f.map_F_le
  map_F'' := f.map_conjF_le

variable (K V VC) in
/-- The identity morphism. -/
def id : MixedHodgeHom K V VC V VC where
  toLinearMap := .id
  toComplex := .id
  toComplex_toExt _ := rfl
  map_weight_le _ := (Submodule.map_id _).le
  map_F_le _ := (Submodule.map_id _).le

@[simp]
theorem coe_id : ⇑(id K V VC) = _root_.id := rfl

variable {V'' VC'' : Type*} [AddCommGroup V''] [Module K V''] [AddCommGroup VC'']
  [Module K VC''] [Module ℂ VC''] [IsScalarTower K ℂ VC''] [Complexification K V'' VC'']
  [WeightFiltration K V''] [HodgeFiltration VC'']

/-- Composition of morphisms. -/
def comp (g : MixedHodgeHom K V' VC' V'' VC'') (f : MixedHodgeHom K V VC V' VC') :
    MixedHodgeHom K V VC V'' VC'' where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  toComplex := g.toComplex ∘ₗ f.toComplex
  toComplex_toExt v := by simp [f.toComplex_toExt, g.toComplex_toExt]
  map_weight_le k := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_weight_le k)).trans (g.map_weight_le k)
  map_F_le p := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_F_le p)).trans (g.map_F_le p)

@[simp]
theorem coe_comp (g : MixedHodgeHom K V' VC' V'' VC'') (f : MixedHodgeHom K V VC V' VC') :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp]
theorem comp_toComplex (g : MixedHodgeHom K V' VC' V'' VC'') (f : MixedHodgeHom K V VC V' VC') :
    (g.comp f).toComplex = g.toComplex ∘ₗ f.toComplex := rfl

end MixedHodgeHom

end Hom

end
