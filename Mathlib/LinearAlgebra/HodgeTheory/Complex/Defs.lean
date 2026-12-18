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
# Layer 1a: complex mixed Hodge structures with explicit opposite filtration

This file defines `IsComplexMixedHodge`, the layer-1a typeclass for complex mixed Hodge
structures with an **explicit** opposite filtration `F'' : ℤ → Submodule ℂ VC`.

## Main definitions

* `IsComplexMixedHodge K V VC F''` : a `K`-vector space `V` with complex model `VC`,
  weight filtration on `V`, Hodge filtration on `VC`, and an explicit opposite filtration
  `F'' : ℤ → Submodule ℂ VC`, such that the triple `(weightC, F, F'')` is a
  `IsMixedHodgeTriple`.
-/

@[expose] public section

/-- A **complex mixed Hodge structure** with `K`-form: a `K`-vector space `V` with complex
model `VC`, together with weight filtration on `V`, Hodge filtration on `VC`, and an explicit
opposite filtration `F'' : ℤ → Submodule ℂ VC` such that the triple `(weightC, F, F'')` is
a `IsMixedHodgeTriple`. -/
class IsComplexMixedHodge (K V VC : Type*)
    [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    [ComplexModel K V VC] [WeightFiltration K V] [HodgeFiltration VC]
    (F'' : ℤ → Submodule ℂ VC) : Prop where
  /-- The triple `(weightC, F, F'')` satisfies the mixed Hodge structure axioms. -/
  triple : IsMixedHodgeTriple
      (ComplexModel.weightC (K := K) (V := V) (VC := VC))
      (HodgeFiltration.F (VC := VC))
      F''

/-! ### Morphisms -/

section Hom

variable (K V VC V' VC' : Type*) [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [IsScalarTower K ℂ VC] [ComplexModel K V VC] [WeightFiltration K V] [HodgeFiltration VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']
  [IsScalarTower K ℂ VC'] [ComplexModel K V' VC'] [WeightFiltration K V'] [HodgeFiltration VC']
  (F'' : ℤ → Submodule ℂ VC) (G'' : ℤ → Submodule ℂ VC')

/-- A **morphism of complex mixed Hodge structures** (layer 1a): a `K`-linear map together with
its complexification, respecting the weight filtration, the Hodge filtration and the explicit
opposite filtrations `F''` and `G''`.  The complexification is determined by `toLinearMap` (see
`ComplexMixedHodgeHom.ext`); it is stored for definitional control. -/
structure ComplexMixedHodgeHom where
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
  map_F''_le (p : ℤ) : (F'' p).map toComplex ≤ G'' p

namespace ComplexMixedHodgeHom

variable {K V VC V' VC' F'' G''}

theorem toLinearMap_injective :
    Function.Injective
      (toLinearMap : ComplexMixedHodgeHom K V VC V' VC' F'' G'' → V →ₗ[K] V') := by
  rintro ⟨f, g, hg, -, -, -⟩ ⟨f', g', hg', -, -, -⟩ (rfl : f = f')
  obtain rfl : g = g' := ComplexModel.linearMap_ext (K := K) (V := V) fun v ↦ by rw [hg, hg']
  rfl

instance : FunLike (ComplexMixedHodgeHom K V VC V' VC' F'' G'') V V' where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective (DFunLike.coe_injective h)

instance : LinearMapClass (ComplexMixedHodgeHom K V VC V' VC' F'' G'') K V V' where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp]
theorem coe_toLinearMap (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') :
    ⇑f.toLinearMap = f := rfl

@[ext]
theorem ext {f g : ComplexMixedHodgeHom K V VC V' VC' F'' G''} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext _ _ h

/-- Build a morphism from a `K`-linear map, with the complexification `ComplexModel.mapC f`. -/
noncomputable def mk' (f : V →ₗ[K] V')
    (map_weight_le : ∀ k, (WeightFiltration.W (K := K) (V := V) k).map f ≤
      WeightFiltration.W (V := V') k)
    (map_F_le : ∀ p, (HodgeFiltration.F (VC := VC) p).map (ComplexModel.mapC f) ≤
      HodgeFiltration.F (VC := VC') p)
    (map_F''_le : ∀ p, (F'' p).map (ComplexModel.mapC f) ≤ G'' p) :
    ComplexMixedHodgeHom K V VC V' VC' F'' G'' :=
  ⟨f, ComplexModel.mapC f, ComplexModel.mapC_toExt f, map_weight_le, map_F_le, map_F''_le⟩

/-- Replace the underlying maps by propositionally equal ones. -/
def copy (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') (f' : V →ₗ[K] V')
    (hf' : f' = f.toLinearMap) (g' : VC →ₗ[ℂ] VC') (hg' : g' = f.toComplex) :
    ComplexMixedHodgeHom K V VC V' VC' F'' G'' where
  toLinearMap := f'
  toComplex := g'
  toComplex_toExt := hf' ▸ hg' ▸ f.toComplex_toExt
  map_weight_le := hf' ▸ f.map_weight_le
  map_F_le := hg' ▸ f.map_F_le
  map_F''_le := hg' ▸ f.map_F''_le

theorem copy_eq (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') (f' : V →ₗ[K] V')
    (hf' : f' = f.toLinearMap) (g' : VC →ₗ[ℂ] VC') (hg' : g' = f.toComplex) :
    f.copy f' hf' g' hg' = f :=
  toLinearMap_injective hf'

/-- The complexification of a morphism is a morphism of the underlying triples. -/
theorem toIsTripleHom (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') :
    IsTripleHom (ComplexModel.weightC (K := K) (V := V) (VC := VC)) (HodgeFiltration.F (VC := VC))
      F'' (ComplexModel.weightC (K := K) (V := V') (VC := VC')) (HodgeFiltration.F (VC := VC'))
      G'' f.toComplex where
  map_W k := ComplexModel.map_extend_le f.toComplex_toExt (f.map_weight_le k)
  map_F := f.map_F_le
  map_F'' := f.map_F''_le

variable (K V VC F'') in
/-- The identity morphism. -/
def id : ComplexMixedHodgeHom K V VC V VC F'' F'' where
  toLinearMap := .id
  toComplex := .id
  toComplex_toExt _ := rfl
  map_weight_le _ := (Submodule.map_id _).le
  map_F_le _ := (Submodule.map_id _).le
  map_F''_le _ := (Submodule.map_id _).le

@[simp]
theorem coe_id : ⇑(id K V VC F'') = _root_.id := rfl

variable {V'' VC'' : Type*} [AddCommGroup V''] [Module K V''] [AddCommGroup VC'']
  [Module K VC''] [Module ℂ VC''] [IsScalarTower K ℂ VC''] [ComplexModel K V'' VC'']
  [WeightFiltration K V''] [HodgeFiltration VC''] {H'' : ℤ → Submodule ℂ VC''}

/-- Composition of morphisms. -/
def comp (g : ComplexMixedHodgeHom K V' VC' V'' VC'' G'' H'')
    (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') :
    ComplexMixedHodgeHom K V VC V'' VC'' F'' H'' where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  toComplex := g.toComplex ∘ₗ f.toComplex
  toComplex_toExt v := by simp [f.toComplex_toExt, g.toComplex_toExt]
  map_weight_le k := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_weight_le k)).trans (g.map_weight_le k)
  map_F_le p := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_F_le p)).trans (g.map_F_le p)
  map_F''_le p := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_F''_le p)).trans (g.map_F''_le p)

@[simp]
theorem coe_comp (g : ComplexMixedHodgeHom K V' VC' V'' VC'' G'' H'')
    (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') : ⇑(g.comp f) = g ∘ f := rfl

@[simp]
theorem comp_toComplex (g : ComplexMixedHodgeHom K V' VC' V'' VC'' G'' H'')
    (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') :
    (g.comp f).toComplex = g.toComplex ∘ₗ f.toComplex := rfl

end ComplexMixedHodgeHom

end Hom

end
