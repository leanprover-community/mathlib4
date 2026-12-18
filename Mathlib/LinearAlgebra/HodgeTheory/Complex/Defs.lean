/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.HodgeTheory.Hom
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Defs

/-!
# Complex mixed Hodge structures with a `K`-form of the weight filtration

A complex mixed Hodge structure in the sense of Deligne consists of a weight filtration and two
decreasing filtrations `F`, `F''` on a complex vector space satisfying the opposition axioms of
`IsMixedHodgeTriple`. Here the weight filtration is defined over a field `K` with `K → ℂ`, i.e. it
comes from a weight filtration on a `K`-vector space `V` with complexification `VC`; the
opposite filtration `F''` is an explicit parameter. For `K → ℝ` and `F''` the conjugate of `F`
these are the mixed Hodge structures of `IsMixedHodge`.

## Main definitions

* `IsComplexMixedHodge K V VC F''` : the triple $(W_ℂ, F, F'')$ satisfies the axioms.
* `ComplexMixedHodgeHom K V VC V' VC' F'' G''` : morphisms, which in addition to the conditions
  of `MixedHodgeHom` respect the opposite filtrations.

## Implementation notes

No finiteness hypothesis is imposed on `V`. Mixed Hodge structures in the literature are finite
dimensional; results that need this (for instance about duals) assume `FiniteDimensional`.

## References

* [P. Deligne, *Théorie de Hodge II*, §1.2][deligne_hodge2]
-/

public section

open Module.BaseChange (ι isBaseChange)

/-- A **complex mixed Hodge structure** with a `K`-form of the weight filtration: a `K`-vector
space `V` with complexification `VC`, weight filtration on `V`, Hodge filtration on `VC`, and an
explicit opposite filtration `F'' : ℤ → Submodule ℂ VC`, such that $(W_ℂ, F, F'')$ is a
mixed Hodge triple. -/
class IsComplexMixedHodge (K V VC : Type*) [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    [Module.BaseChange K V ℂ VC] [WeightFiltration K V] [HodgeFiltration VC]
    (F'' : ℤ → Submodule ℂ VC) : Prop where
  /-- The triple $(W_ℂ, F, F'')$ satisfies the mixed Hodge structure axioms. -/
  triple : IsMixedHodgeTriple (WeightFiltration.WC K V VC) (HodgeFiltration.F VC) F''

/-- The triple $(W_ℂ, F, F'')$ of a complex mixed Hodge structure is a mixed Hodge triple. -/
theorem IsComplexMixedHodge.isMixedHodgeTriple (K V VC : Type*) [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    [Module.BaseChange K V ℂ VC] [WeightFiltration K V] [HodgeFiltration VC]
    (F'' : ℤ → Submodule ℂ VC) [h : IsComplexMixedHodge K V VC F''] :
    IsMixedHodgeTriple (WeightFiltration.WC K V VC) (HodgeFiltration.F VC) F'' :=
  h.triple

/-! ### Morphisms -/

section

variable (K V VC V' VC' : Type*) [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [IsScalarTower K ℂ VC] [Module.BaseChange K V ℂ VC] [WeightFiltration K V] [HodgeFiltration VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']
  [IsScalarTower K ℂ VC'] [Module.BaseChange K V' ℂ VC'] [WeightFiltration K V']
  [HodgeFiltration VC']
  (F'' : ℤ → Submodule ℂ VC) (G'' : ℤ → Submodule ℂ VC')

/-- A **morphism of complex mixed Hodge structures**: a morphism of the underlying weight and
Hodge filtrations whose complexification also respects the opposite filtrations. -/
structure ComplexMixedHodgeHom extends MixedHodgeHom K V VC V' VC' where
  /-- The complexified map respects the opposite filtrations. -/
  map_F''_le (p : ℤ) : (F'' p).map toComplex ≤ G'' p

end

namespace ComplexMixedHodgeHom

variable {K V VC V' VC' V'' VC'' : Type*} [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [IsScalarTower K ℂ VC] [Module.BaseChange K V ℂ VC] [WeightFiltration K V] [HodgeFiltration VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']
  [IsScalarTower K ℂ VC'] [Module.BaseChange K V' ℂ VC'] [WeightFiltration K V']
  [HodgeFiltration VC']
  [AddCommGroup V''] [Module K V''] [AddCommGroup VC''] [Module K VC''] [Module ℂ VC'']
  [IsScalarTower K ℂ VC''] [Module.BaseChange K V'' ℂ VC''] [WeightFiltration K V'']
  [HodgeFiltration VC'']
  {F'' : ℤ → Submodule ℂ VC} {G'' : ℤ → Submodule ℂ VC'} {H'' : ℤ → Submodule ℂ VC''}

theorem toMixedHodgeHom_injective :
    Function.Injective
      (toMixedHodgeHom : ComplexMixedHodgeHom K V VC V' VC' F'' G'' → MixedHodgeHom _ _ _ _ _) := by
  rintro ⟨f, -⟩ ⟨g, -⟩ (rfl : f = g)
  rfl

instance : FunLike (ComplexMixedHodgeHom K V VC V' VC' F'' G'') V V' where
  coe f := f.toMixedHodgeHom
  coe_injective _ _ h := toMixedHodgeHom_injective (DFunLike.coe_injective h)

instance : LinearMapClass (ComplexMixedHodgeHom K V VC V' VC' F'' G'') K V V' where
  map_add f := map_add f.toMixedHodgeHom
  map_smulₛₗ f := map_smul f.toMixedHodgeHom

@[simp]
theorem coe_toMixedHodgeHom (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') :
    ⇑f.toMixedHodgeHom = f := rfl

@[simp]
theorem coe_mk (f : MixedHodgeHom K V VC V' VC') (h) :
    ⇑(⟨f, h⟩ : ComplexMixedHodgeHom K V VC V' VC' F'' G'') = f := rfl

@[ext]
theorem ext {f g : ComplexMixedHodgeHom K V VC V' VC' F'' G''} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext _ _ h

/-- The complexification of a morphism is a morphism of the underlying triples. -/
theorem isTripleHom_toComplex (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') :
    IsTripleHom (WeightFiltration.WC K V VC) (HodgeFiltration.F VC) F''
      (WeightFiltration.WC K V' VC') (HodgeFiltration.F VC') G'' f.toComplex where
  map_W_le := f.map_WC_le
  map_F_le := f.map_F_le
  map_F''_le := f.map_F''_le

/-- Build a morphism from a `K`-linear map, with complexification its `ℂ`-linear extension. -/
noncomputable def mk' (f : V →ₗ[K] V')
    (map_W_le : ∀ k, (WeightFiltration.W K V k).map f ≤ WeightFiltration.W K V' k)
    (map_F_le : ∀ p,
      (HodgeFiltration.F VC p).map ((isBaseChange K V ℂ VC).lift (ι K ℂ ∘ₗ f)) ≤
        HodgeFiltration.F VC' p)
    (map_F''_le : ∀ p, (F'' p).map ((isBaseChange K V ℂ VC).lift (ι K ℂ ∘ₗ f)) ≤ G'' p) :
    ComplexMixedHodgeHom K V VC V' VC' F'' G'' :=
  ⟨.mk' f map_W_le map_F_le, fun p ↦ by rw [MixedHodgeHom.toComplex_mk']; exact map_F''_le p⟩

@[simp]
theorem toMixedHodgeHom_mk' (f : V →ₗ[K] V') (hW hF hF'') :
    (mk' (F'' := F'') (G'' := G'') f hW hF hF'').toMixedHodgeHom = .mk' f hW hF := (rfl)

@[simp]
theorem coe_mk' (f : V →ₗ[K] V') (hW hF hF'') :
    ⇑(mk' (F'' := F'') (G'' := G'') f hW hF hF'') = f :=
  MixedHodgeHom.coe_mk' f hW hF

variable (K V VC F'') in
/-- The identity morphism. -/
def id : ComplexMixedHodgeHom K V VC V VC F'' F'' where
  toMixedHodgeHom := .id K V VC
  map_F''_le _ := by rw [MixedHodgeHom.toComplex_id, Submodule.map_id]

@[simp]
theorem toMixedHodgeHom_id : (id K V VC F'').toMixedHodgeHom = .id K V VC := (rfl)

@[simp]
theorem coe_id : ⇑(id K V VC F'') = _root_.id := MixedHodgeHom.coe_id

/-- Composition of morphisms. -/
def comp (g : ComplexMixedHodgeHom K V' VC' V'' VC'' G'' H'')
    (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') :
    ComplexMixedHodgeHom K V VC V'' VC'' F'' H'' where
  toMixedHodgeHom := g.toMixedHodgeHom.comp f.toMixedHodgeHom
  map_F''_le p := by
    rw [MixedHodgeHom.toComplex_comp, Submodule.map_comp]
    exact (Submodule.map_mono (f.map_F''_le p)).trans (g.map_F''_le p)

@[simp]
theorem coe_comp (g : ComplexMixedHodgeHom K V' VC' V'' VC'' G'' H'')
    (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') : ⇑(g.comp f) = g ∘ f :=
  MixedHodgeHom.coe_comp _ _

@[simp]
theorem toMixedHodgeHom_comp (g : ComplexMixedHodgeHom K V' VC' V'' VC'' G'' H'')
    (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') :
    (g.comp f).toMixedHodgeHom = g.toMixedHodgeHom.comp f.toMixedHodgeHom := (rfl)

@[simp]
theorem id_comp (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') : (id K V' VC' G'').comp f = f :=
  toMixedHodgeHom_injective (MixedHodgeHom.id_comp _)

@[simp]
theorem comp_id (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') : f.comp (id K V VC F'') = f :=
  toMixedHodgeHom_injective (MixedHodgeHom.comp_id _)

theorem comp_assoc {V''' VC''' : Type*} [AddCommGroup V'''] [Module K V'''] [AddCommGroup VC''']
    [Module K VC'''] [Module ℂ VC'''] [IsScalarTower K ℂ VC'''] [Module.BaseChange K V''' ℂ VC''']
    [WeightFiltration K V'''] [HodgeFiltration VC'''] {I'' : ℤ → Submodule ℂ VC'''}
    (h : ComplexMixedHodgeHom K V'' VC'' V''' VC''' H'' I'')
    (g : ComplexMixedHodgeHom K V' VC' V'' VC'' G'' H'')
    (f : ComplexMixedHodgeHom K V VC V' VC' F'' G'') : (h.comp g).comp f = h.comp (g.comp f) :=
  toMixedHodgeHom_injective (MixedHodgeHom.comp_assoc _ _ _)

end ComplexMixedHodgeHom

end
