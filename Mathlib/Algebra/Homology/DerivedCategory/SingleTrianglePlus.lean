/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Short exact sequences and distinguished triangles in the bounded below derived category

If `S : ShortComplex C` is a short exact sequence in an abelian category,
we lift the distinguished triangle in the derived category attached to `S`
as a distinguished triangle in the bounded below derived category.
/-- The (distinguished) triangle in the bounded below derived category of `C` given by a
short exact short complex in `C`. -/

-/

@[expose] public section

open CategoryTheory Pretriangulated

variable {C : Type*} [Category* C]

variable [Abelian C] [HasDerivedCategory C]

namespace CategoryTheory.ShortComplex.ShortExact

variable {S S' : ShortComplex C} (φ : S ⟶ S') (hS : S.ShortExact) (hS' : S'.ShortExact)

/-- The (distinguished) triangle in the bounded below derived category of `C` given by a
short exact short complex in `C`. -/
noncomputable abbrev singleTrianglePlus : Triangle (DerivedCategory.Plus C) :=
  ObjectProperty.liftTriangle _ hS.singleTriangle ⟨0, by dsimp; infer_instance⟩
    ⟨0, by dsimp; infer_instance⟩ ⟨0, by dsimp; infer_instance⟩

lemma singleTrianglePlus_distinguished :
    hS.singleTrianglePlus ∈ distTriang (DerivedCategory.Plus C) :=
  ObjectProperty.liftTriangle_distinguished _ _ _ _ _ hS.singleTriangle_distinguished

/-- The morphism of distinguished triangles in the bounded below derived category
that is induced by a map of short exact sequences of objects of `C`. -/
@[simps, implicit_reducible]
noncomputable def singleTrianglePlus.map : hS.singleTrianglePlus ⟶ hS'.singleTrianglePlus where
  hom₁ := ObjectProperty.homMk ((DerivedCategory.singleFunctor C 0).map φ.τ₁)
  hom₂ := ObjectProperty.homMk ((DerivedCategory.singleFunctor C 0).map φ.τ₂)
  hom₃ := ObjectProperty.homMk ((DerivedCategory.singleFunctor C 0).map φ.τ₃)
  comm₁ := by ext; simp [← Functor.map_comp, φ.comm₁₂]
  comm₂ := by ext; simp [← Functor.map_comp, φ.comm₂₃]
  comm₃ := by
    ext
    dsimp
    rw [Category.assoc, ← dsimp% (singleTriangle.map hS hS' φ).comm₃_assoc]
    congr 1
    symm
    apply DerivedCategory.Plus.ι.commShiftIso_inv_naturality
      ((DerivedCategory.Plus.singleFunctor _ 0).map φ.τ₁)

end CategoryTheory.ShortComplex.ShortExact

end
