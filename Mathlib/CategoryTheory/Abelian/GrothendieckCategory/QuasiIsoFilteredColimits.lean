/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Quasi-isomorphisms are stable under filtered colimits

If `C` is a Grothendieck abelian category, then quasi-isomorphisms between
homological complexes are stable under filtered colimits.

By importing `Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition`,
one may also get that quasi-isomorphisms are stable under transfinite compositions.

-/

public section

universe w

open CategoryTheory Limits MorphismProperty

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  {c : ComplexShape ι} {J : Type w} [SmallCategory J] [IsFiltered J]

lemma quasiIsoAt_of_colimitPresentation_of_isFiltered
    {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι)
    (pK : ColimitPresentation J K) (pL : ColimitPresentation J L) (φ : pK.diag ⟶ pL.diag)
    (h : ∀ (j : J), QuasiIsoAt (φ.app j) i := by infer_instance)
    (hφ : ∀ (j : J), φ.app j ≫ pL.ι.app _ = pK.ι.app _ ≫ f := by cat_disch) :
    QuasiIsoAt f i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (isomorphisms _).colimitsOfShape_le _
    (colimitsOfShape.mk' _ _ _ _
      (isColimitOfPreserves _ pK.isColimit) (isColimitOfPreserves _ pL.isColimit)
      (Functor.whiskerRight φ (homologyFunctor C c i)) (fun j ↦ by dsimp; infer_instance) _
      (by simp [← homologyMap_comp, hφ]))

lemma quasiIso_of_colimitPresentation_of_isFiltered
    {K L : HomologicalComplex C c} (f : K ⟶ L)
    (pK : ColimitPresentation J K) (pL : ColimitPresentation J L) (φ : pK.diag ⟶ pL.diag)
    (h : ∀ (j : J), QuasiIso (φ.app j) := by infer_instance)
    (hφ : ∀ (j : J), φ.app j ≫ pL.ι.app _ = pK.ι.app _ ≫ f := by cat_disch) :
    QuasiIso f where
  quasiIsoAt i := quasiIsoAt_of_colimitPresentation_of_isFiltered f i pK pL φ

instance : IsStableUnderColimitsOfShape (quasiIso C c) J where
  condition _ _ _ _ h₁ h₂ f hf φ hφ :=
    quasiIso_of_colimitPresentation_of_isFiltered φ (.mk _ _ h₁) (.mk _ _ h₂) f hf

instance : IsStableUnderFilteredColimits.{w, w} (quasiIso C c) where

end HomologicalComplex
