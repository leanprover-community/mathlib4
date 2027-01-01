/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.HomotopyCategory
public import Mathlib.AlgebraicTopology.ModelCategory.RightHomotopy
public import Mathlib.CategoryTheory.Localization.IsIsoIff

import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Weak equivalences are the morphisms which become isomorphisms in the homotopy category

-- Add reference to Hovey Prop. 1.2.8 and 1.2.10 (iv)

-/

public section

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {C D : Type*} [Category* C] [Category* D]

lemma exists_leftHomotopyRel_of_isIso [ModelCategory C] (L : C ⥤ D) [L.IsHomotopyCategory]
    {X Y : C} [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y]
    (f : X ⟶ Y) (hf : IsIso (L.map f) := by infer_instance) :
    ∃ (g : Y ⟶ X), LeftHomotopyRel (f ≫ g) (𝟙 X) ∧ LeftHomotopyRel (g ≫ f) (𝟙 Y) := by
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization L _ _ (inv (L.map f))
  exact ⟨g, by simp only [LeftHomotopyRel.iff_map_eq L]; cat_disch⟩

lemma exists_rightHomotopyRel_of_isIso [ModelCategory C] (L : C ⥤ D) [L.IsHomotopyCategory]
    {X Y : C} [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y]
    (f : X ⟶ Y) (hf : IsIso (L.map f) := by infer_instance) :
    ∃ (g : Y ⟶ X), RightHomotopyRel (f ≫ g) (𝟙 X) ∧ RightHomotopyRel (g ≫ f) (𝟙 Y) := by
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization L _ _ (inv (L.map f))
  exact ⟨g, by simp only [RightHomotopyRel.iff_map_eq L]; cat_disch⟩

instance [ModelCategory C] : (weakEquivalences C).IsIsoIff := by
  let L := (weakEquivalences C).Q
  rw [(weakEquivalences C).isIsoIff_iff L]
  intro X Y f hf
  simp only [MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff] at hf
  rw [← weakEquivalence_iff]
  wlog h : IsCofibrant X ∧ IsFibrant Y generalizing X Y
  · obtain ⟨X', _, p, _, _⟩ := CofibrantObject.HoCat.exists_resolution X
    obtain ⟨Y, _, i, _, _⟩ := FibrantObject.HoCat.exists_resolution Y
    have := this (p ≫ f ≫ i) (by simp only [Functor.map_comp]; infer_instance)
      ⟨inferInstance, inferInstance⟩
    rwa [← weakEquivalence_postcomp_iff _ i, ← weakEquivalence_precomp_iff p]
  obtain ⟨_, _⟩ := h
  wlog h : IsFibrant X ∧ IsCofibrant Y ∧ Cofibration f generalizing X Y with H
  · have Φ := (trivialCofibrations C).factorizationData (fibrations C) f
    have Ψ := (cofibrations C).factorizationData (trivialFibrations C) Φ.p
    have := isCofibrant_of_cofibration Φ.i
    have := isCofibrant_of_cofibration Ψ.i
    have := isFibrant_of_fibration Φ.p
    have := isFibrant_of_fibration Ψ.p
    have := H Ψ.i (by
      simpa [← isIso_comp_left_iff (L.map Φ.i), ← isIso_comp_right_iff _ (L.map Ψ.p),
        ← Functor.map_comp]) inferInstance
        inferInstance ⟨inferInstance, inferInstance, inferInstance⟩
    rw [← Φ.fac, ← Ψ.fac]
    infer_instance
  obtain ⟨_, _, _⟩ := h
  obtain ⟨g, h₁, h₂⟩ := exists_rightHomotopyRel_of_isIso L f
  obtain ⟨P, _, ⟨h₁⟩⟩ := h₁.exists_good_pathObject
  obtain ⟨l, h₃, h₄⟩ := h₁.homotopy_extension f g
  have h₅ : f ≫ l = 𝟙 _ := by simpa using h₄ =≫ P.p₁
  have : WeakEquivalence (l ≫ f) := by
    rw [((h₃.rightHomotopyRel.symm.postcomp f).trans h₂).weakEquivalence_iff]
    infer_instance
  have h₆ : RetractArrow f (l ≫ f) :=
    { i := Arrow.homMk f (𝟙 Y) (by simp [reassoc_of% h₅])
      r := Arrow.homMk l (𝟙 Y) }
  exact h₆.weakEquivalence

variable [CategoryWithWeakEquivalences C] [(weakEquivalences C).IsIsoIff]
  (L : C ⥤ D) [L.IsHomotopyCategory]

lemma weakEquivalence_of_isIso_map
    {X Y : C} (f : X ⟶ Y) (hf : IsIso (L.map f) := by infer_instance) :
    WeakEquivalence f := by
  rwa [(weakEquivalences C).isIso_map_iff L f, ← weakEquivalence_iff] at hf

lemma weakEquivalence_iff_isIso_map {X Y : C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ IsIso (L.map f) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ weakEquivalence_of_isIso_map L f⟩

open MorphismProperty in
lemma weakEquivalences_eq_inverseImage :
    weakEquivalences C = (isomorphisms D).inverseImage L := by
  ext
  simp [← weakEquivalence_iff, weakEquivalence_iff_isIso_map L]

end HomotopicalAlgebra
