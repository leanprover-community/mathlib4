/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import Mathlib.AlgebraicTopology.ModelCategory.HomotopyCategory
public import Mathlib.AlgebraicTopology.ModelCategory.Over

/-!
# Weak equivalences are the morphisms which become isomorphisms in the homotopy category

-- Add reference to Hirschhorn 7.8.5

-/

public section

open CategoryTheory

namespace HomotopicalAlgebra

variable {C D : Type*} [Category* C] [Category* D] [ModelCategory C]
  (L : C ⥤ D) [L.IsHomotopyCategory]

lemma exists_leftHomotopyRel_of_isIso
    {X Y : C} [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y]
    (f : X ⟶ Y) (hf : IsIso (L.map f) := by infer_instance) :
    ∃ (g : Y ⟶ X), LeftHomotopyRel (f ≫ g) (𝟙 X) ∧ LeftHomotopyRel (g ≫ f) (𝟙 Y) := by
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization L _ _ (inv (L.map f))
  exact ⟨g, by simp only [LeftHomotopyRel.iff_map_eq L]; cat_disch⟩

lemma exists_rightHomotopyRel_of_isIso
    {X Y : C} [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y]
    (f : X ⟶ Y) (hf : IsIso (L.map f) := by infer_instance) :
    ∃ (g : Y ⟶ X), RightHomotopyRel (f ≫ g) (𝟙 X) ∧ RightHomotopyRel (g ≫ f) (𝟙 Y) := by
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization L _ _ (inv (L.map f))
  exact ⟨g, by simp only [RightHomotopyRel.iff_map_eq L]; cat_disch⟩

lemma strong_deformation_retract_of_isIso
    {X Y : C} [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y]
    (f : X ⟶ Y) [Cofibration f] (_ : IsIso (L.map f) := by infer_instance) :
    ∃ (g : Y ⟶ X) (_ : f ≫ g = 𝟙 X),
      RightHomotopyRel
        (Under.homMk (V := Under.mk (𝟙 X)) g ≫ Under.homMk (V := Under.mk f) f)
        (𝟙 (Under.mk f)) := by
  sorry

lemma weakEquivalence_of_isIso {X Y : C} (f : X ⟶ Y) (hf : IsIso (L.map f) := by infer_instance) :
    WeakEquivalence f := by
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
  obtain ⟨g, hg₁, hg₂⟩ := strong_deformation_retract_of_isIso L f
  rw [← leftHomotopyRel_iff_rightHomotopyRel] at hg₂
  obtain ⟨P, _, ⟨h⟩⟩ := hg₂.exists_good_cylinder
  have Φ := (trivialCofibrations C).factorizationData (fibrations C) f
  let p' : Under.mk Φ.i ⟶ Under.mk f := Under.homMk Φ.p
  obtain ⟨l, h', h₁⟩ :=
    h.covering_homotopy p' (Under.homMk (g ≫ Φ.i) (by simp [reassoc_of% hg₁])) (by cat_disch)
  have r : RetractArrow f Φ.i :=
    { i := Arrow.homMk (𝟙 X) l.right (by simp [dsimp% l.w])
      r := Arrow.homMk (𝟙 X) Φ.p
      retract := by
        ext
        · simp
        · replace h₁ := (Under.forget _).congr_map h₁
          have h₂ := (Under.forget _).congr_map h'.h₁
          have h₃ := (Under.forget _).congr_map h.h₁
          dsimp [p'] at h₁ h₂ h₃
          simp [← reassoc_of% h₂, h₁, h₃] }
  exact r.weakEquivalence

lemma weakEquivalence_iff_isIso {X Y : C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ IsIso (L.map f) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ weakEquivalence_of_isIso L f⟩

open MorphismProperty in
lemma weakEquivalences_eq_inverseImage :
    weakEquivalences C = (isomorphisms D).inverseImage L := by
  ext
  simp [← weakEquivalence_iff, weakEquivalence_iff_isIso L]

end HomotopicalAlgebra
