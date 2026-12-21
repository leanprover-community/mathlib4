/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Solution set condition

-/

public section

universe w

namespace CategoryTheory

variable {C : Type*} [Category* C]

namespace ObjectProperty

@[expose]
def solutionSetCondition (P : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∃ (Q : ObjectProperty C), ObjectProperty.Small.{w} Q ∧ Q ≤ P ∧
    ∀ ⦃Y : C⦄ (f : X ⟶ Y) (_ : P Y),
      ∃ (Y' : C) (_ : Q Y') (a : X ⟶ Y') (b : Y' ⟶ Y), a ≫ b = f

namespace solutionSetCondition

variable {P : ObjectProperty C} {X : C} (hX : solutionSetCondition.{w} P X)

def objectProperty : ObjectProperty C := hX.choose

instance small_objectProperty : ObjectProperty.Small.{w} hX.objectProperty := hX.choose_spec.1

lemma objectProperty_le : hX.objectProperty ≤ P := hX.choose_spec.2.1

lemma exists_fac {Y : C} (f : X ⟶ Y) (hY : P Y) :
      ∃ (Y' : C) (_ : hX.objectProperty Y') (a : X ⟶ Y') (b : Y' ⟶ Y), a ≫ b = f :=
  hX.choose_spec.2.2 f hY

end solutionSetCondition

lemma solutionSetCondition_eq_top
    {P : ObjectProperty C} (hP : SolutionSetCondition.{w} P.ι) :
    solutionSetCondition.{w} P = ⊤ := by
  rw [eq_top_iff]
  intro X _
  obtain ⟨ι, Y, f, hf⟩ := hP X
  refine ⟨.ofObj (fun i ↦ (Y i).obj), inferInstance, ?_, fun Z g hZ ↦ ?_⟩
  · rintro _ ⟨i⟩; exact (Y i).property
  · obtain ⟨i, a, rfl⟩ := hf ⟨_, hZ⟩ g
    exact ⟨_, ⟨i⟩, f i, a.hom, rfl⟩

end ObjectProperty

namespace MorphismProperty

def solutionSetCondition (P : MorphismProperty C) : MorphismProperty C :=
  (ObjectProperty.solutionSetCondition.{w} P.objectPropertyArrow).toMorphismProperty

namespace solutionSetCondition

variable {P : MorphismProperty C} {X₁ X₂ : C} {f : X₁ ⟶ X₂} (hf : solutionSetCondition.{w} P f)

def morphismProperty : MorphismProperty C :=
  hf.objectProperty.toMorphismProperty

instance isSmall_morphismProperty :
    MorphismProperty.IsSmall.{w} hf.morphismProperty := by
  dsimp [morphismProperty]
  have := hf.small_objectProperty
  infer_instance

lemma morphismProperty_le : hf.morphismProperty ≤ P := by
  rw [← (objectPropertyArrowOrderIso C).le_iff_le]
  exact hf.objectProperty_le

lemma exists_fac {Y₁ Y₂ : C} {g : Y₁ ⟶ Y₂}
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) (hg : P g) :
    ∃ (Z₁ Z₂ : C) (h : Z₁ ⟶ Z₂) (_ : hf.morphismProperty h)
    (a : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk h)
    (b : CategoryTheory.Arrow.mk h ⟶ CategoryTheory.Arrow.mk g),
    a ≫ b = φ := by
  obtain ⟨Z, hZ, a, b, fac⟩ := ObjectProperty.solutionSetCondition.exists_fac hf φ hg
  exact ⟨_, _, _, hZ, a, b, fac⟩

end solutionSetCondition

end MorphismProperty

end CategoryTheory
