/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.FunctorCategory.WidePushoutShape
public import Mathlib.AlgebraicTopology.ModelCategory.Instances
public import Mathlib.AlgebraicTopology.ModelCategory.Limits.IsHomotopyColimit
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Homotopy pushout squares

-/

public section

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {C : Type*} [Category* C]
  {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C}

section

variable [CategoryWithWeakEquivalences C] [HasHomotopyColimitsOfShape WalkingSpan C]

/-- A commutative square is a homotopy pushout square (i.e. a homotopy cocartesian
square) if it exhibits the bottom right object as the homotopy colimit of
the span given by the top and left morphisms. -/
structure IsHomotopyPushout (t : X₁ ⟶ X₂) (l : X₁ ⟶ X₃) (r : X₂ ⟶ X₄) (b : X₃ ⟶ X₄) : Prop
    extends CommSq t l r b where
  isHomotopyColimit : IsHomotopyColimit toCommSq.cocone

lemma _root_.CategoryTheory.CommSq.isHomotopyPushout_iff
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : CommSq t l r b) :
    IsHomotopyPushout t l r b ↔ IsHomotopyColimit sq.cocone :=
  ⟨fun h ↦ h.isHomotopyColimit, fun h ↦ { toCommSq := sq, isHomotopyColimit := h }⟩

namespace IsHomotopyPushout

lemma iff_of_weakEquivalences
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : CommSq t l r b)
    {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄} (sq' : CommSq t' l' r' b')
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (f₄ : X₄ ⟶ Y₄)
    (commt : t ≫ f₂ = f₁ ≫ t' := by cat_disch)
    (comml : l ≫ f₃ = f₁ ≫ l' := by cat_disch)
    (commr : r ≫ f₄ = f₂ ≫ r' := by cat_disch)
    (commb : b ≫ f₄ = f₃ ≫ b' := by cat_disch)
    (_ : WeakEquivalence f₁ := by infer_instance)
    (_ : WeakEquivalence f₂ := by infer_instance)
    (_ : WeakEquivalence f₃ := by infer_instance)
    (_ : WeakEquivalence f₄ := by infer_instance) :
    IsHomotopyPushout t l r b ↔ IsHomotopyPushout t' l' r' b' := by
  rw [sq.isHomotopyPushout_iff, sq'.isHomotopyPushout_iff]
  refine IsHomotopyColimit.iff_of_weakEquivalences
    (spanHomMk f₁ f₂ f₃) f₄ ?_ ?_
  · ext (_ | _ | _)
    · simp [← reassoc_of% commt, commr]
    · simp [commr]
    · simp [commb]
  · rw [FunctorCategory.weakEquivalence_iff]
    rintro (_ | _ | _) <;> simpa

lemma of_weakEquivalences
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : IsHomotopyPushout t l r b)
    {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄} (sq' : CommSq t' l' r' b')
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (f₄ : X₄ ⟶ Y₄)
    (commt : t ≫ f₂ = f₁ ≫ t' := by cat_disch)
    (comml : l ≫ f₃ = f₁ ≫ l' := by cat_disch)
    (commr : r ≫ f₄ = f₂ ≫ r' := by cat_disch)
    (commb : b ≫ f₄ = f₃ ≫ b' := by cat_disch)
    (_ : WeakEquivalence f₁ := by infer_instance)
    (_ : WeakEquivalence f₂ := by infer_instance)
    (_ : WeakEquivalence f₃ := by infer_instance)
    (_ : WeakEquivalence f₄ := by infer_instance) :
    IsHomotopyPushout t' l' r' b' := by
  rwa [← iff_of_weakEquivalences sq.toCommSq sq' f₁ f₂ f₃ f₄]

lemma of_weakEquivalences'
    {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}
    (sq' : IsHomotopyPushout t' l' r' b')
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : CommSq t l r b)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (f₄ : X₄ ⟶ Y₄)
    (commt : t ≫ f₂ = f₁ ≫ t' := by cat_disch)
    (comml : l ≫ f₃ = f₁ ≫ l' := by cat_disch)
    (commr : r ≫ f₄ = f₂ ≫ r' := by cat_disch)
    (commb : b ≫ f₄ = f₃ ≫ b' := by cat_disch)
    (_ : WeakEquivalence f₁ := by infer_instance)
    (_ : WeakEquivalence f₂ := by infer_instance)
    (_ : WeakEquivalence f₃ := by infer_instance)
    (_ : WeakEquivalence f₄ := by infer_instance) :
    IsHomotopyPushout t l r b := by
  rwa [iff_of_weakEquivalences sq sq'.toCommSq f₁ f₂ f₃ f₄]

lemma of_iso [(weakEquivalences C).RespectsIso]
    [(weakEquivalences C).ContainsIdentities]
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : IsHomotopyPushout t l r b)
    {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (e₃ : X₃ ≅ Y₃) (e₄ : X₄ ≅ Y₄)
    (commt : t ≫ e₂.hom = e₁.hom ≫ t' := by cat_disch)
    (comml : l ≫ e₃.hom = e₁.hom ≫ l' := by cat_disch)
    (commr : r ≫ e₄.hom = e₂.hom ≫ r' := by cat_disch)
    (commb : b ≫ e₄.hom = e₃.hom ≫ b' := by cat_disch) :
    IsHomotopyPushout t' l' r' b' :=
  of_weakEquivalences sq ⟨by
    rw [← cancel_epi e₁.hom, ← reassoc_of% commt, ← commr,
      ← reassoc_of% comml, ← commb, sq.w_assoc]⟩ e₁.hom e₂.hom e₃.hom e₄.hom

lemma of_iso' [(weakEquivalences C).RespectsIso]
    [(weakEquivalences C).ContainsIdentities]
    {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}
    (sq' : IsHomotopyPushout t' l' r' b')
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (e₃ : X₃ ≅ Y₃) (e₄ : X₄ ≅ Y₄)
    (commt : t ≫ e₂.hom = e₁.hom ≫ t' := by cat_disch)
    (comml : l ≫ e₃.hom = e₁.hom ≫ l' := by cat_disch)
    (commr : r ≫ e₄.hom = e₂.hom ≫ r' := by cat_disch)
    (commb : b ≫ e₄.hom = e₃.hom ≫ b' := by cat_disch) :
    IsHomotopyPushout t l r b :=
  of_weakEquivalences' sq' ⟨by
    simp only [Category.assoc, ← cancel_mono e₄.hom, commb, reassoc_of% comml,
      commr, reassoc_of% commt, sq'.w]⟩ e₁.hom e₂.hom e₃.hom e₄.hom

lemma flip [(weakEquivalences C).RespectsIso]
    [(weakEquivalences C).ContainsIdentities]
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsHomotopyPushout t l r b) :
    IsHomotopyPushout l t b r where
  w := sq.w.symm
  isHomotopyColimit := by
    have := sq.w
    refine (IsHomotopyColimit.iff_of_weakEquivalences
      (by exact spanHomMk (𝟙 _) (𝟙 _) (𝟙 _)) ?_ ?_ ?_ ?_).1
      (sq.isHomotopyColimit.whisker WalkingSpan.flipEquivalence.functor)
    · exact 𝟙 _
    · ext (_ | _ | _) <;> cat_disch
    · rw [FunctorCategory.weakEquivalence_iff]
      rintro (_ | _ | _)
      all_goals
        dsimp
        simp only [spanHomMk_app]
        infer_instance
    · infer_instance

lemma iff_flip
    [(weakEquivalences C).RespectsIso]
    [(weakEquivalences C).ContainsIdentities]
    (t : X₁ ⟶ X₂) (l : X₁ ⟶ X₃) (r : X₂ ⟶ X₄) (b : X₃ ⟶ X₄) :
    IsHomotopyPushout t l r b ↔ IsHomotopyPushout l t b r :=
  ⟨fun sq ↦ sq.flip, fun sq ↦ sq.flip⟩

lemma iff_of_isHomotopyPushout [(weakEquivalences C).IsIsoIff]
    {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}
    (sq' : IsHomotopyPushout t' l' r' b')
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : CommSq t l r b)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (f₄ : X₄ ⟶ Y₄)
    (commt : t ≫ f₂ = f₁ ≫ t' := by cat_disch)
    (comml : l ≫ f₃ = f₁ ≫ l' := by cat_disch)
    (commr : r ≫ f₄ = f₂ ≫ r' := by cat_disch)
    (commb : b ≫ f₄ = f₃ ≫ b' := by cat_disch)
    (_ : WeakEquivalence f₁ := by infer_instance)
    (_ : WeakEquivalence f₂ := by infer_instance)
    (_ : WeakEquivalence f₃ := by infer_instance) :
    IsHomotopyPushout t l r b ↔ WeakEquivalence f₄ := by
  refine ⟨fun sq ↦ sq.isHomotopyColimit.weakEquivalence' sq'.isHomotopyColimit
    (spanHomMk f₁ f₂ f₃) f₄ ?_ ?_, fun _ ↦ of_weakEquivalences' sq' sq f₁ f₂ f₃ f₄⟩
  · ext (_ | _ | _)
    · simp [commr, reassoc_of% commt]
    · cat_disch
    · cat_disch
  · rw [FunctorCategory.weakEquivalence_iff]
    rintro (_ | _ | _) <;> assumption

lemma weakEquivalence [(weakEquivalences C).IsIsoIff]
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : IsHomotopyPushout t l r b)
    {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}
    (sq' : IsHomotopyPushout t' l' r' b')
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (f₄ : X₄ ⟶ Y₄)
    (commt : t ≫ f₂ = f₁ ≫ t' := by cat_disch)
    (comml : l ≫ f₃ = f₁ ≫ l' := by cat_disch)
    (commr : r ≫ f₄ = f₂ ≫ r' := by cat_disch)
    (commb : b ≫ f₄ = f₃ ≫ b' := by cat_disch)
    (_ : WeakEquivalence f₁ := by infer_instance)
    (_ : WeakEquivalence f₂ := by infer_instance)
    (_ : WeakEquivalence f₃ := by infer_instance) :
    WeakEquivalence f₄ := by
  rwa [← iff_of_isHomotopyPushout sq' sq.toCommSq f₁ f₂ f₃ f₄]

lemma iff_of_isHomotopyPushout' [(weakEquivalences C).IsIsoIff]
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : IsHomotopyPushout t l r b)
    {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄} (sq' : CommSq t' l' r' b')
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (f₄ : X₄ ⟶ Y₄)
    (commt : t ≫ f₂ = f₁ ≫ t' := by cat_disch)
    (comml : l ≫ f₃ = f₁ ≫ l' := by cat_disch)
    (commr : r ≫ f₄ = f₂ ≫ r' := by cat_disch)
    (commb : b ≫ f₄ = f₃ ≫ b' := by cat_disch)
    (_ : WeakEquivalence f₁ := by infer_instance)
    (_ : WeakEquivalence f₂ := by infer_instance)
    (_ : WeakEquivalence f₃ := by infer_instance) :
    IsHomotopyPushout t' l' r' b' ↔ WeakEquivalence f₄ := by
  refine ⟨fun h ↦ sq.isHomotopyColimit.weakEquivalence' h.isHomotopyColimit
    (spanHomMk f₁ f₂ f₃) f₄ ?_ ?_, fun _ ↦ of_weakEquivalences sq sq' f₁ f₂ f₃ f₄⟩
  · ext (_ | _ | _)
    · simp [commr, reassoc_of% commt]
    · cat_disch
    · cat_disch
  · rw [FunctorCategory.weakEquivalence_iff]
    rintro (_ | _ | _) <;> assumption

end IsHomotopyPushout

variable (C) in
/-- This typeclass `HasHomotopyPushoutId C` is satisfied when
`IsHomotopyPushout (𝟙 X) f f (𝟙 Y)` holds for any morphism `f : X ⟶ Y`. -/
class HasHomotopyPushoutId : Prop where
  isHomotopyPushout_of_id_fst {X Y : C} (f : X ⟶ Y) :
    IsHomotopyPushout (𝟙 X) f f (𝟙 Y)

namespace IsHomotopyPushout

variable [HasHomotopyPushoutId C]

alias of_id_fst := HasHomotopyPushoutId.isHomotopyPushout_of_id_fst

lemma of_id_snd {X Y : C} (f : X ⟶ Y)
    [(weakEquivalences C).ContainsIdentities] [(weakEquivalences C).RespectsIso] :
    IsHomotopyPushout f (𝟙 X) (𝟙 Y) f :=
  (of_id_fst f).flip

lemma of_horiz_weakEquivalence {X₁ X₂ X₃ X₄ : C}
    [(weakEquivalences C).ContainsIdentities]
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : CommSq t l r b) (_ : WeakEquivalence t := by infer_instance)
    (_ : WeakEquivalence b := by infer_instance) :
    IsHomotopyPushout t l r b := by
  have := sq.w
  exact of_weakEquivalences (of_id_fst l) sq (𝟙 X₁) t (𝟙 X₃) b

lemma of_vert_weakEquivalence {X₁ X₂ X₃ X₄ : C}
    [(weakEquivalences C).ContainsIdentities]
    [(weakEquivalences C).RespectsIso]
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : CommSq t l r b) (_ : WeakEquivalence l := by infer_instance)
    (_ : WeakEquivalence r := by infer_instance) :
    IsHomotopyPushout t l r b :=
  (of_horiz_weakEquivalence sq.flip).flip

end IsHomotopyPushout

variable (C) in
/-- This typeclass `HasHomotopyPushoutComp C` expresses good properties of
homotopy pushout with respect to composition. -/
class HasHomotopyPushoutComp : Prop where
    paste_horiz_iff {X₁ X₂ X₃ X₄ X₅ X₆ : C}
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₄} {m : X₂ ⟶ X₅} {b : X₄ ⟶ X₅}
    (sq : IsHomotopyPushout t l m b)
    {t' : X₂ ⟶ X₃} {r : X₃ ⟶ X₆} {b' : X₅ ⟶ X₆} (sq' : CommSq t' m r b') :
    IsHomotopyPushout (t ≫ t') l r (b ≫ b') ↔ IsHomotopyPushout t' m r b'

lemma HasHomotopyPushoutComp.mk' [(weakEquivalences C).IsIsoIff]
    (H : ∀ ⦃X₁ X₂ X₃ X₄ X₅ X₆ : C⦄ ⦃t : X₁ ⟶ X₂⦄ ⦃l : X₁ ⟶ X₄⦄ ⦃m : X₂ ⟶ X₅⦄ ⦃b : X₄ ⟶ X₅⦄
      (_sq : IsHomotopyPushout t l m b)
      ⦃t' : X₂ ⟶ X₃⦄ ⦃r : X₃ ⟶ X₆⦄ ⦃b' : X₅ ⟶ X₆⦄ (_sq' : CommSq t' m r b'),
      ∃ (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : C) (tY : Y₁ ⟶ Y₂) (tY' : Y₂ ⟶ Y₃)
        (lY : Y₁ ⟶ Y₄) (mY : Y₂ ⟶ Y₅) (rY : Y₃ ⟶ Y₆) (bY : Y₄ ⟶ Y₅) (bY' : Y₅ ⟶ Y₆)
        (_sqY : IsHomotopyPushout tY lY mY bY) (_sqY' : IsHomotopyPushout tY' mY rY bY')
        (_sqY'' : IsHomotopyPushout (tY ≫ tY') lY rY (bY ≫ bY'))
        (f₁ : Y₁ ⟶ X₁) (f₂ : Y₂ ⟶ X₂) (f₃ : Y₃ ⟶ X₃) (f₄ : Y₄ ⟶ X₄) (f₅ : Y₅ ⟶ X₅) (f₆ : Y₆ ⟶ X₆),
        WeakEquivalence f₁ ∧ WeakEquivalence f₂ ∧ WeakEquivalence f₃ ∧ WeakEquivalence f₄ ∧
        tY ≫ f₂ = f₁ ≫ t ∧ tY' ≫ f₃ = f₂ ≫ t' ∧
        lY ≫ f₄ = f₁ ≫ l ∧ mY ≫ f₅ = f₂ ≫ m ∧ rY ≫ f₆ = f₃ ≫ r ∧
        bY ≫ f₅ = f₄ ≫ b ∧ bY' ≫ f₆ = f₅ ≫ b') :
    HasHomotopyPushoutComp C where
  paste_horiz_iff {X₁ X₂ X₃ X₄ X₅ X₆ t l m b} sq t' r b' sq' := by
    specialize H sq sq'
    obtain ⟨Y₁, Y₂, Y₃, Y₄, Y₅, Y₆, tY, tY', lY, mY, rY, bY, bY', sqY, sqY', sqY'',
        f₁, f₂, f₃, f₄, f₅, f₆, _, _, _, _,
        commt, commt', comml, commm, commr, commb, commb'⟩ := H
    have := sqY.weakEquivalence sq f₁ f₂ f₄ f₅
    rw [sqY'.iff_of_isHomotopyPushout' sq' f₂ f₃ f₅ f₆,
      sqY''.iff_of_isHomotopyPushout' (sq.toCommSq.horiz_comp sq') f₁ f₃ f₄ f₆
        (by simp [commt', reassoc_of% commt]) comml commr (by simp [commb', reassoc_of% commb])]

namespace IsHomotopyPushout

alias paste_horiz_iff := HasHomotopyPushoutComp.paste_horiz_iff

variable [HasHomotopyPushoutComp C]

lemma paste_horiz {X₁ X₂ X₃ X₄ X₅ X₆ : C}
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₄} {m : X₂ ⟶ X₅} {b : X₄ ⟶ X₅}
    (sq : IsHomotopyPushout t l m b)
    {t' : X₂ ⟶ X₃} {r : X₃ ⟶ X₆} {b' : X₅ ⟶ X₆}
    (sq' : IsHomotopyPushout t' m r b') :
    IsHomotopyPushout (t ≫ t') l r (b ≫ b') := by
  rwa [paste_horiz_iff sq sq'.toCommSq]

lemma of_left {X₁ X₂ X₃ X₄ X₅ X₆ : C}
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₄} {b : X₄ ⟶ X₅}
    {t' : X₂ ⟶ X₃} {r : X₃ ⟶ X₆} {b' : X₅ ⟶ X₆}
    (sq'' : IsHomotopyPushout (t ≫ t') l r (b ≫ b'))
    {m : X₂ ⟶ X₅} (sq' : CommSq t' m r b')
    (sq : IsHomotopyPushout t l m b) :
    IsHomotopyPushout t' m r b' := by
  rwa [← paste_horiz_iff sq sq']

lemma paste_vert_iff [(weakEquivalences C).ContainsIdentities] [(weakEquivalences C).RespectsIso]
    {X₁ X₂ X₃ X₄ X₅ X₆ : C}
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {m : X₃ ⟶ X₄}
    (sq : IsHomotopyPushout t l r m)
    {l' : X₃ ⟶ X₅} {r' : X₄ ⟶ X₆} {b : X₅ ⟶ X₆} (sq' : CommSq m l' r' b) :
    IsHomotopyPushout t (l ≫ l') (r ≫ r') b ↔ IsHomotopyPushout m l' r' b := by
  rw [iff_flip t, iff_flip m, paste_horiz_iff sq.flip sq'.flip]

end IsHomotopyPushout

end

section ModelCategory

variable [ModelCategory C]

attribute [local instance] FunctorCategory.projectiveModelStructure.modelCategory

example : HasHomotopyColimitsOfShape WalkingSpan C := inferInstance

namespace IsHomotopyPushout

lemma _root_.CategoryTheory.IsPushout.isHomotopyPushout
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    [IsCofibrant X₁] [Cofibration t] [Cofibration l]
    (sq : IsPushout t l r b) :
    IsHomotopyPushout t l r b where
  w := sq.w
  isHomotopyColimit := .of_isColimit sq.isColimit

alias of_isPushout := IsPushout.isHomotopyPushout

instance : HasHomotopyPushoutId C where
  isHomotopyPushout_of_id_fst {X Y} f := by
    wlog h : IsCofibrant X ∧ Cofibration f generalizing X Y
    · obtain ⟨X', _, i, _, _⟩ := CofibrantObject.HoCat.exists_resolution X
      let α := (cofibrations C).factorizationData (trivialFibrations C) (i ≫ f)
      exact (this α.i ⟨inferInstance, inferInstance⟩).of_weakEquivalences { } i i α.p α.p
    · obtain ⟨_, _⟩ := h
      exact .of_isPushout (.id_horiz f)

instance : HasHomotopyPushoutComp C :=
  .mk' (fun X₁ X₂ X₃ X₄ X₅ X₆ t l m b sq t' r b' sq' ↦ by
    obtain ⟨Y₁, _, f₁, _, _⟩ := CofibrantObject.HoCat.exists_resolution X₁
    let α := (cofibrations C).factorizationData (trivialFibrations C) (f₁ ≫ l)
    let β := (cofibrations C).factorizationData (trivialFibrations C) (f₁ ≫ t)
    let γ := (cofibrations C).factorizationData (trivialFibrations C) (β.p ≫ t')
    have := isCofibrant_of_cofibration β.i
    exact ⟨Y₁, β.Z, γ.Z, α.Z, pushout β.i α.i, pushout γ.i (pushout.inl β.i α.i),
      β.i, γ.i, α.i, pushout.inl _ _, pushout.inl _ _, pushout.inr _ _, pushout.inr _ _,
      (IsPushout.of_hasPushout β.i α.i).isHomotopyPushout,
      (IsPushout.of_hasPushout _ _).isHomotopyPushout,
      ((IsPushout.of_hasPushout β.i α.i).paste_horiz
        (IsPushout.of_hasPushout _ _)).isHomotopyPushout,
      f₁, β.p, γ.p, α.p, pushout.desc (β.p ≫ m) (α.p ≫ b) (by simp [sq.w]),
      pushout.desc (γ.p ≫ r) (pushout.desc (β.p ≫ m ≫ b') (α.p ≫ b ≫ b')
        (by simp [sq.w_assoc])) (by simp [sq'.w]),
      inferInstance, inferInstance, inferInstance, inferInstance, by cat_disch⟩)

end IsHomotopyPushout

end ModelCategory

end HomotopicalAlgebra
