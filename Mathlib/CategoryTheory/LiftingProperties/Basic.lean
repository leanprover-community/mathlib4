/-
Copyright (c) 2021 Jakob Scholbach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jakob Scholbach, Joël Riou
-/
module

public import Mathlib.CategoryTheory.Retract

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Lifting properties

This file defines the lifting property of two morphisms in a category and
shows basic properties of this notion.

## Main results

* `HasLiftingProperty`: the definition of the lifting property

## Tags

lifting property

## TODO

1) direct/inverse images, adjunctions

-/

@[expose] public section

universe v

namespace CategoryTheory

open Category

variable {C : Type*} [Category* C] {A B B' X Y Y' : C} (i : A ⟶ B) (i' : B ⟶ B') (p : X ⟶ Y)
  (p' : Y ⟶ Y')

to_dual_name_hint Left Right, A Y, B X, I P

set_option linter.translate.warnInvalid false in
/-- `HasLiftingProperty i p` means that `i` has the left lifting
property with respect to `p`, or equivalently that `p` has
the right lifting property with respect to `i`. -/
@[to_dual self (reorder := A Y, B X, i p)]
class HasLiftingProperty : Prop where
  /-- Unique field expressing that any commutative square built from `f` and `g` has a lift -/
  sq_hasLift : ∀ {f : A ⟶ X} {g : B ⟶ Y} (sq : CommSq f i p g), sq.HasLift

attribute [to_dual self (reorder := A Y, B X, i p, sq_hasLift (f g))] HasLiftingProperty.mk

@[to_dual self]
instance (priority := 100) sq_hasLift_of_hasLiftingProperty {f : A ⟶ X} {g : B ⟶ Y}
    (sq : CommSq f i p g) [hip : HasLiftingProperty i p] : sq.HasLift := hip.sq_hasLift _

namespace HasLiftingProperty

variable {i p}

@[to_dual self]
theorem op (h : HasLiftingProperty i p) : HasLiftingProperty p.op i.op :=
  ⟨fun {f} {g} sq => by
    simp only [CommSq.HasLift.iff_unop, Quiver.Hom.unop_op]
    infer_instance⟩

@[to_dual self]
theorem unop {A B X Y : Cᵒᵖ} {i : A ⟶ B} {p : X ⟶ Y} (h : HasLiftingProperty i p) :
    HasLiftingProperty p.unop i.unop :=
  ⟨fun {f} {g} sq => by
    rw [CommSq.HasLift.iff_op]
    simp only [Quiver.Hom.op_unop]
    infer_instance⟩

@[to_dual self]
theorem iff_op : HasLiftingProperty i p ↔ HasLiftingProperty p.op i.op :=
  ⟨op, unop⟩

@[to_dual self]
theorem iff_unop {A B X Y : Cᵒᵖ} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty i p ↔ HasLiftingProperty p.unop i.unop :=
  ⟨unop, op⟩

variable (i p)

@[to_dual]
instance (priority := 100) of_left_iso [IsIso i] : HasLiftingProperty i p :=
  ⟨fun {f} {g} sq =>
    CommSq.HasLift.mk'
      { l := inv i ≫ f
        fac_left := by simp only [IsIso.hom_inv_id_assoc]
        fac_right := by simp only [sq.w, assoc, IsIso.inv_hom_id_assoc] }⟩

@[to_dual]
instance of_comp_left [HasLiftingProperty i p] [HasLiftingProperty i' p] :
    HasLiftingProperty (i ≫ i') p :=
  ⟨fun {f} {g} sq => by
    have fac := sq.w
    rw [assoc] at fac
    exact
      CommSq.HasLift.mk'
        { l := (CommSq.mk (CommSq.mk fac).fac_right).lift
          fac_left := by simp only [assoc, CommSq.fac_left]
          fac_right := by simp only [CommSq.fac_right] }⟩

@[to_dual (reorder := i i' e p)]
theorem of_arrow_iso_left {A B A' B' X Y : C} {i : A ⟶ B} {i' : A' ⟶ B'}
    (e : Arrow.mk i ≅ Arrow.mk i') (p : X ⟶ Y) [hip : HasLiftingProperty i p] :
    HasLiftingProperty i' p := by
  rw [Arrow.iso_w' e]
  infer_instance

@[to_dual (reorder := i i' e p)]
theorem iff_of_arrow_iso_left {A B A' B' X Y : C} {i : A ⟶ B} {i' : A' ⟶ B'}
    (e : Arrow.mk i ≅ Arrow.mk i') (p : X ⟶ Y) :
    HasLiftingProperty i p ↔ HasLiftingProperty i' p := by
  constructor <;> intro
  exacts [of_arrow_iso_left e p, of_arrow_iso_left e.symm p]

end HasLiftingProperty

@[to_dual]
lemma RetractArrow.rightLiftingProperty
    {X Y Z W X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : RetractArrow f' f) (g : Z ⟶ W) [HasLiftingProperty g f] : HasLiftingProperty g f' where
  sq_hasLift := fun {u v} sq ↦
    have sq' : CommSq (u ≫ h.i.left) g f (v ≫ h.i.right) :=
      ⟨by rw [← sq.w_assoc, Category.assoc, RetractArrow.i_w]⟩
    ⟨⟨{ l := sq'.lift ≫ h.r.left}⟩⟩

namespace Arrow

/-- Given a morphism `φ : f ⟶ g` in the category `Arrow C`, this is an
abbreviation for the `CommSq.LiftStruct` structure for
the square corresponding to `φ`. -/
@[to_dual self]
abbrev LiftStruct {f g : Arrow C} (φ : f ⟶ g) := (CommSq.mk φ.w).LiftStruct

@[to_dual self]
lemma hasLiftingProperty_iff {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty i p ↔
      ∀ (φ : Arrow.mk i ⟶ Arrow.mk p), Nonempty (LiftStruct φ) := by
  constructor
  · intro _ φ
    have sq : CommSq φ.left i p φ.right := CommSq.mk φ.w
    exact ⟨{ l := sq.lift }⟩
  · intro h
    exact ⟨fun {f g} sq ↦ ⟨h (Arrow.homMk f g sq.w)⟩⟩

end Arrow

/-- Given morphisms `i : A ⟶ B`, `p : X ⟶ Y`, `t : A ⟶ X`,
this is the property that a lifting exists for all squares
with `i` on left, `p` on the right and `t` on the top. -/
@[to_dual (rename := t → b) (reorder := i p)
/-- Given morphisms `i : A ⟶ B`, `p : X ⟶ Y`, `b : B ⟶ Y`,
this is the property that a lifting exists for all squares
with `i` on left, `p` on the right and `b` on the bottom. -/]
def HasLiftingPropertyFixedTop (t : A ⟶ X) : Prop :=
  ∀ (b : B ⟶ Y) (sq : CommSq t i p b), sq.HasLift

end CategoryTheory

namespace CategoryTheory

/-- The infix notation `i ⧄ p` denotes that the morphism `i` has the lifting property with respect
to `p`. -/
scoped infix:25 " ⧄ " => HasLiftingProperty

namespace Arrow

variable {C} [Category* C] {f g h : Arrow C} {φ : f ⟶ g} {ψ : g ⟶ h}

/-- Given a `LiftStruct` for a morphism `φ : f ⟶ g` in `Arrow C`, this is the `LiftStruct` for
the composition of `φ` with some composable `Arrow`-morphism `ψ`. -/
@[simps]
def LiftStruct.whiskerRight (hφ : LiftStruct φ) : LiftStruct (φ ≫ ψ) where
  l := hφ.l ≫ ψ.left
  fac_left := by simp [reassoc_of% hφ.fac_left]
  fac_right := by simp [reassoc_of% hφ.fac_right]

/-- If we have whiskered a `LiftStruct` on the right by an iso, we can recover the original
`LiftStruct`. -/
@[simps]
noncomputable def LiftStruct.ofWhiskerRightIso
    [IsIso ψ] (hc : LiftStruct (φ ≫ ψ)) : LiftStruct φ where
  l := hc.l ≫ (inv ψ).left
  fac_left := by simp [reassoc_of% hc.fac_left]
  fac_right := by simp [← asIso_inv, reassoc_of% hc.fac_right]; simp

/-- The type of `LiftStruct`s for the composition of `φ` with an iso `ψ` is equivalent to the type
of `LiftStruct`s for `φ`. -/
@[simps]
noncomputable def LiftStruct.whiskerRightIsoEquiv [IsIso ψ] :
    LiftStruct (φ ≫ ψ) ≃ LiftStruct φ where
  toFun := .ofWhiskerRightIso
  invFun := .whiskerRight
  left_inv hφ := by ext; simp
  right_inv hφ := by ext; simp

/-- Given a `LiftStruct` for a morphism `ψ : g ⟶ h` in `Arrow C`, this is the `LiftStruct` for
the composition of some composable `Arrow`-morphism `φ` with `ψ`. -/
@[simps]
def LiftStruct.whiskerLeft (hψ : LiftStruct ψ) : LiftStruct (φ ≫ ψ) where
  l := φ.right ≫ hψ.l
  fac_left := by simp [← w_assoc, hψ.fac_left]
  fac_right := by simp [hψ.fac_right]

/-- If we have whiskered a `LiftStruct` on the left by an iso, we can recover the original
`LiftStruct`. -/
@[simps]
noncomputable def LiftStruct.ofWhiskerLeftIso [IsIso φ]
    (h : LiftStruct (φ ≫ ψ)) : LiftStruct ψ where
  l := (inv φ).right ≫ h.l
  fac_left := by simp [← asIso_inv, ← w_assoc, h.fac_left]; simp
  fac_right := by simp [h.fac_right]

/-- The type of `LiftStruct`s for the composition of an iso `φ` with `ψ` is equivalent to the type
of `LiftStruct`s for `ψ`. -/
@[simps]
noncomputable def LiftStruct.whiskerLeftIsoEquiv [IsIso φ] :
    LiftStruct (φ ≫ ψ) ≃ LiftStruct ψ where
  toFun := .ofWhiskerLeftIso
  invFun := .whiskerLeft
  left_inv hψ := by ext; simp
  right_inv hψ := by ext; simp

end Arrow

end CategoryTheory
