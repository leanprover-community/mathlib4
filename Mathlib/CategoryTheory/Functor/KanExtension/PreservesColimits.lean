/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

import Mathlib.CategoryTheory.Functor.KanExtension.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Pointwise Kan extensions preserving colimits

Let `L : C ⥤ D` and `F : C ⥤ H` be functors such that `F` has a pointwise left Kan extension along
`L`. We show that this extension preserves the colimit of `K : J ⥤ D` if `Hom(L.obj X, -)` does for
all `X : C`. For example, if all `L.obj X` are finitely presentable, the extension preserves
filtered colimits.

Dually, a pointwise right Kan extension along `L` preserves the limit of `K : J ⥤ D` if
`Hom(-, L.obj X)` sends it to a colimit for all `X : C`.
-/

public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Functor

open Limits Opposite

variable {C : Type u₁} {D : Type u₂} {H : Type u₃} {J : Type u₄} [Category.{v₁} C] [Category.{v₂} D]
  [Category.{v₃} H] [Category.{v₄} J] {L : C ⥤ D} {F : C ⥤ H}

/-- If `E` is a pointwise left Kan extension along `L` and `Hom(L.obj X, -)` preserves the colimit
of `K` for all `X`, then `E` preserves the colimit of `K`. -/
lemma LeftExtension.IsPointwiseLeftKanExtension.preservesColimit {E : L.LeftExtension F}
    (h : E.IsPointwiseLeftKanExtension) (K : J ⥤ D)
    [∀ X, PreservesColimit K (coyoneda.obj (op (L.obj X)))] :
    PreservesColimit K E.right where
  preserves {t} ht := by
    have hT (X : C) := (Types.isColimit_iff_coconeTypesIsColimit _).mp
      ⟨isColimitOfPreserves (coyoneda.obj (op (L.obj X))) ht⟩
    have hs (X : C) (g : L.obj X ⟶ t.pt) :
        ∃ (j : J) (f : L.obj X ⟶ K.obj j), f ≫ t.ι.app j = g :=
      (hT X).ι_jointly_surjective g
    let c (s : Cocone (K ⋙ E.right)) (X : C) : (K ⋙ coyoneda.obj (op (L.obj X))).CoconeTypes :=
      { pt := F.obj X ⟶ s.pt
        ι j f := E.hom.app X ≫ E.right.map f ≫ s.ι.app j
        ι_naturality f := by
          ext g
          simp [← s.w f] }
    let φ (s : Cocone (K ⋙ E.right)) (X : C) : (L.obj X ⟶ t.pt) → (F.obj X ⟶ s.pt) :=
      (hT X).desc (c s X)
    have hφ (s : Cocone (K ⋙ E.right)) (X : C) (j : J) (f : L.obj X ⟶ K.obj j) :
        φ s X (f ≫ t.ι.app j) = E.hom.app X ≫ E.right.map f ≫ s.ι.app j :=
      (hT X).fac_apply (c s X) j f
    have hφ' (s : Cocone (K ⋙ E.right)) {X Y : C} (m : X ⟶ Y) (g : L.obj Y ⟶ t.pt) :
        F.map m ≫ φ s Y g = φ s X (L.map m ≫ g) := by
      obtain ⟨j, f, rfl⟩ := hs _ g
      rw [← Category.assoc, hφ, hφ]
      simp
    let d (s : Cocone (K ⋙ E.right)) : E.right.obj t.pt ⟶ s.pt :=
      (h t.pt).homEquiv.symm
        { app g := φ s g.left g.hom
          naturality _ _ _ := by simp [hφ'] }
    have hd (s : Cocone (K ⋙ E.right)) (X : C) (g : L.obj X ⟶ t.pt) :
        E.hom.app X ≫ E.right.map g ≫ d s = φ s X g :=
      (h t.pt).comp_homEquiv_symm _ (.mk g)
    exact ⟨{
      desc := d
      fac s j := (h (K.obj j)).hom_ext' fun X g ↦ by
        simpa [hφ] using hd s X (g ≫ t.ι.app j)
      uniq s m hm := (h t.pt).hom_ext' fun X g ↦ by
        obtain ⟨j, f, rfl⟩ := hs _ g
        rw [hd, hφ, ← hm]
        simp }⟩

instance preservesColimit_leftKanExtension [L.HasPointwiseLeftKanExtension F] (K : J ⥤ D)
    [∀ X, PreservesColimit K (coyoneda.obj (op (L.obj X)))] :
    PreservesColimit K (L.leftKanExtension F) :=
  (isPointwiseLeftKanExtensionOfIsLeftKanExtension _
    (L.leftKanExtensionUnit F)).preservesColimit K

instance [L.HasPointwiseLeftKanExtension F]
    [∀ X, PreservesColimitsOfShape J (coyoneda.obj (op (L.obj X)))] :
    PreservesColimitsOfShape J (L.leftKanExtension F) :=
  ⟨inferInstance⟩

instance [∀ F : C ⥤ H, L.HasPointwiseLeftKanExtension F] (K : J ⥤ D)
    [∀ X, PreservesColimit K (coyoneda.obj (op (L.obj X)))] :
    PreservesColimit K (L.lan.obj F) :=
  inferInstanceAs <| PreservesColimit K (L.leftKanExtension F)

instance [∀ F : C ⥤ H, L.HasPointwiseLeftKanExtension F]
    [∀ X, PreservesColimitsOfShape J (coyoneda.obj (op (L.obj X)))] :
    PreservesColimitsOfShape J (L.lan.obj F) :=
  ⟨inferInstance⟩

/-- If `E` is a pointwise right Kan extension along `L` and `Hom(-, L.obj X)` sends the limit of `K`
to a colimit for all `X`, then `E` preserves the limit of `K`. -/
lemma RightExtension.IsPointwiseRightKanExtension.preservesLimit {E : L.RightExtension F}
    (h : E.IsPointwiseRightKanExtension) (K : J ⥤ D)
    [∀ X, PreservesColimit K.op (yoneda.obj (L.obj X))] :
    PreservesLimit K E.left :=
  have (X : Cᵒᵖ) : PreservesColimit K.op (coyoneda.obj (op (L.op.obj X))) :=
    preservesColimit_of_natIso _ (Coyoneda.objOpOp (L.obj X.unop)).symm
  have : PreservesColimit K.op E.left.op :=
    (E.isPointwiseRightKanExtensionOpEquiv h).preservesColimit K.op
  preservesLimit_of_op K E.left

instance preservesLimit_rightKanExtension [L.HasPointwiseRightKanExtension F] (K : J ⥤ D)
    [∀ X, PreservesColimit K.op (yoneda.obj (L.obj X))] :
    PreservesLimit K (L.rightKanExtension F) :=
  (isPointwiseRightKanExtensionOfIsRightKanExtension _
    (L.rightKanExtensionCounit F)).preservesLimit K

instance [L.HasPointwiseRightKanExtension F]
    [∀ X, PreservesColimitsOfShape Jᵒᵖ (yoneda.obj (L.obj X))] :
    PreservesLimitsOfShape J (L.rightKanExtension F) :=
  ⟨inferInstance⟩

instance [∀ F : C ⥤ H, L.HasPointwiseRightKanExtension F] (K : J ⥤ D)
    [∀ X, PreservesColimit K.op (yoneda.obj (L.obj X))] :
    PreservesLimit K (L.ran.obj F) :=
  inferInstanceAs <| PreservesLimit K (L.rightKanExtension F)

instance [∀ F : C ⥤ H, L.HasPointwiseRightKanExtension F]
    [∀ X, PreservesColimitsOfShape Jᵒᵖ (yoneda.obj (L.obj X))] :
    PreservesLimitsOfShape J (L.ran.obj F) :=
  ⟨inferInstance⟩

end CategoryTheory.Functor
