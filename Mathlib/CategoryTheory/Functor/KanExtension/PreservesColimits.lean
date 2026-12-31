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
    have hs {X : C} (g : L.obj X ⟶ t.pt) : ∃ (j : J) (f : L.obj X ⟶ K.obj j), f ≫ t.ι.app j = g :=
      (hT X).ι_jointly_surjective g
    refine ⟨.ofExistsUnique fun s ↦ ?_⟩
    let φ (X : C) : (L.obj X ⟶ t.pt) → (F.obj X ⟶ s.pt) := (hT X).desc
      { pt := F.obj X ⟶ s.pt
        ι j f := E.hom.app X ≫ E.right.map f ≫ s.ι.app j
        ι_naturality f := by ext; simp [← s.w f] }
    have hφ {X : C} {j : J} (f : L.obj X ⟶ K.obj j) {g : L.obj X ⟶ t.pt}
        (hg : f ≫ t.ι.app j = g) : φ X g = E.hom.app X ≫ E.right.map f ≫ s.ι.app j :=
      hg ▸ (hT X).fac_apply _ j f
    let α : CostructuredArrow.proj L t.pt ⋙ F ⟶ (Functor.const _).obj s.pt :=
      { app g := φ _ g.hom
        naturality g g' m := by
          obtain ⟨j, f, hf⟩ := hs g'.hom
          simp [hφ f hf, hφ (L.map m.left ≫ f) (g := g.hom) (by simp [hf])] }
    refine existsUnique_of_exists_of_unique
      ⟨(h t.pt).homEquiv.symm α, fun j ↦ (h _).hom_ext' fun X g ↦ ?_⟩
      fun m m' hm hm' ↦ (h _).hom_ext' fun X g ↦ ?_
    · simpa [α, hφ g rfl] using (h t.pt).comp_homEquiv_symm α (.mk (g ≫ t.ι.app j))
    · obtain ⟨j, f, rfl⟩ := hs g
      simp [dsimp% hm j, dsimp% hm' j]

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
