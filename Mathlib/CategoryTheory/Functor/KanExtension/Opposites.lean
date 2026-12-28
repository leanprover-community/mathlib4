/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Opposites of Kan extensions

Let `L : C ⥤ D` and `F : C ⥤ H` be functors. We show that left extensions of `F` along `L` are
contravariantly equivalent to right extensions of `F.op` along `L.op` and vice versa, and that this
is compatible with (pointwise) Kan extensions.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

open Limits

variable {C : Type u₁} {D : Type u₂} {H : Type u₃} [Category.{v₁} C] [Category.{v₂} D]
  [Category.{v₃} H] {L : C ⥤ D} {F : C ⥤ H}

/-- The opposite of a left extension of `F` along `L` as a right extension of `F.op` along
`L.op`. -/
@[simps! left hom_app]
protected def LeftExtension.op (E : L.LeftExtension F) : L.op.RightExtension F.op :=
  .mk E.right.op
    { app X := (E.hom.app X.unop).op
      naturality _ _ f := congr(Quiver.Hom.op $(E.hom.naturality f.unop)).symm }

/-- The opposite of a right extension of `F` along `L` as a left extension of `F.op` along
`L.op`. -/
@[simps! right hom_app]
protected def RightExtension.op (E : L.RightExtension F) : L.op.LeftExtension F.op :=
  .mk E.left.op
    { app X := (E.hom.app X.unop).op
      naturality _ _ f := congr(Quiver.Hom.op $(E.hom.naturality f.unop)).symm }

/-- The left extension of `F` along `L` associated to a right extension of `F.op` along `L.op`. -/
@[simps! right hom_app]
protected def RightExtension.unop (E : L.op.RightExtension F.op) : L.LeftExtension F :=
  .mk E.left.unop
    { app X := (E.hom.app (.op X)).unop
      naturality _ _ f := congr(Quiver.Hom.unop $(E.hom.naturality f.op)).symm }

/-- The right extension of `F` along `L` associated to a left extension of `F.op` along `L.op`. -/
@[simps! left hom_app]
protected def LeftExtension.unop (E : L.op.LeftExtension F.op) : L.RightExtension F :=
  .mk E.right.unop
    { app X := (E.hom.app (.op X)).unop
      naturality _ _ f := congr(Quiver.Hom.unop $(E.hom.naturality f.op)).symm }

variable (L F) in
/-- Left extensions of `F` along `L` are contravariantly equivalent to right extensions of `F.op`
along `L.op`. -/
@[simps]
def LeftExtension.opEquivalence : (L.LeftExtension F)ᵒᵖ ≌ L.op.RightExtension F.op where
  functor :=
    { obj E := E.unop.op
      map f := CostructuredArrow.homMk (NatTrans.op f.unop.right) (by
        ext X
        exact congr($(StructuredArrow.w f.unop).app X.unop)) }
  inverse :=
    { obj E := .op E.unop
      map f := .op <| StructuredArrow.homMk (NatTrans.unop f.left) (by
        ext X
        exact congr(($(CostructuredArrow.w f).app (.op X)).unop)) }
  unitIso := NatIso.ofComponents (fun E ↦
    (StructuredArrow.isoMk (f := E.unop.op.unop) (f' := E.unop) E.unop.right.opUnopIso
      (by ext; exact Category.comp_id _)).op) fun f ↦ Quiver.Hom.unop_inj (by
      ext
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
  counitIso := NatIso.ofComponents (fun E ↦
    CostructuredArrow.isoMk (f := E.unop.op) (f' := E) E.left.unopOpIso
      (by ext; exact Category.comp_id _)) fun f ↦ by
      ext
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  functor_unitIso_comp _ := by
    ext
    exact Category.comp_id _

variable (L F) in
/-- Right extensions of `F` along `L` are contravariantly equivalent to left extensions of `F.op`
along `L.op`. -/
@[simps]
def RightExtension.opEquivalence : (L.RightExtension F)ᵒᵖ ≌ L.op.LeftExtension F.op where
  functor :=
    { obj E := E.unop.op
      map f := StructuredArrow.homMk (NatTrans.op f.unop.left) (by
        ext X
        exact congr($(CostructuredArrow.w f.unop).app X.unop)) }
  inverse :=
    { obj E := .op E.unop
      map f := .op <| CostructuredArrow.homMk (NatTrans.unop f.right) (by
        ext X
        exact congr(($(StructuredArrow.w f).app (.op X)).unop)) }
  unitIso := NatIso.ofComponents (fun E ↦
    (CostructuredArrow.isoMk (f := E.unop.op.unop) (f' := E.unop) E.unop.left.opUnopIso
      (by ext; exact Category.id_comp _)).op) fun f ↦ Quiver.Hom.unop_inj (by
      ext
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
  counitIso := NatIso.ofComponents (fun E ↦
    StructuredArrow.isoMk (f := E.unop.op) (f' := E) E.right.unopOpIso
      (by ext; exact Category.id_comp _)) fun f ↦ by
      ext
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  functor_unitIso_comp _ := by
    ext
    exact Category.comp_id _

/-- The cone of `E.op` at `op Y` is the opposite of the cocone of `E` at `Y`. -/
def LeftExtension.coneAtOpIso (E : L.LeftExtension F) (Y : D) :
    (E.op.coneAt (.op Y)).whisker (costructuredArrowOpEquivalence L Y).functor ≅
      (E.coconeAt Y).op :=
  Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm

/-- The cocone of `E.op` at `op Y` is the opposite of the cone of `E` at `Y`. -/
def RightExtension.coconeAtOpIso (E : L.RightExtension F) (Y : D) :
    (E.op.coconeAt (.op Y)).whisker (structuredArrowOpEquivalence L Y).functor ≅
      (E.coneAt Y).op :=
  Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _

/-- A left extension `E` is universal if and only if `E.op` is. -/
noncomputable def LeftExtension.isUniversalOpEquiv (E : L.LeftExtension F) :
    E.IsUniversal ≃ E.op.IsUniversal :=
  equivOfSubsingletonOfSubsingleton
    (fun h ↦ IsTerminal.isTerminalObj (LeftExtension.opEquivalence L F).functor _
      (terminalOpOfInitial h))
    (fun h ↦ initialUnopOfTerminal (X := .op E)
      (IsTerminal.isTerminalOfObj (LeftExtension.opEquivalence L F).functor _ h))

/-- A right extension `E` is universal if and only if `E.op` is. -/
noncomputable def RightExtension.isUniversalOpEquiv (E : L.RightExtension F) :
    E.IsUniversal ≃ E.op.IsUniversal :=
  equivOfSubsingletonOfSubsingleton
    (fun h ↦ IsInitial.isInitialObj (RightExtension.opEquivalence L F).functor _
      (initialOpOfTerminal h))
    (fun h ↦ terminalUnopOfInitial (X := .op E)
      (IsInitial.isInitialOfObj (RightExtension.opEquivalence L F).functor _ h))

/-- `E` is a pointwise left Kan extension at `Y` if and only if `E.op` is a pointwise right Kan
extension at `op Y`. -/
def LeftExtension.isPointwiseLeftKanExtensionAtOpEquiv (E : L.LeftExtension F) (Y : D) :
    E.IsPointwiseLeftKanExtensionAt Y ≃ E.op.IsPointwiseRightKanExtensionAt (.op Y) :=
  isColimitEquivIsLimitOp.trans <| (IsLimit.equivIsoLimit (E.coneAtOpIso Y)).symm.trans
    (IsLimit.whiskerEquivalenceEquiv (costructuredArrowOpEquivalence L Y)).symm

/-- `E` is a pointwise right Kan extension at `Y` if and only if `E.op` is a pointwise left Kan
extension at `op Y`. -/
def RightExtension.isPointwiseRightKanExtensionAtOpEquiv (E : L.RightExtension F) (Y : D) :
    E.IsPointwiseRightKanExtensionAt Y ≃ E.op.IsPointwiseLeftKanExtensionAt (.op Y) :=
  isLimitEquivIsColimitOp.trans <| (IsColimit.equivIsoColimit (E.coconeAtOpIso Y)).symm.trans
    (IsColimit.whiskerEquivalenceEquiv (structuredArrowOpEquivalence L Y)).symm

/-- `E` is a pointwise left Kan extension if and only if `E.op` is a pointwise right Kan
extension. -/
def LeftExtension.isPointwiseLeftKanExtensionOpEquiv (E : L.LeftExtension F) :
    E.IsPointwiseLeftKanExtension ≃ E.op.IsPointwiseRightKanExtension :=
  equivOfSubsingletonOfSubsingleton
    (fun h Y ↦ E.isPointwiseLeftKanExtensionAtOpEquiv Y.unop (h Y.unop))
    (fun h Y ↦ (E.isPointwiseLeftKanExtensionAtOpEquiv Y).symm (h (.op Y)))

/-- `E` is a pointwise right Kan extension if and only if `E.op` is a pointwise left Kan
extension. -/
def RightExtension.isPointwiseRightKanExtensionOpEquiv (E : L.RightExtension F) :
    E.IsPointwiseRightKanExtension ≃ E.op.IsPointwiseLeftKanExtension :=
  equivOfSubsingletonOfSubsingleton
    (fun h Y ↦ E.isPointwiseRightKanExtensionAtOpEquiv Y.unop (h Y.unop))
    (fun h Y ↦ (E.isPointwiseRightKanExtensionAtOpEquiv Y).symm (h (.op Y)))

lemma isLeftKanExtension_iff_op {F' : D ⥤ H} (α : F ⟶ L ⋙ F') :
    F'.IsLeftKanExtension α ↔ F'.op.IsRightKanExtension (LeftExtension.mk F' α).op.hom :=
  ⟨fun ⟨⟨h⟩⟩ ↦ ⟨⟨(LeftExtension.mk F' α).isUniversalOpEquiv h⟩⟩,
    fun ⟨⟨h⟩⟩ ↦ ⟨⟨(LeftExtension.mk F' α).isUniversalOpEquiv.symm h⟩⟩⟩

lemma isRightKanExtension_iff_op {F' : D ⥤ H} (α : L ⋙ F' ⟶ F) :
    F'.IsRightKanExtension α ↔ F'.op.IsLeftKanExtension (RightExtension.mk F' α).op.hom :=
  ⟨fun ⟨⟨h⟩⟩ ↦ ⟨⟨(RightExtension.mk F' α).isUniversalOpEquiv h⟩⟩,
    fun ⟨⟨h⟩⟩ ↦ ⟨⟨(RightExtension.mk F' α).isUniversalOpEquiv.symm h⟩⟩⟩

variable (L F)

lemma hasLeftKanExtension_iff_op : L.HasLeftKanExtension F ↔ L.op.HasRightKanExtension F.op :=
  ⟨fun _ ↦ (LeftExtension.isUniversalOpEquiv _ initialIsInitial).hasTerminal,
    fun _ ↦ (initialUnopOfTerminal <| IsTerminal.isTerminalObj
      (LeftExtension.opEquivalence L F).inverse _ terminalIsTerminal).hasInitial⟩

lemma hasRightKanExtension_iff_op : L.HasRightKanExtension F ↔ L.op.HasLeftKanExtension F.op :=
  ⟨fun _ ↦ (RightExtension.isUniversalOpEquiv _ terminalIsTerminal).hasInitial,
    fun _ ↦ (terminalUnopOfInitial <| IsInitial.isInitialObj
      (RightExtension.opEquivalence L F).inverse _ initialIsInitial).hasTerminal⟩

lemma hasPointwiseLeftKanExtensionAt_iff_op (Y : D) :
    L.HasPointwiseLeftKanExtensionAt F Y ↔ L.op.HasPointwiseRightKanExtensionAt F.op (.op Y) := by
  let G := (costructuredArrowOpEquivalence L Y).functor ⋙ StructuredArrow.proj (.op Y) L.op ⋙ F.op
  let G' := CostructuredArrow.proj L Y ⋙ F
  refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨⟨_, IsLimit.unop (F := G') (limit.isLimit G)⟩⟩⟩
  have : HasLimit G := ⟨⟨_, (colimit.isColimit G').op⟩⟩
  exact hasLimit_of_equivalence_comp (costructuredArrowOpEquivalence L Y)

lemma hasPointwiseRightKanExtensionAt_iff_op (Y : D) :
    L.HasPointwiseRightKanExtensionAt F Y ↔ L.op.HasPointwiseLeftKanExtensionAt F.op (.op Y) := by
  let G := (structuredArrowOpEquivalence L Y).functor ⋙ CostructuredArrow.proj L.op (.op Y) ⋙ F.op
  let G' := StructuredArrow.proj Y L ⋙ F
  refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨⟨_, IsColimit.unop (F := G') (colimit.isColimit G)⟩⟩⟩
  have : HasColimit G := ⟨⟨_, (limit.isLimit G').op⟩⟩
  exact hasColimit_of_equivalence_comp (structuredArrowOpEquivalence L Y)

lemma hasPointwiseLeftKanExtension_iff_op :
    L.HasPointwiseLeftKanExtension F ↔ L.op.HasPointwiseRightKanExtension F.op :=
  ⟨fun h Y ↦ (hasPointwiseLeftKanExtensionAt_iff_op L F Y.unop).mp (h Y.unop),
    fun h Y ↦ (hasPointwiseLeftKanExtensionAt_iff_op L F Y).mpr (h (.op Y))⟩

lemma hasPointwiseRightKanExtension_iff_op :
    L.HasPointwiseRightKanExtension F ↔ L.op.HasPointwiseLeftKanExtension F.op :=
  ⟨fun h Y ↦ (hasPointwiseRightKanExtensionAt_iff_op L F Y.unop).mp (h Y.unop),
    fun h Y ↦ (hasPointwiseRightKanExtensionAt_iff_op L F Y).mpr (h (.op Y))⟩

end CategoryTheory.Functor
