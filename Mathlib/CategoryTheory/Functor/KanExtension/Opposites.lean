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

open Limits Opposite

variable {C : Type u₁} {D : Type u₂} {H : Type u₃} [Category.{v₁} C] [Category.{v₂} D]
  [Category.{v₃} H] {L : C ⥤ D} {F : C ⥤ H}

/-- The opposite of a left extension of `F` along `L` as a right extension of `F.op` along
`L.op`. -/
@[implicit_reducible, simps! left hom_app]
protected def LeftExtension.op (E : L.LeftExtension F) : L.op.RightExtension F.op :=
  .mk E.right.op ((opComp _ _).inv ≫ NatTrans.op E.hom)

/-- The opposite of a right extension of `F` along `L` as a left extension of `F.op` along
`L.op`. -/
@[implicit_reducible, simps! right hom_app]
protected def RightExtension.op (E : L.RightExtension F) : L.op.LeftExtension F.op :=
  .mk E.left.op (NatTrans.op E.hom)

/-- The left extension of `F` along `L` associated to a right extension of `F.op` along `L.op`. -/
@[implicit_reducible, simps! right hom_app]
protected def RightExtension.unop (E : L.op.RightExtension F.op) : L.LeftExtension F :=
  .mk E.left.unop (NatTrans.unop E.hom)

/-- The right extension of `F` along `L` associated to a left extension of `F.op` along `L.op`. -/
@[implicit_reducible, simps! left hom_app]
protected def LeftExtension.unop (E : L.op.LeftExtension F.op) : L.RightExtension F :=
  .mk E.right.unop (NatTrans.unop E.hom)

variable (L F) in
/-- Left extensions of `F` along `L` are contravariantly equivalent to right extensions of `F.op`
along `L.op`. -/
@[simps]
def LeftExtension.opEquivalence : (L.LeftExtension F)ᵒᵖ ≌ L.op.RightExtension F.op where
  functor.obj E := E.unop.op
  functor.map f := CostructuredArrow.homMk (NatTrans.op f.unop.right) (by
    ext; simp [← dsimp% congr_app (StructuredArrow.w f.unop) _])
  inverse.obj E := .op E.unop
  inverse.map f := .op <| StructuredArrow.homMk (NatTrans.unop f.left) (by
    ext; simp [← dsimp% congr_app (CostructuredArrow.w f) _])
  unitIso := NatIso.ofComponents fun E ↦
    (StructuredArrow.isoMk E.unop.right.opUnopIso).op
  counitIso := NatIso.ofComponents fun E ↦
    CostructuredArrow.isoMk E.left.unopOpIso

variable (L F) in
/-- Right extensions of `F` along `L` are contravariantly equivalent to left extensions of `F.op`
along `L.op`. -/
@[simps]
def RightExtension.opEquivalence : (L.RightExtension F)ᵒᵖ ≌ L.op.LeftExtension F.op where
  functor.obj E := E.unop.op
  functor.map f := StructuredArrow.homMk (NatTrans.op f.unop.left) (by
    ext; simp [← dsimp% congr_app (CostructuredArrow.w f.unop) _])
  inverse.obj E := .op E.unop
  inverse.map f := .op <| CostructuredArrow.homMk (NatTrans.unop f.right) (by
    ext; simp [← dsimp% congr_app (StructuredArrow.w f) _])
  unitIso := NatIso.ofComponents fun E ↦
    (CostructuredArrow.isoMk E.unop.left.opUnopIso).op
  counitIso := NatIso.ofComponents fun E ↦
    StructuredArrow.isoMk E.right.unopOpIso

/-- The cone of `E.op` at `op Y` is the opposite of the cocone of `E` at `Y`. -/
@[simps!]
def LeftExtension.coneAtOpIso (E : L.LeftExtension F) (Y : D) :
    (E.op.coneAt (.op Y)).whisker (costructuredArrowOpEquivalence L Y).functor ≅
      (E.coconeAt Y).op :=
  Cone.ext (Iso.refl _)

/-- The cocone of `E.op` at `op Y` is the opposite of the cone of `E` at `Y`. -/
@[simps!]
def RightExtension.coconeAtOpIso (E : L.RightExtension F) (Y : D) :
    (E.op.coconeAt (.op Y)).whisker (structuredArrowOpEquivalence L Y).functor ≅
      (E.coneAt Y).op :=
  Cocone.ext (Iso.refl _)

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
  equivToOpposite.piCongr E.isPointwiseLeftKanExtensionAtOpEquiv

/-- `E` is a pointwise right Kan extension if and only if `E.op` is a pointwise left Kan
extension. -/
def RightExtension.isPointwiseRightKanExtensionOpEquiv (E : L.RightExtension F) :
    E.IsPointwiseRightKanExtension ≃ E.op.IsPointwiseLeftKanExtension :=
  equivToOpposite.piCongr E.isPointwiseRightKanExtensionAtOpEquiv

lemma isLeftKanExtension_iff_op {F' : D ⥤ H} (α : F ⟶ L ⋙ F') :
    F'.IsLeftKanExtension α ↔ F'.op.IsRightKanExtension ((opComp L F').inv ≫ NatTrans.op α) := by
  have h : (opComp L F').inv ≫ NatTrans.op α = (LeftExtension.mk F' α).op.hom := by cat_disch
  rw [h]
  exact ⟨fun ⟨⟨h⟩⟩ ↦ ⟨⟨(LeftExtension.mk F' α).isUniversalOpEquiv h⟩⟩,
    fun ⟨⟨h⟩⟩ ↦ ⟨⟨(LeftExtension.mk F' α).isUniversalOpEquiv.symm h⟩⟩⟩

lemma isRightKanExtension_iff_op {F' : D ⥤ H} (α : L ⋙ F' ⟶ F) :
    F'.IsRightKanExtension α ↔ F'.op.IsLeftKanExtension (NatTrans.op α ≫ (opComp L F').hom) := by
  have h : NatTrans.op α ≫ (opComp L F').hom = (RightExtension.mk F' α).op.hom := by cat_disch
  rw [h]
  exact ⟨fun ⟨⟨h⟩⟩ ↦ ⟨⟨(RightExtension.mk F' α).isUniversalOpEquiv h⟩⟩,
    fun ⟨⟨h⟩⟩ ↦ ⟨⟨(RightExtension.mk F' α).isUniversalOpEquiv.symm h⟩⟩⟩

instance {F' : D ⥤ H} (α : F ⟶ L ⋙ F') [F'.IsLeftKanExtension α] :
    F'.op.IsRightKanExtension ((opComp L F').inv ≫ NatTrans.op α) :=
  (isLeftKanExtension_iff_op α).mp inferInstance

instance {F' : D ⥤ H} (α : L ⋙ F' ⟶ F) [F'.IsRightKanExtension α] :
    F'.op.IsLeftKanExtension (NatTrans.op α ≫ (opComp L F').hom) :=
  (isRightKanExtension_iff_op α).mp inferInstance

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
  equivToOpposite.forall_congr (hasPointwiseLeftKanExtensionAt_iff_op L F)

lemma hasPointwiseRightKanExtension_iff_op :
    L.HasPointwiseRightKanExtension F ↔ L.op.HasPointwiseLeftKanExtension F.op :=
  equivToOpposite.forall_congr (hasPointwiseRightKanExtensionAt_iff_op L F)

instance [L.HasLeftKanExtension F] : L.op.HasRightKanExtension F.op :=
  (hasLeftKanExtension_iff_op L F).mp inferInstance

instance [L.HasRightKanExtension F] : L.op.HasLeftKanExtension F.op :=
  (hasRightKanExtension_iff_op L F).mp inferInstance

instance (Y : Dᵒᵖ) [L.HasPointwiseLeftKanExtensionAt F Y.unop] :
    L.op.HasPointwiseRightKanExtensionAt F.op Y :=
  (hasPointwiseLeftKanExtensionAt_iff_op L F Y.unop).mp inferInstance

instance (Y : Dᵒᵖ) [L.HasPointwiseRightKanExtensionAt F Y.unop] :
    L.op.HasPointwiseLeftKanExtensionAt F.op Y :=
  (hasPointwiseRightKanExtensionAt_iff_op L F Y.unop).mp inferInstance

end CategoryTheory.Functor
