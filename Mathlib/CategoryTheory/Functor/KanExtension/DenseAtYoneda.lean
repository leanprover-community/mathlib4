/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Bhavik Mehta
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.CategoryTheory.Limits.Over

import Mathlib.CategoryTheory.Comma.Presheaf.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The Yoneda embedding is dense

Any presheaf of types is a colimit of representable presheaves.
This is stated in two ways for each of the variants of the
Yoneda embedding (`yoneda`, `uliftYoneda` and `shrinkYoneda`):

* as the fact that for any `P : Cᵒᵖ ⥤ Type _`, there is a colimit
  cocone involving representable presheaves that is indexed by
  the opposite category of the category of elements of `P`,
  see `Functor.Elements.isColimitShrinkYonedaCocone` for the case
  of `shrinkYoneda`.
* when the opposite of the category of elements is replaced by
  categories of costructured arrows for the Yoneda embedding,
  we get definitions like `denseAtShrinkYoneda`, which expresses
  that the Yoneda embedding is a dense functor, a fact which is
  also stated using `Functor.IsDense` instances.

## References

* [nLab: dense subcategory](https://ncatlab.org/nlab/show/dense+subcategory)
* {cite "Kashiwara2006"}[M. Kashiwara, P. Schapira, _Categories and Sheaves_]
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite Limits

variable {C : Type u} [Category.{v} C]

namespace Functor.Elements

/-- The (colimit) cocone which expresses a presheaf `P : Cᵒᵖ ⥤ Type w` as
as a colimit (indexed by `P.Elementsᵒᵖ`) of representable presheaves
(defined using `shrinkYoneda`). -/
@[implicit_reducible, simps]
noncomputable def shrinkYonedaCocone [LocallySmall.{w} C] (P : Cᵒᵖ ⥤ Type w) :
    Cocone ((π P).leftOp ⋙ shrinkYoneda.{w}) where
  pt := P
  ι.app x := shrinkYonedaEquiv.symm x.unop.val
  ι.naturality x y f := by simp [← shrinkYonedaEquiv_symm_map.{w}]

/-- Let `P : Cᵒᵖ ⥤ Type w` be a presheaf. For any `X : Cᵒᵖ`,
the cocone `shrinkYonedaCocone P` becomes colimit after applying
the evaluation functor `(Cᵒᵖ ⥤ Type w) ⥤ Type w` at `X`. -/
@[no_expose]
noncomputable def isColimitShrinkYonedaCoconeObj
    [LocallySmall.{w} C] (P : Cᵒᵖ ⥤ Type w) (X : Cᵒᵖ) :
    IsColimit (((evaluation _ _).obj X).mapCocone (shrinkYonedaCocone.{w} P)) :=
  Nonempty.some (by
    rw [Types.isColimit_iff_coconeTypesIsColimit]
    refine ⟨⟨fun y₁ y₂ hy ↦ ?_, fun x ↦ ?_⟩⟩
    · obtain ⟨⟨Y₁⟩, y₁, rfl⟩ := Functor.ιColimitType_jointly_surjective _ y₁
      obtain ⟨⟨Y₂⟩, y₂, rfl⟩ := Functor.ιColimitType_jointly_surjective _ y₂
      have (Y : P.Elements) (y : (shrinkYoneda.{w}.obj (Y.obj.unop)).obj X) :
          (((π P).leftOp ⋙ shrinkYoneda.{w}) ⋙
            (evaluation _ _).obj X).ιColimitType (op Y) y =
          Functor.ιColimitType _
            (op (elementsMk _ _ (P.map (shrinkYonedaObjObjEquiv y).op Y.val)))
              (by exact shrinkYonedaObjObjEquiv.symm (𝟙 _)) :=
        Functor.ιColimitType_eq_of_map_eq_map _ _ _ (𝟙 _)
          ((homMk ((shrinkYonedaObjObjEquiv y).op) (by simp)).op) (by
              simp [shrinkYoneda_map_app_shrinkYonedaObjObjEquiv_symm])
      rw [this Y₁ y₁, this Y₂ y₂]
      congr 3
    · refine ⟨Functor.ιColimitType _ (op (elementsMk _ _ x))
        (shrinkYonedaObjObjEquiv.symm (𝟙 _)), ?_⟩
      simp [shrinkYonedaEquiv_symm_app_shrinkYonedaObjObjEquiv_symm.{w}])

/-- Any presheaf `P` is a colimit of representable presheaves
(defined using `shrinkYoneda`) indexed by the opposite category of
the category of elements in `P`. -/
@[no_expose]
noncomputable def isColimitShrinkYonedaCocone [LocallySmall.{w} C] (P : Cᵒᵖ ⥤ Type w) :
    IsColimit (shrinkYonedaCocone.{w} P) :=
  evaluationJointlyReflectsColimits _ (isColimitShrinkYonedaCoconeObj.{w} P)

/-- The (colimit) cocone which expresses a presheaf `P : Cᵒᵖ ⥤ Type v` as
as a colimit (indexed by `P.Elementsᵒᵖ`) of representable presheaves
(defined using `yoneda`). -/
@[implicit_reducible, simps]
def yonedaCocone (P : Cᵒᵖ ⥤ Type v) :
    Cocone ((π P).leftOp ⋙ CategoryTheory.yoneda) where
  pt := P
  ι.app x := yonedaEquiv.symm x.unop.val
  ι.naturality x y f := by simp [yonedaEquiv_symm_naturality_left f.unop.hom.unop]

/-- Let `P : Cᵒᵖ ⥤ Type v` be a presheaf. For any `X : Cᵒᵖ`,
the cocone `yonedaCocone P` becomes colimit after applying
the evaluation functor `(Cᵒᵖ ⥤ Type w) ⥤ Type w` at `X`. -/
@[no_expose]
noncomputable def isColimitYonedaCoconeObj (P : Cᵒᵖ ⥤ Type v) (X : Cᵒᵖ) :
    IsColimit (((evaluation _ _).obj X).mapCocone (yonedaCocone P)) := by
  refine (IsColimit.equivOfNatIsoOfIso
    (isoWhiskerRight (isoWhiskerLeft _ shrinkYonedaIsoYoneda) _) _ _ ?_)
    (isColimitShrinkYonedaCoconeObj.{v} P X)
  refine Cocone.ext (Iso.refl _) (fun _ ↦ ?_)
  ext
  simp [shrinkYonedaEquiv_symm_app_shrinkYonedaObjObjEquiv_symm.{v}, yonedaEquiv]

/-- Any presheaf `P` is a colimit of representable presheaves
(defined using `yoneda`) indexed by the opposite category of elements in `P`. -/
@[no_expose]
noncomputable def isColimitYonedaCocone (P : Cᵒᵖ ⥤ Type v) :
    IsColimit (yonedaCocone P) :=
  evaluationJointlyReflectsColimits _ (isColimitYonedaCoconeObj P)

/-- The (colimit) cocone which expresses a presheaf `P : Cᵒᵖ ⥤ Type max w v` as
as a colimit (indexed by `P.Elementsᵒᵖ`) of representable presheaves
(defined using `uliftYoneda`). -/
@[implicit_reducible, simps]
def uliftYonedaCocone (P : Cᵒᵖ ⥤ Type max w v) :
    Cocone ((π P).leftOp ⋙ uliftYoneda.{w}) where
  pt := P
  ι.app x := uliftYonedaEquiv.symm x.unop.val
  ι.naturality x y f := by simp [uliftYonedaEquiv_symm_naturality_left f.unop.hom.unop]

attribute [local implicit_reducible] Equiv.ulift in
/-- Let `P : Cᵒᵖ ⥤ Type max w v` be a presheaf. For any `X : Cᵒᵖ`,
the cocone `uliftYonedaCocone P` becomes colimit after applying
the evaluation functor `(Cᵒᵖ ⥤ Type w) ⥤ Type w` at `X`. -/
@[no_expose]
noncomputable def isColimitUliftYonedaCoconeObj (P : Cᵒᵖ ⥤ Type max w v) (X : Cᵒᵖ) :
    IsColimit (((evaluation _ _).obj X).mapCocone (uliftYonedaCocone.{w} P)) := by
  refine (IsColimit.equivOfNatIsoOfIso
    (isoWhiskerRight (isoWhiskerLeft _ uliftYonedaIsoShrinkYoneda.symm) _) _ _ ?_)
    (isColimitShrinkYonedaCoconeObj.{max w v} P X)
  refine Cocone.ext (Iso.refl _) (fun _ ↦ ?_)
  ext x
  simp [uliftYonedaIsoShrinkYoneda,
    shrinkYonedaEquiv_symm_app_shrinkYonedaObjObjEquiv_symm.{max w v},
    uliftYonedaEquiv, Equiv.ulift]

/-- Any presheaf `P` is a colimit of representable presheaves
(defined using `uliftYoneda`) indexed by the opposite category of elements in `P`. -/
@[no_expose]
noncomputable def isColimitUliftYonedaCocone (P : Cᵒᵖ ⥤ Type max w v) :
    IsColimit (uliftYonedaCocone.{w} P) :=
  evaluationJointlyReflectsColimits _ (isColimitUliftYonedaCoconeObj P)

end Functor.Elements

instance [LocallySmall.{w} C] : (shrinkYoneda.{w} (C := C)).IsDense where
  isDenseAt P :=
    ⟨(IsColimit.whiskerEquivalenceEquiv
      (Functor.Elements.costructuredArrowShrinkYonedaEquivalence P)).symm
        (Functor.Elements.isColimitShrinkYonedaCocone.{w} P)⟩

instance : (uliftYoneda.{w} (C := C)).IsDense :=
  .of_iso uliftYonedaIsoShrinkYoneda.symm

instance : (yoneda (C := C)).IsDense :=
  .of_iso uliftYonedaIsoYoneda

/-- When `C` is a locally `w`-small category, the functor `shrinkYoneda : C ⥤ Cᵒᵖ ⥤ Type w`
is dense at any `P : Cᵒᵖ ⥤ Type w`: the presheaf `P` identifies to the colimit
of the canonical cocone of representable presheaves indexed by the
category `CostructuredArrow shrinkYoneda P`. -/
@[no_expose]
noncomputable def denseAtShrinkYoneda [LocallySmall.{w} C] (P : Cᵒᵖ ⥤ Type w) :
    shrinkYoneda.DenseAt P :=
  Functor.denseAt _ _

/-- The functor `yoneda : C ⥤ Cᵒᵖ ⥤ Type v` is dense at any `P : Cᵒᵖ ⥤ Type v`:
the presheaf `P` identifies to the colimit of the canonical cocone of representable
presheaves indexed by the category `CostructuredArrow yoneda P`. -/
@[no_expose]
noncomputable def denseAtYoneda (P : Cᵒᵖ ⥤ Type v) : yoneda.DenseAt P :=
  Functor.denseAt _ _

/-- When `C` is a category where morphisms are in `Type v`,
the functor `uliftYoneda.{w} : C ⥤ Cᵒᵖ ⥤ Type max w v` is dense at
any `P : Cᵒᵖ ⥤ Type max w v`: the presheaf `P` identifies to the colimit
of the canonical cocone of representable presheaves indexed by the
category `CostructuredArrow uliftYoneda P`. -/
@[no_expose]
noncomputable def denseAtUliftYoneda (P : Cᵒᵖ ⥤ Type max w v) : uliftYoneda.DenseAt P :=
  Functor.denseAt _ _

/-- Given a functor `F : I ⥤ C`, a cocone `c` on `F ⋙ yoneda : I ⥤ Cᵒᵖ ⥤ Type v₁` induces a
functor `I ⥤ CostructuredArrow yoneda c.pt` which maps `i : I` to the leg
`yoneda.obj (F.obj i) ⟶ c.pt`. If `c` is a colimit cocone, then that functor is
final.

Proposition 2.6.3(ii) in {cite "Kashiwara2006"}[Kashiwara–Schapira 2006] -/
theorem Presheaf.final_toCostructuredArrow_comp_pre
    {I : Type v} [SmallCategory I] (F : I ⥤ C)
    {c : Cocone (F ⋙ yoneda)} (hc : IsColimit c) :
    Functor.Final (c.toCostructuredArrow ⋙ CostructuredArrow.pre F yoneda c.pt) := by
  apply Functor.final_of_isTerminal_colimit_comp_yoneda
  suffices IsTerminal (colimit ((c.toCostructuredArrow ⋙ CostructuredArrow.pre F yoneda c.pt) ⋙
      CostructuredArrow.toOver yoneda c.pt)) by
    apply IsTerminal.isTerminalOfObj (overEquivPresheafCostructuredArrow c.pt).inverse
    apply IsTerminal.ofIso this
    refine ?_ ≪≫ (preservesColimitIso (overEquivPresheafCostructuredArrow c.pt).inverse _).symm
    apply HasColimit.isoOfNatIso
    exact Functor.isoWhiskerLeft _
      (CostructuredArrow.toOverCompOverEquivPresheafCostructuredArrow c.pt).isoCompInverse
  let isc := isColimitOfPreserves (Over.forget _)
    (colimit.isColimit ((c.toCostructuredArrow ⋙ CostructuredArrow.pre F yoneda c.pt) ⋙
      CostructuredArrow.toOver yoneda c.pt))
  exact IsTerminal.ofIso Over.mkIdTerminal
    (Over.isoMk (hc.coconePointUniqueUpToIso isc) (hc.hom_ext (fun i ↦ by simp)))

end CategoryTheory
