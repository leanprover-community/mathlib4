/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Filtration.Quotients
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.Order.SuccPred.Archimedean

/-!
# Convergence of filtrations

When we study the convergence of spectral sequences, we may express that
on a certain "stripe" of positions `p + q = n` a spectral sequence converges
to a certain filtered object, i.e. an object `X` equipped with
a filtration `F : Filtration C I`. In order to express the strength of
such a convergence, we introduce a series of typeclasses for `F`:
- `Filtration.IsWeaklyConvergent`: `X` identifies to the colimit of `F.diagram : I ⥤ C`;
- `Filtration.IsConvergent`: `F.IsWeaklyConvergent` holds and the limit of
the objects `F.obj i` for all `i : I` is zero;
- `Filtration.IsStronglyConvergent`: `F.IsWeaklyConvergent` holds and `X` is
the limit over all `i : I` of the cokernel of `F.obj i ⟶ X`.
- `Filtration.IsBounded`: there exists `i : I` such that `F.obj i` is zero
and `j : I` such that `F.ι.app j : F.obj j ⟶ X` is an isomorphism.

In addition to these, we also introduces typeclasses `Filtration.CollapsesAt`
and `Filtration.CollapsesAsSESAt` (`SES` reads as "short exact sequence" here) for the
particular situations of bounded filtrations such that the graded pieces live in one
or two indices only.

-/

public section

namespace CategoryTheory

-- to be moved
namespace Abelian

open Limits

variable {C : Type*} [Category* C] [Abelian C] {X Y : C} (f : X ⟶ Y)

/-- In an abelian category, if `f : X ⟶ Y` is a monomorphism,
then `X` is the kernel of `cokernel.π f : Y ⟶ cokernel f`. -/
noncomputable def isLimitKernelForkOfιCokernelCondition [Mono f] :
    IsLimit (KernelFork.ofι _ (cokernel.condition f)) :=
  monoIsKernelOfCokernel _ (colimit.isColimit _)

/-- In an abelian category, if `f : X ⟶ Y` is an epimorphism,
then `Y` is the cokernel of `kernel.ι f : kernel f ⟶ X`. -/
noncomputable def isColimitCokernelCoforkOfπKernelCondition [Epi f] :
    IsColimit (CokernelCofork.ofπ _ (kernel.condition f)) :=
  epiIsCokernelOfKernel _ (limit.isLimit _)

end Abelian

namespace Limits.KernelFork

-- to be moved
/-- Limits commute with kernels. -/
def isLimitConeOfIsLimit {J C : Type*} [Category* J] [Category* C] [HasZeroMorphisms C]
    {F₁ F₂ : J ⥤ C} {φ : F₁ ⟶ F₂} (kf : KernelFork φ)
    (c₁ : Cone F₁) (c₂ : Cone F₂) (c : Cone kf.pt)
    (hc₁ : IsLimit c₁) (hc₂ : IsLimit c₂)
    (hkf : ∀ j : J, IsLimit (kf.map ((evaluation _ _).obj j)))
    (f : c.pt ⟶ c₁.pt) (g : c₁.pt ⟶ c₂.pt) (hfg : f ≫ g = 0)
    (hpt : IsLimit (KernelFork.ofι f hfg))
    (commf : ∀ (j : J), f ≫ c₁.π.app j = c.π.app j ≫ kf.ι.app j := by cat_disch)
    (commg : ∀ (j : J), g ≫ c₂.π.app j = c₁.π.app j ≫ φ.app j := by cat_disch)  :
    IsLimit c := by
  let kf' (s : Cone kf.pt) : KernelFork g :=
    (KernelFork.ofι (hc₁.lift (Cone.mk s.pt (s.π ≫ kf.ι)))
      (hc₂.hom_ext (fun j ↦ by
        simp [commg, dsimp% congr($(kf.condition).app j)])))
  have (j : J) : Mono (kf.ι.app j) := Fork.IsLimit.mono (hkf j)
  have fac (s : Cone kf.pt) (j : J) :
      hpt.lift (kf' s) ≫ c.π.app j = s.π.app j := by
    simp [← cancel_mono (kf.ι.app j), ← commf, dsimp% hpt.fac_assoc (kf' s) .zero, kf']
  exact {
    lift s := hpt.lift (kf' s)
    uniq s m hm :=
      Fork.IsLimit.hom_ext hpt (hc₁.hom_ext (fun j ↦ by
        simp [commf, reassoc_of% hm, reassoc_of% fac]))
  }

end Limits.KernelFork

open Limits ZeroObject

variable {C I J : Type*} [Category* C] [Category* I] [LinearOrder J]

namespace Filtration

variable {X : C}

/-- If `F : Filtration X I`, this is the obvious cocone for `F.diagram` with point `X`. -/
@[expose, simps, implicit_reducible]
def coconeDiagram (F : Filtration X I) : Cocone F.diagram where
  pt := X
  ι := F.ι

/-- A filtration `F : Filtration X I` is weakly convergent if
`X` identifies to the colimit of `F.diagram : I ⥤ C`. -/
class IsWeaklyConvergent (F : Filtration X I) : Prop where
  nonempty_isColimit : Nonempty (IsColimit F.coconeDiagram)

lemma IsWeaklyConvergent.of_isZero [HasZeroMorphisms C] {F : Filtration X I} (hX : IsZero X) :
    F.IsWeaklyConvergent where
  nonempty_isColimit := ⟨{
    desc _ := hX.to_ _
    fac _ _ := (F.isZero_obj_of_isZero hX _).eq_of_src ..
    uniq _ _ _ := hX.eq_of_src ..
  }⟩

/-- If a filtration `F : Filtration X I` is weakly convergent, then `X` is the colimit
of `F.diagram : I ⥤ C`. -/
noncomputable def isColimitCoconeDiagram (F : Filtration X I) [F.IsWeaklyConvergent] :
    IsColimit F.coconeDiagram :=
  IsWeaklyConvergent.nonempty_isColimit.some

/-- A filtration `F : Filtration X I` is convergent if it is weakly convergent
(i.e. `X` is the colimit of `F.diagram : I ⥤ C`) and "the intersection of the objects
`F.obj i` for all `i : I`", which we express by saying that for any cone `c` of
`F.diagram`, the morphism `c.π = 0`. When `C` has a zero object, this second
condition is equivalent to saying that the zero object is the limit of `F.diagram`. -/
class IsConvergent [HasZeroMorphisms C] (F : Filtration X I) : Prop
    extends F.IsWeaklyConvergent where
  π_eq_zero (F) (c : Cone F.diagram) : c.π = 0

variable (F : Filtration X I)

attribute [simp] IsConvergent.π_eq_zero

lemma IsConvergent.of_isZero [HasZeroMorphisms C] {F : Filtration X I} (hX : IsZero X) :
    F.IsConvergent where
  toIsWeaklyConvergent := .of_isZero hX
  π_eq_zero c := by ext; exact (F.isZero_obj_of_isZero hX _).eq_of_tgt ..

section

variable [HasZeroMorphisms C] [HasZeroObject C]

/-- If `F : Filtration X I`, this is the cone for `F.diagram` with point `0`.
It is a limit when `F` is convergent. -/
@[expose, simps, implicit_reducible]
noncomputable def coneDiagram (F : Filtration X I) : Cone F.diagram where
  pt := 0
  π := 0

/-- If `F : Filtration X I` is convergent, the limit of `F.diagram` is zero. -/
noncomputable def isLimitConeDiagram (F : Filtration X I) [F.IsConvergent] :
    IsLimit F.coneDiagram where
  lift _ := 0

lemma IsConvergent.iff_nonempty_coneDiagram {F : Filtration X I} [F.IsWeaklyConvergent] :
    F.IsConvergent ↔ Nonempty (IsLimit F.coneDiagram) :=
  ⟨fun _ ↦ ⟨F.isLimitConeDiagram⟩, fun ⟨h⟩ ↦
    { π_eq_zero c := by ext; simp [← h.fac c] }⟩

end

section

variable [HasZeroMorphisms C] [HasCokernels C] (F : Filtration X I)

/-- A filtration `F : Filtration X I` is strongly convergent if it is weakly convergent
(i.e. `X` is the colimit of `F.diagram : I ⥤ C`) and `X` is the limit over all `i : I`
of the cokernel of `F.obj i ⟶ X`. This implies `F.IsConvergent` when `I` is cofiltered. -/
class IsStronglyConvergent (F : Filtration X I) : Prop
    extends F.IsWeaklyConvergent where
  nonempty_isLimit : Nonempty (IsLimit F.coneCokernelιAppFunctor)

lemma IsStronglyConvergent.of_isZero {F : Filtration X I} (hX : IsZero X) :
    F.IsStronglyConvergent where
  toIsWeaklyConvergent := .of_isZero hX
  nonempty_isLimit := ⟨{
    lift _ := 0
    fac _ _ := (hX.of_epi (cokernel.π _)).eq_of_tgt ..
    uniq _ _ _ := hX.eq_of_tgt ..
  }⟩

/-- If a filtration `F : Filtration X I` is strongly convergent,
then `X` is the limit over all `i : I` of the cokernel of `F.obj i ⟶ X`. -/
noncomputable def isLimitConeCokernelιAppFunctor [F.IsStronglyConvergent] :
    IsLimit F.coneCokernelιAppFunctor :=
  IsStronglyConvergent.nonempty_isLimit.some

open IsCofiltered in
instance [IsCofiltered I] [F.IsStronglyConvergent] : F.IsConvergent where
  π_eq_zero c := by
    ext i
    rw [← cancel_mono (F.ι.app i)]
    refine F.isLimitConeCokernelιAppFunctor.hom_ext (fun j ↦ ?_)
    rw [Category.assoc, ← c.w_assoc (minToLeft i j)]
    simp [F.w_assoc (minToLeft i j), ← F.w_assoc (minToRight i j)]

end

section

variable [Abelian C] (F : Filtration X I)

attribute [local instance] IsCofiltered.isConnected in
/-- If `F : Filtration X I` is strongly convergent and `i : I`,
then `F.obj i` is the limit of the objects `cokernel (F.obj j ⟶ F.obj i)`
for `j ⟶ i` in `Over i`. -/
noncomputable def isLimitConeCokernelDiagramMapFunctor
    [IsCofiltered I] [F.IsStronglyConvergent] (i : I) :
    IsLimit (F.coneCokernelDiagramMapFunctor i) :=
  KernelFork.isLimitConeOfIsLimit
    (F.kernelForkCokernelιAppFunctorToConstObjCokernel i) _ _
    (F.coneCokernelDiagramMapFunctor i)
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) _).symm
      F.isLimitConeCokernelιAppFunctor)
    (isLimitConstCone _ _)
    F.isLimitKernelForkCokernelιAppFunctorToConstObjCokernelMapEvaluationObj
    (F.ι.app i) (cokernel.π _) (by simp)
    (Abelian.isLimitKernelForkOfιCokernelCondition (F.ι.app i))

end

lemma isZero_obj_of_hom [HasZeroMorphisms C] (F : Filtration X I) {i j : I} (f : i ⟶ j)
    (hj : IsZero (F.obj j)) : IsZero (F.obj i) := by
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (F.diagram.map f)]
  exact hj.eq_of_tgt ..

lemma isIso_ι_app_of_hom (F : Filtration X I) {i j : I} (f : i ⟶ j)
    (hi : IsIso (F.ι.app i) := by infer_instance) : IsIso (F.ι.app j) :=
  ⟨inv (F.ι.app i) ≫ F.diagram.map f, by simp [← cancel_mono (F.ι.app j)], by simp⟩

lemma isIso_map_of_hom
    (F : Filtration X I) {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
    (hi : IsIso (F.ι.app i) := by infer_instance) :
    IsIso (F.diagram.map g) := by
  have := F.isIso_ι_app_of_hom f
  have := F.isIso_ι_app_of_hom (f ≫ g)
  exact IsIso.of_isIso_fac_right (F.w g)

lemma isIso_map_of_fac_left
    (F : Filtration X I) {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (fg : i ⟶ k)
    (hi : IsIso (F.diagram.map fg) := by infer_instance)
    (fac : f ≫ g = fg := by cat_disch) :
    IsIso (F.diagram.map g) := by
  refine ⟨inv (F.diagram.map fg) ≫ F.diagram.map f, ?_, ?_⟩
  · rw [← cancel_mono (F.diagram.map g)]
    cat_disch
  · cat_disch

lemma isIso_map_of_fac_right
    (F : Filtration X I) {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (fg : i ⟶ k)
    (hi : IsIso (F.diagram.map fg) := by infer_instance)
    (fac : f ≫ g = fg := by cat_disch) :
    IsIso (F.diagram.map f) := by
  refine ⟨F.diagram.map g ≫ inv (F.diagram.map fg), ?_, ?_⟩
  · rw [← cancel_mono (F.diagram.map fg)]
    cat_disch
  · subst fac
    simp [← cancel_mono (F.diagram.map g)]

lemma isEventuallyConstantFrom_diagram_of_isIso
    (F : Filtration X I) (i : I) (hi : IsIso (F.ι.app i) := by infer_instance) :
    F.diagram.IsEventuallyConstantFrom i := by
  intro j f
  have := F.isIso_ι_app_of_hom f
  exact IsIso.of_isIso_fac_right (F.w f)

lemma isEventuallyConstantTo_cokernelιAppFunctor_of_isZero
    [HasZeroMorphisms C] [HasCokernels C]
    (F : Filtration X I) (i : I) (hi : IsZero (F.obj i)) :
    (F.cokernelιAppFunctor).IsEventuallyConstantTo i := by
  intro j f
  have hj : IsZero (F.obj j) := IsZero.of_mono (F.diagram.map f) hi
  let e : F.diagram.obj j ≅ F.diagram.obj i :=
    { hom := F.diagram.map f
      inv := 0
      hom_inv_id := hj.eq_of_src ..
      inv_hom_id := hi.eq_of_src .. }
  exact (cokernel.mapIso (F.ι.app j) (F.ι.app i) e (Iso.refl _) (hj.eq_of_src ..)).isIso_hom

/-- A filtration `F : Filtration X I` is bounded if these exists `i : I` such
that `F.obj i` is zero and a `j : I` such that `F.ι.app j : F.obj j ⟶ X` is an isomorphism.
If `I` is filtered and cofiltered, this implies that `F` is strongly convergent. -/
class IsBounded (F : Filtration X I) : Prop where
  exists_isZero_obj (F) : ∃ (i : I), IsZero (F.obj i)
  exists_isIso_ι_app (F) : ∃ (j : I), IsIso (F.ι.app j)

export IsBounded (exists_isZero_obj exists_isIso_ι_app)

lemma IsBounded.of_isZero [HasZeroMorphisms C] [Nonempty I] {F : Filtration X I} (hX : IsZero X) :
    F.IsBounded where
  exists_isZero_obj :=
    ⟨Classical.arbitrary _, F.isZero_obj_of_isZero hX _⟩
  exists_isIso_ι_app :=
    ⟨Classical.arbitrary _, IsZero.isIso (F.isZero_obj_of_isZero hX _) hX _⟩

instance [IsFiltered I] (F : Filtration X I) [F.IsBounded] : F.IsWeaklyConvergent where
  nonempty_isColimit := by
    obtain ⟨i, hi⟩ := F.exists_isIso_ι_app
    have : IsIso (F.coconeDiagram.ι.app i) := hi
    exact ⟨(F.isEventuallyConstantFrom_diagram_of_isIso i).isColimitOfIsIso _⟩

instance [IsFiltered I] [IsCofiltered I] [HasZeroMorphisms C] [HasCokernels C]
    (F : Filtration X I) [F.IsBounded] :
    F.IsStronglyConvergent where
  nonempty_isLimit := by
    obtain ⟨i, hi⟩ := F.exists_isZero_obj
    have : IsIso (F.coneCokernelιAppFunctor.π.app i) :=
      cokernel.π_of_zero (hi.eq_of_src ..)
    exact ⟨(F.isEventuallyConstantTo_cokernelιAppFunctor_of_isZero i hi).isLimitOfIsIso _⟩

/-- A filtration `F : Filtration X J` collapses at `j` when `j` is a not a minimal element,
`F.obj (Order.pred j)` is the zero object and `F.obj j ⟶ X` is an isomorphism. This implies
that `X` identifies to `F.gr i`, see `Filtration.isoGrOfCollapsesAt`. -/
class CollapsesAt [PredOrder J] (F : Filtration X J) (j : J) : Prop where
  not_isMin (F j) : ¬ IsMin j
  isZero_obj_pred (F j) : IsZero (F.obj (Order.pred j))
  isIso_ι_app (F j) : IsIso (F.ι.app j)

attribute [instance] CollapsesAt.isIso_ι_app

lemma not_isMin_of_collapsesAt [PredOrder J] (F : Filtration X J) (j : J) [F.CollapsesAt j] :
    ¬ IsMin j :=
  CollapsesAt.not_isMin F j

lemma isZero_obj_of_collapsesAt
    [HasZeroMorphisms C] [PredOrder J] (F : Filtration X J) (i j : J)
    [F.CollapsesAt j]
    (hij : i < j := by grind) :
    IsZero (F.diagram.obj i) :=
  F.isZero_obj_of_hom (homOfLE (Order.le_pred_of_lt hij)) (CollapsesAt.isZero_obj_pred F j)

lemma isIso_ι_app_of_collapsesAt
    [PredOrder J] (F : Filtration X J) (i j : J)
    [F.CollapsesAt i] (hij : i ≤ j := by grind) :
    IsIso (F.ι.app j) :=
  have := CollapsesAt.isIso_ι_app F i
  F.isIso_ι_app_of_hom  (homOfLE hij)

lemma isZero_gr_of_collapsesAt
    [HasZeroMorphisms C] [HasCokernels C] [PredOrder J] (F : Filtration X J) (i j : J)
    (hij : i ≠ j := by grind)
    [F.CollapsesAt j] :
    IsZero (F.gr i) := by
  obtain hij | rfl | hij := lt_trichotomy i j
  · exact (F.isZero_obj_of_collapsesAt i j).of_epi (F.πGr i)
  · simp at hij
  · have := F.isIso_map_of_hom (homOfLE (Order.le_pred_of_lt hij)) (homOfLE (Order.pred_le i))
    exact isZero_cokernel_of_epi _

instance [HasZeroMorphisms C] [HasCokernels C] [PredOrder J] (F : Filtration X J) (i : J)
    [F.CollapsesAt i] :
    IsIso (F.πGr i) :=
  F.isIso_πGr i (F.isZero_obj_of_collapsesAt _ i
    (Order.pred_lt_iff_not_isMin.mpr (F.not_isMin_of_collapsesAt i)))

/-- If a filtration `F : Filtration X J` collapses at `i : J`, then this is
the induced isomorphism `X ≅ F.gr i`. -/
noncomputable def isoGrOfCollapsesAt
    [HasZeroMorphisms C] [HasCokernels C] [PredOrder J] (F : Filtration X J) (i : J)
    [F.CollapsesAt i] :
    X ≅ F.gr i :=
  (asIso (F.ι.app i)).symm ≪≫ asIso (F.πGr i)

@[reassoc (attr := simp)]
lemma ι_app_isoGrOfCollapsesAt_hom
    [HasZeroMorphisms C] [HasCokernels C] [PredOrder J] (F : Filtration X J) (i : J)
    [F.CollapsesAt i] :
    F.ι.app i ≫ (F.isoGrOfCollapsesAt i).hom = F.πGr i := by
  simp [isoGrOfCollapsesAt]

lemma IsBounded.of_collapsesAt [PredOrder J] (F : Filtration X J) (j : J)
    [F.CollapsesAt j] :
    F.IsBounded where
  exists_isZero_obj := ⟨_, CollapsesAt.isZero_obj_pred F j⟩
  exists_isIso_ι_app := ⟨j, inferInstance⟩

/-- If `F : Filtration X J`, `i j : I`, this typeclass `F.CollapsesAsSESAt i j`
contains condition which allow to construct a short exact sequence
`0 ⟶ F.gr i ⟶ X ⟶ F.gr j ⟶ 0`, see `Filtration.shortExact_shortComplexOfCollapsesAsSESAt`. -/
class CollapsesAsSESAt [PredOrder J] (F : Filtration X J) (i j : J) : Prop where
  not_isMin (F i j) : ¬ IsMin i
  lt (F i j) : i < j
  isZero_obj_pred (F i j) : IsZero (F.obj (Order.pred i))
  isIso_map (F i j) : IsIso (F.diagram.map (homOfLE (Order.le_pred_of_lt lt)))
  isIso_ι_app (F i j) : IsIso (F.ι.app j)

lemma not_isMin_of_collapsesAsSESAt
    [PredOrder J] (F : Filtration X J) (i j : J)
    [F.CollapsesAsSESAt i j] :
    ¬ IsMin i :=
  CollapsesAsSESAt.not_isMin F i j

lemma lt_of_collapsesAsSESAt
    [PredOrder J] (F : Filtration X J) (i j : J)
    [F.CollapsesAsSESAt i j] :
    i < j :=
  CollapsesAsSESAt.lt F i j

lemma isZero_obj_of_collapsesAsSESAt
    [HasZeroMorphisms C] [PredOrder J] (F : Filtration X J) (i j k : J)
    [F.CollapsesAsSESAt j k] (hij : i < j := by grind) :
    IsZero (F.diagram.obj i) :=
  F.isZero_obj_of_hom (homOfLE (Order.le_pred_of_lt hij)) (CollapsesAsSESAt.isZero_obj_pred F j k)

lemma isIso_ι_app_of_collapsesAsSESAt
    [PredOrder J] (F : Filtration X J) (i j k : J)
    [F.CollapsesAsSESAt i j] (hjk : j ≤ k := by grind) :
    IsIso (F.ι.app k) :=
  have := CollapsesAsSESAt.isIso_ι_app F i j
  F.isIso_ι_app_of_hom  (homOfLE hjk)

lemma isZero_gr_of_collapsesAsSESAt_of_lt
    [HasZeroMorphisms C] [HasCokernels C] [PredOrder J] (F : Filtration X J) (i j k : J)
    [F.CollapsesAsSESAt j k] (hij : i < j := by grind) :
    IsZero (F.gr i) :=
  (F.isZero_obj_of_collapsesAsSESAt i j k).of_epi (F.πGr i)

lemma isIso_map_collapsesAsSESAt_of_le_of_lt
    [PredOrder J] (F : Filtration X J) (i j k l : J)
    [F.CollapsesAsSESAt i l]
    (hij : i ≤ j := by grind) (hjk : j ≤ k := by grind) (hkl : k < l := by grind) :
    IsIso (F.diagram.map (homOfLE hjk)) := by
  replace hkl : k ≤ Order.pred l := Order.le_pred_of_lt hkl
  exact F.isIso_map_of_fac_right (homOfLE hjk) (homOfLE hkl) _
    (F.isIso_map_of_fac_left (homOfLE hij) (homOfLE (hjk.trans hkl)) _
      (CollapsesAsSESAt.isIso_map F i l) rfl) rfl

lemma isZero_gr_of_collapsesAsSESAt_of_lt_of_lt
    [HasZeroMorphisms C] [HasCokernels C] [PredOrder J] (F : Filtration X J) (i j k : J)
    [F.CollapsesAsSESAt i k] (hij : i < j := by grind) (hjk : j < k := by grind) :
    IsZero (F.gr j) := by
  have := F.isIso_map_of_fac_right (homOfLE (Order.pred_le j))
    (homOfLE (Order.le_pred_of_lt hjk)) _
    (F.isIso_map_of_fac_left (homOfLE (Order.le_pred_of_lt hij))
      (homOfLE ((Order.pred_le j).trans (Order.le_pred_of_lt hjk))) _
        (CollapsesAsSESAt.isIso_map F i k) rfl) rfl
  exact isZero_cokernel_of_epi _

lemma isZero_gr_of_collapsesAsSESAt_of_gt
    [HasZeroMorphisms C] [HasCokernels C] [PredOrder J] (F : Filtration X J) (i j k : J)
    [F.CollapsesAsSESAt i j] (hjk : j < k := by grind) :
    IsZero (F.gr k) := by
  have := F.isIso_ι_app_of_collapsesAsSESAt i j (Order.pred k) (Order.le_pred_of_lt hjk)
  have := F.isIso_map_of_hom (𝟙 _) (homOfLE (Order.pred_le k))
  exact isZero_cokernel_of_epi _

lemma isZero_gr_of_collapsesAsSESAt
    [HasZeroMorphisms C] [HasCokernels C] [PredOrder J] (F : Filtration X J) (i j k : J)
    [F.CollapsesAsSESAt i j] (hik : k ≠ i := by grind) (hjk : k ≠ j := by grind) :
    IsZero (F.gr k) := by
  obtain hk | rfl | hk := lt_trichotomy k i
  · exact F.isZero_gr_of_collapsesAsSESAt_of_lt k i j
  · tauto
  · obtain hk' | rfl | hk' := lt_trichotomy k j
    · exact F.isZero_gr_of_collapsesAsSESAt_of_lt_of_lt i k j
    · tauto
    · exact F.isZero_gr_of_collapsesAsSESAt_of_gt i j k

lemma isIso_πGr_of_collapsesAsSESAt
    [HasZeroMorphisms C] [HasCokernels C] [PredOrder J] (F : Filtration X J) (i j : J)
    [F.CollapsesAsSESAt i j] :
    IsIso (F.πGr i) :=
  cokernel.π_of_zero
    ((F.isZero_obj_of_collapsesAsSESAt _ i j
      (Order.pred_lt_iff_not_isMin.mpr (F.not_isMin_of_collapsesAsSESAt i j))).eq_of_src ..)

lemma IsBounded.of_collapsesAsSESAt
    [HasZeroMorphisms C] [PredOrder J] (F : Filtration X J) (i j : J)
    [F.CollapsesAsSESAt i j] :
    F.IsBounded where
  exists_isZero_obj :=
    ⟨_, F.isZero_obj_of_collapsesAsSESAt (Order.pred i) i j
      (Order.pred_lt_iff_not_isMin.mpr (F.not_isMin_of_collapsesAsSESAt i j))⟩
  exists_isIso_ι_app :=
    ⟨_, F.isIso_ι_app_of_collapsesAsSESAt i j j⟩

section

variable [HasZeroMorphisms C] [HasCokernels C] [PredOrder J]
  (F : Filtration X J) (i j : J) [F.CollapsesAsSESAt i j]

/-- If `F : Filtration X J` which satisfies `F.CollapsesAsSESAt i j`, this is the short
exact short complex `0 ⟶ F.gr i ⟶ X ⟶ F.gr j ⟶ 0`,
see `Filtration.shortExact_shortComplexOfCollapsesAsSESAt`. -/
@[expose, simps X₁ X₂ X₃, simps -isSimp f g, implicit_reducible]
noncomputable def shortComplexOfCollapsesAsSESAt : ShortComplex C where
  X₁ := F.gr i
  X₂ := X
  X₃ := F.gr j
  f :=
    haveI := F.isIso_πGr_of_collapsesAsSESAt i j
    inv (F.πGr i) ≫ F.ι.app i
  g :=
    haveI := F.isIso_ι_app_of_collapsesAsSESAt i j j
    inv (F.ι.app j) ≫ F.πGr j
  zero := by
    simp only [← cancel_epi (F.πGr i), Category.assoc, IsIso.hom_inv_id_assoc,
      ← F.w (homOfLE (F.lt_of_collapsesAsSESAt i j).le), comp_zero]
    exact F.map_πGr_eq_zero i j (Order.le_pred_of_lt (F.lt_of_collapsesAsSESAt i j))

@[reassoc (attr := simp)]
lemma πGr_shortComplexOfCollapsesAsSESAt_f :
    F.πGr i ≫ (F.shortComplexOfCollapsesAsSESAt i j).f = F.ι.app i := by
  simp [shortComplexOfCollapsesAsSESAt_f]

@[reassoc (attr := simp)]
lemma ι_app_shortComplexOfCollapsesAsSESAt_g :
    F.ι.app j ≫ (F.shortComplexOfCollapsesAsSESAt i j).g = F.πGr j := by
  simp [shortComplexOfCollapsesAsSESAt_g]

instance : Mono (F.shortComplexOfCollapsesAsSESAt i j).f := by
  rw [shortComplexOfCollapsesAsSESAt_f]
  infer_instance

instance : Epi (F.shortComplexOfCollapsesAsSESAt i j).g := by
  rw [shortComplexOfCollapsesAsSESAt_g]
  infer_instance

end

lemma shortExact_shortComplexOfCollapsesAsSESAt [Abelian C] [PredOrder J]
    (F : Filtration X J) (i j : J) [F.CollapsesAsSESAt i j] :
    (F.shortComplexOfCollapsesAsSESAt i j).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (F.shortExact_shortComplexGr _ j rfl)
  have hij := F.lt_of_collapsesAsSESAt i j
  have hij' := Order.le_pred_of_lt hij
  have := F.isIso_ι_app_of_collapsesAsSESAt i j j
  have := F.isIso_πGr_of_collapsesAsSESAt i j
  have := F.isIso_map_collapsesAsSESAt_of_le_of_lt i i (Order.pred j) j (by rfl)
    (Order.le_pred_of_lt hij) (
      Order.pred_lt_iff_not_isMin.mpr (not_isMin_iff.2 ⟨i, hij⟩))
  exact ShortComplex.isoMk ((asIso (F.diagram.map (homOfLE hij'))).symm ≪≫
    asIso (F.πGr i)) (asIso (F.ι.app j)) (Iso.refl _)
    (by simp [dsimp% πGr_shortComplexOfCollapsesAsSESAt_f])

end Filtration

namespace FilteredObject

/-- A filtered object is weakly convergent if the underlying filtration is. -/
abbrev IsWeaklyConvergent (F : FilteredObject C I) : Prop :=
  F.filtration.IsWeaklyConvergent

/-- A filtered object is convergent if the underlying filtration is. -/
abbrev IsConvergent [HasZeroMorphisms C] (F : FilteredObject C I) : Prop :=
  F.filtration.IsConvergent

/-- A filtered object is strongly convergent if the underlying filtration is. -/
abbrev IsStronglyConvergent [HasZeroMorphisms C] [HasCokernels C] (F : FilteredObject C I) : Prop :=
  F.filtration.IsStronglyConvergent

/-- A filtered object is bounded if the underlying filtration is. -/
abbrev IsBounded (F : FilteredObject C I) : Prop :=
  F.filtration.IsBounded

namespace Hom

section

variable {F G : FilteredObject C I} (φ : F ⟶ G)

lemma isIso_hom_of_isIso_natTrans [F.IsWeaklyConvergent] [G.IsWeaklyConvergent]
    (hφ : IsIso φ.natTrans := by infer_instance) :
    IsIso φ.hom := by
  have :
      (IsColimit.coconePointUniqueUpToIso F.filtration.isColimitCoconeDiagram
        (((IsColimit.precomposeHomEquiv (asIso φ.natTrans) _).symm
          (G.filtration.isColimitCoconeDiagram)))).hom = φ.hom :=
    F.filtration.isColimitCoconeDiagram.hom_ext (fun i ↦ by
      simp [dsimp% F.filtration.isColimitCoconeDiagram.comp_coconePointUniqueUpToIso_hom])
  rw [← this]
  infer_instance

lemma isIso_of_isIso_natTrans [F.IsWeaklyConvergent] [G.IsWeaklyConvergent]
    (hφ : IsIso φ.natTrans := by infer_instance) : IsIso φ := by
  rw [isIso_iff]
  exact ⟨φ.isIso_hom_of_isIso_natTrans, hφ⟩

lemma isIso_natTrans_app_of_isIso_mapCokernelDiagramMapFunctor
    [IsCofiltered I] [Abelian C] [F.IsStronglyConvergent] [G.IsStronglyConvergent] (i : I)
    (h : IsIso (φ.mapCokernelDiagramMapFunctor i) := by infer_instance) :
    IsIso (φ.natTrans.app i) := by
  let hF :=
    (IsLimit.postcomposeHomEquiv (asIso ((φ.mapCokernelDiagramMapFunctor i))) _).symm
      (F.filtration.isLimitConeCokernelDiagramMapFunctor i)
  let hG := G.filtration.isLimitConeCokernelDiagramMapFunctor i
  have : (IsLimit.conePointUniqueUpToIso hF hG).hom = φ.natTrans.app i :=
    hG.hom_ext (fun g ↦ by simp [dsimp% IsLimit.conePointUniqueUpToIso_hom_comp hF hG])
  rw [← this]
  infer_instance

lemma isIso_quotientFunctor_comp_map [Abelian C]
    {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (fg : i ⟶ k) (hfg : f ≫ g = fg := by cat_disch)
    (hf : IsIso ((quotientFunctor f).map φ) := by cat_disch)
    (hg : IsIso ((quotientFunctor g).map φ) := by cat_disch) :
    IsIso ((quotientFunctor fg).map φ) := by
  let ψ : F.filtration.shortComplex f g fg hfg ⟶ G.filtration.shortComplex f g fg hfg :=
    (quotientShortComplexFunctor f g fg hfg).map φ
  have : IsIso ψ.τ₁ := hf
  have : IsIso ψ.τ₃ := hg
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ ψ
    (F.filtration.shortExact_shortComplex f g fg hfg)
    (G.filtration.shortExact_shortComplex f g fg hfg)

end

section

variable {F G : FilteredObject C J} (φ : F ⟶ G)

lemma isIso_natTrans_of_isIso_quotientFunctor_pred_le
    [IsCodirectedOrder J] [PredOrder J] [IsPredArchimedean J] [Abelian C] [F.IsStronglyConvergent]
    [G.IsStronglyConvergent]
    (h : ∀ (i : J) (_ : ¬ IsMin i), IsIso (φ.mapGr i)) :
    IsIso φ.natTrans := by
  replace h (i : J) :
      IsIso ((quotientFunctor (homOfLE (Order.pred_le i))).map φ) := by
    by_cases hi : IsMin i
    · let f := homOfLE (Order.pred_le i)
      have : IsIso f := isIso_homOfLE (Order.pred_eq_iff_isMin.mpr hi)
      exact IsZero.isIso (F.isZero_quotientFunctor_obj f)
        (G.isZero_quotientFunctor_obj f) _
    · exact h _ hi
  wlog hJ : Nonempty J
  · simp only [not_nonempty_iff] at hJ
    rw [NatTrans.isIso_iff_isIso_app]
    intro j
    exact (IsEmpty.false j).elim
  suffices ∀ (i j : J) (hij : i ≤ j), IsIso (((quotientFunctor (homOfLE hij))).map φ) by
    rw [NatTrans.isIso_iff_isIso_app]
    intro i
    refine isIso_natTrans_app_of_isIso_mapCokernelDiagramMapFunctor _ _ ?_
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun _ ↦ this _ _ _
  intro i j hij
  induction hij using Pred.rec with
  | rfl =>
    exact IsZero.isIso (F.isZero_quotientFunctor_obj (𝟙 j))
      (G.isZero_quotientFunctor_obj (𝟙 j)) _
  | pred k hkj _ =>
    exact φ.isIso_quotientFunctor_comp_map _ (homOfLE hkj) _ rfl (h _)

lemma isIso_of_isIso_mapGr
    [IsCodirectedOrder J] [PredOrder J] [IsPredArchimedean J] [Abelian C] [F.IsStronglyConvergent]
    [G.IsStronglyConvergent]
    (h : ∀ (i : J) (_ : ¬ IsMin i), IsIso (φ.mapGr i)) :
    IsIso φ :=
  isIso_of_isIso_natTrans _ (isIso_natTrans_of_isIso_quotientFunctor_pred_le _ h)

end

end Hom

lemma isZero_of_isZero_gr
    [IsCodirectedOrder J] [PredOrder J] [IsPredArchimedean J] [Abelian C]
    (F : FilteredObject C J) [F.IsStronglyConvergent]
    (h : ∀ (j : J) (_ : ¬ IsMin j), IsZero (F.gr j)) :
    IsZero F := by
  let Z : FilteredObject C J := FilteredObject.const.obj 0
  have : Z.IsStronglyConvergent := .of_isZero (isZero_zero C)
  have := Hom.isIso_of_isIso_mapGr (0 : F ⟶ Z)
    (fun j hj ↦ IsZero.isIso (h j hj) (Functor.map_isZero (grFunctor j)
      (isZero_const_obj_zero C J)) _)
  exact IsZero.of_mono (0 : F ⟶ Z) (isZero_const_obj_zero C J)

end FilteredObject

end CategoryTheory
