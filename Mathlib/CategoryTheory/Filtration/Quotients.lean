/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.Order.SuccPred.Basic

/-!
# Graded parts of a filtration

If `G : Filtration X J` and `j : J`, we define `G.gr j` as the cokernel of the
morphism `G.obj (Order.pred j) ⟶ G.obj j`.

-/

public section

namespace CategoryTheory

-- to be moved
namespace Limits.CokernelCofork

variable {C : Type*} [Category* C]

section

variable [HasZeroMorphisms C] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    {cf : CokernelCofork f} (hcf : IsColimit cf)
    {cg : CokernelCofork g} (hcg : IsColimit cg)
    {cfg : CokernelCofork fg} (hcfg : IsColimit cfg)
    (a : cf.pt ⟶ cfg.pt) (b : cfg.pt ⟶ cg.pt)

variable (cg cfg) in
/-- If `f : X ⟶ Y`, `g : Y ⟶ Z` and `fg : X ⟶ Z` are morphisms in a
category `C` with zero morphisms, that `cf`, `cg` and `cfg` are cokernel
coforks for `f`, `g` and `fg` respectively, that `cf` is a colimit,
and that `a : cf.pt ⟶ cfg.pt` and `b : cfg.pt ⟶ cg.pt` are morphisms
satisfying suitable compatibilities, this is the short complex
`cf.pt ⟶ cfg.pt ⟶ cg.pt`. It makes `cg.pt` the cokernel of `cf.pt ⟶ cfg.pt`
when both `cg` and `cfg` are also colimits. Moreover, if the category `C`
is abelian, `f ≫ g = fg` and `g` is a monomorphism, then it is
a short exact short complex. -/
@[expose, simps, implicit_reducible]
def shortComplexOfComp (ha : cf.π ≫ a = g ≫ cfg.π := by cat_disch)
    (hb : cfg.π ≫ b = cg.π := by cat_disch) :
    ShortComplex C :=
  ShortComplex.mk a b (Cofork.IsColimit.hom_ext hcf (by simp [reassoc_of% ha, hb]))

/-- If `f : X ⟶ Y`, `g : Y ⟶ Z` and `fg : X ⟶ Z` are morphisms in a
category `C` with zero morphisms, that `cf`, `cg` and `cfg` are colimit
cokernel coforks for `f`, `g` and `fg` respectively,
and that `a : cf.pt ⟶ cfg.pt` and `b : cfg.pt ⟶ cg.pt` are morphisms
satisfying suitable compatibilities, then `b` allows to identify `cg.pt`
with the cokernel of `a : cf.pt ⟶ cfg.pt`. -/
def shortComplexOfComp.isColimitCokernelCofork
    (ha : cf.π ≫ a = g ≫ cfg.π := by cat_disch)
    (hb : cfg.π ≫ b = cg.π := by cat_disch) :
    IsColimit (CokernelCofork.ofπ _ (shortComplexOfComp hcf cg cfg a b ha hb).zero) :=
  have := Cofork.IsColimit.epi hcfg
  have := Cofork.IsColimit.epi hcg
  have := epi_of_epi_fac hb
  let l {W : C} (t : cfg.pt ⟶ W) (ht : a ≫ t = 0) :=
    IsColimit.desc' hcg (cfg.π ≫ t) (by simp [← reassoc_of% ha, ht])
  CokernelCofork.IsColimit.ofπ _ _
    (fun t ht ↦ (l t ht).val)
    (fun t ht ↦ by simp [← cancel_epi cfg.π, reassoc_of% hb, (l t ht).prop])
    (fun t ht m hm ↦ by
      simp [← cancel_epi b, ← cancel_epi cfg.π, dsimp% hm, reassoc_of% hb, (l t ht).prop])

include hcg hcfg in
lemma epi_shortComplexOfComp_g
    (ha : cf.π ≫ a = g ≫ cfg.π := by cat_disch)
    (hb : cfg.π ≫ b = cg.π := by cat_disch) :
    Epi (shortComplexOfComp hcf cg cfg a b ha hb).g :=
  Cofork.IsColimit.epi (shortComplexOfComp.isColimitCokernelCofork hcf hcg hcfg a b)

end

section

variable [Abelian C] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    {cf : CokernelCofork f} (hcf : IsColimit cf)
    {cg : CokernelCofork g} (hcg : IsColimit cg)
    {cfg : CokernelCofork fg} (hcfg : IsColimit cfg)
    (a : cf.pt ⟶ cfg.pt) (b : cfg.pt ⟶ cg.pt)

include hcg hcfg in
lemma exact_shortComplexOfComp
    (ha : cf.π ≫ a = g ≫ cfg.π := by cat_disch)
    (hb : cfg.π ≫ b = cg.π := by cat_disch) :
    (shortComplexOfComp hcf cg cfg a b ha hb).Exact :=
  ShortComplex.exact_of_g_is_cokernel _
    (shortComplexOfComp.isColimitCokernelCofork hcf hcg hcfg a b)

variable (cg) in
include hcfg in
lemma mono_shortComplexOfComp_f [Mono g]
    (ha : cf.π ≫ a = g ≫ cfg.π := by cat_disch)
    (hb : cfg.π ≫ b = cg.π := by cat_disch)
    (fac : f ≫ g = fg := by cat_disch) :
    Mono (shortComplexOfComp hcf cg cfg a b ha hb).f := by
  have := Cofork.IsColimit.epi hcf
  rw [Preadditive.mono_iff_cancel_zero]
  intro A₀ x₁ hx₁
  dsimp at x₁ hx₁
  obtain ⟨A₁, π₁, _, y₁, hy₁⟩ := surjective_up_to_refinements_of_epi cf.π x₁
  obtain ⟨A₂, π₂, _, y₂, hy₂⟩ :=
    (IsColimit.comp_π_eq_zero_iff_up_to_refinements hcfg (y₁ ≫ g)).1
      (by simp [← ha, ← reassoc_of% hy₁, hx₁])
  replace hy₂ : π₂ ≫ y₁ = y₂ ≫ f := by simp [← cancel_mono g, hy₂, fac]
  simp [← cancel_epi π₁, ← cancel_epi π₂, hy₁, reassoc_of% hy₂]

include hcg hcfg in
lemma shortExact_shortComplexOfComp
    [Mono g] (ha : cf.π ≫ a = g ≫ cfg.π := by cat_disch)
    (hb : cfg.π ≫ b = cg.π := by cat_disch)
    (fac : f ≫ g = fg := by cat_disch) :
    (shortComplexOfComp hcf cg cfg a b ha hb).ShortExact where
  mono_f := mono_shortComplexOfComp_f hcf cg hcfg a b
  epi_g := epi_shortComplexOfComp_g hcf hcg hcfg a b
  exact := exact_shortComplexOfComp hcf hcg hcfg a b

end

end Limits.CokernelCofork

open Limits ZeroObject

variable {A C I J : Type*} [Category* A] [Abelian A] [Category* C] [Category* I]

namespace Filtration

variable [HasZeroMorphisms C] [HasCokernels C] {X : C}
  (F : Filtration X I)

/-- If `F : Filtration X I`, this is the functor `I ⥤ C` which sends `i : I`
to the cokernel of `F.ι.app i : F.obj i ⟶ X`. -/
@[expose, simps, implicit_reducible]
noncomputable def cokernelιAppFunctor : I ⥤ C where
  obj i := cokernel (F.ι.app i)
  map f := cokernel.map _ _ (F.diagram.map f) (𝟙 X) (by simp)

/-- If `F : Filtration X I`, this is the functor `Arrow I ⥤ C` which sends
a map `f : i ⟶ j` to the cokernel of `F.diagram.map f`. -/
@[expose, simps, implicit_reducible]
noncomputable def cokernelDiagramMapArrowFunctor : Arrow I ⥤ C where
  obj f := cokernel (F.diagram.map f.hom)
  map g := cokernel.map _ _ (F.diagram.map g.left) (F.diagram.map g.right)
    (by simp only [← Functor.map_comp, g.w])

/-- If `F : Filtration X I` and `i : I`, this is the functor `Over I ⥤ C` which
sends a map `f : j ⟶ i` to the cokernel of `F.diagram.map f`. -/
@[expose, simps, implicit_reducible]
noncomputable def cokernelDiagramMapFunctor (i : I) : Over i ⥤ C where
  obj j := cokernel (F.diagram.map j.hom)
  map f := cokernel.map _ _ (F.diagram.map f.left) (𝟙 _) (by simp [← f.w, -Over.w])

/-- If `F : Filtration X I`, this is the cone for `F.cokernelιAppFunctor`
with point `X`. -/
@[expose, simps, implicit_reducible]
noncomputable def coneCokernelιAppFunctor : Cone F.cokernelιAppFunctor where
  pt := X
  π.app _ := cokernel.π _

/-- If `F : Filtration X I` and `i : I`, this is the cone for
`F.cokernelDiagramMapFunctor i` with point `F.obj i`. -/
@[expose, simps, implicit_reducible]
noncomputable def coneCokernelDiagramMapFunctor (i : I) :
    Cone (F.cokernelDiagramMapFunctor i) where
  pt := F.obj i
  π.app _ := cokernel.π _

/-- If `F : Filtration X I` and `i : I`, this is the natural transformation
`cokernel (F.obj j ⟶ F.obj i) ⟶ cokernel (F.obj j ⟶ X)` for all `j ⟶ i`
in the category `Over i`. -/
@[expose, simps]
noncomputable def cokernelDiagramMapFunctorToCokernelιAppFunctor (i : I) :
    F.cokernelDiagramMapFunctor i ⟶ Over.forget i ⋙ F.cokernelιAppFunctor where
  app j := cokernel.map _ _ (𝟙 _) (F.ι.app i) (by simp)

/-- If `F : Filtration X I` and `i : I`, this is the natural transformation
`cokernel (F.obj j ⟶ X) ⟶ cokernel (F.obj i ⟶ X)` for all `j ⟶ i`
in the category `Over i`. -/
@[expose, simps]
noncomputable def cokernelιAppFunctorToConstObjCokernel (i : I) :
    Over.forget i ⋙ F.cokernelιAppFunctor ⟶ (Functor.const _).obj (cokernel (F.ι.app i)) where
  app j := by dsimp; exact cokernel.map _ _ (F.diagram.map j.hom) (𝟙 _) (by simp)

@[reassoc (attr := simp)]
lemma cokernelDiagramMapFunctorToCokernelιAppFunctor_cokernelιAppFunctorToConstObjCokernel (i : I) :
    F.cokernelDiagramMapFunctorToCokernelιAppFunctor i ≫
      F.cokernelιAppFunctorToConstObjCokernel i = 0 := by
  cat_disch

/-- If `F : Filtration X I` and `i : I`, this is the limit kernel fork in the category
of functors `Over i ⥤ C` which corresponds to the diagram
`cokernel (F.obj j ⟶ F.obj i) ⟶ cokernel (F.obj j ⟶ X) ⟶ cokernel (F.obj i ⟶ X)`
for all `j ⟶ i` in `Over i`. -/
noncomputable abbrev kernelForkCokernelιAppFunctorToConstObjCokernel (i : I) :
    KernelFork (F.cokernelιAppFunctorToConstObjCokernel i) :=
  KernelFork.ofι _
    (F.cokernelDiagramMapFunctorToCokernelιAppFunctor_cokernelιAppFunctorToConstObjCokernel i)

/-- If `F : Filtration X I`, `i : I`, and `j ⟶ i` is an object in `Over i`,
the object `cokernel (F.obj j ⟶ F.obj i)` identifies to the kernel of the morphism
`cokernel (F.obj j ⟶ X) ⟶ cokernel (F.obj i ⟶ X)`. -/
noncomputable def isLimitKernelForkCokernelιAppFunctorToConstObjCokernelMapEvaluationObj
    {X : A} (F : Filtration X I) {i : I} (j : Over i) :
    IsLimit ((F.kernelForkCokernelιAppFunctorToConstObjCokernel i).map
      ((evaluation _ _).obj j)) :=
  (CokernelCofork.shortExact_shortComplexOfComp
    (cokernelIsCokernel (F.diagram.map j.hom)) (cokernelIsCokernel (F.ι.app i))
    (cokernelIsCokernel (F.ι.app j.left))
    ((F.cokernelDiagramMapFunctorToCokernelιAppFunctor i).app j)
    ((F.cokernelιAppFunctorToConstObjCokernel i).app j)).fIsKernel

/-- If `F : Filtration X I` and `i : I`, the functor which sends the
object `j ⟶ i` of `Over i` to `cokernel (F.obj j ⟶ F.obj i)` is the kernel
of the natural transformation `cokernel (F.obj j ⟶ X) ⟶ cokernel (F.obj i ⟶ X)`. -/
noncomputable def isLimitKernelForkCokernelιAppFunctorToConstObjCokernel
    {X : A} (F : Filtration X I) (i : I) :
    IsLimit (F.kernelForkCokernelιAppFunctorToConstObjCokernel i) :=
  evaluationJointlyReflectsLimits _
    (fun j ↦ (KernelFork.isLimitMapConeEquiv _ _).symm
      (F.isLimitKernelForkCokernelιAppFunctorToConstObjCokernelMapEvaluationObj j))

section

variable [LinearOrder J] [PredOrder J] (G : Filtration X J)

/-- If `G : Filtration X J` and `j : J`, the `j`th-graded part of `G` is
the cokernel of `G.obj (Order.pred j) ⟶ G.obj j`. -/
@[expose, implicit_reducible]
noncomputable def gr (j : J) : C :=
  cokernel (G.diagram.map (homOfLE (Order.pred_le j)))

/-- The epimorphism `G.obj j ⟶ G.gr j` when `G : Filtration X J` and `j : J`. -/
@[expose]
noncomputable def πGr (j : J) : G.obj j ⟶ G.gr j :=
  cokernel.π _
deriving Epi

lemma isIso_πGr (j : J) (h : IsZero (G.obj (Order.pred j))) :
    IsIso (G.πGr j) :=
  cokernel.π_of_zero (h.eq_of_src ..)

@[reassoc]
lemma map_πGr_eq_zero (i j : J) (hij : i ≤ Order.pred j := by grind) :
    G.diagram.map (homOfLE (hij.trans (Order.pred_le j)))  ≫ G.πGr j = 0 := by
  rw [← homOfLE_comp hij (Order.pred_le j), Functor.map_comp]
  simp [πGr]

/-- The short complex `G.obj i ⟶ G.obj j ⟶ G.gr j` with `G : Filtration X J` and
`i ≤ Order.pred j`. -/
@[expose, simps, implicit_reducible]
noncomputable def shortComplexGr (i j : J) (hij : i ≤ Order.pred j := by grind) :
    ShortComplex C where
  X₁ := G.obj i
  X₂ := G.obj j
  X₃ := G.gr j
  f := G.diagram.map (homOfLE (hij.trans (Order.pred_le j)))
  g := G.πGr j
  zero := G.map_πGr_eq_zero i j hij

instance (i j : J) (hij : i ≤ Order.pred j) :
    Mono (G.shortComplexGr i j hij).f := by
  dsimp
  infer_instance

instance (i j : J) (hij : i ≤ Order.pred j) :
    Epi (G.shortComplexGr i j hij).g := by
  dsimp
  infer_instance

lemma shortExact_shortComplexGr {X : A}
    (F : Filtration X J) (i j : J) (hij : Order.pred j = i := by grind) :
    (F.shortComplexGr i j (by rw [hij])).ShortExact where
  exact := by
    subst hij
    exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)

section

variable {X' : A} (F' : Filtration X' J)
  (i j : J) (hij : Order.pred j = i) (S : ShortComplex A) (hS : S.ShortExact)

/-- If `F' : Filtration X' J`, that `i` and `j` are such that `Order.pred j = i`
and `S` is an exact short complex such that the arrow `S.f` identifies
to `F'.obj i ⟶ F'.obj `, then this is the isomorphism `F'.gr j ≅ S.X₃`. -/
noncomputable def grIsoOfShortExact
    (e : Arrow.mk S.f ≅
      F'.diagram.map (homOfLE (by simpa only [hij] using Order.pred_le j) : i ⟶ j)) :
    F'.gr j ≅ S.X₃ :=
  IsColimit.coconePointUniqueUpToIso (F'.shortExact_shortComplexGr i j hij).gIsCokernel
    ((IsColimit.precomposeInvEquiv
      (parallelPair.ext (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)) _).symm
        hS.gIsCokernel)

@[reassoc]
lemma πGr_grIsoOfShortExact_hom
    (e : Arrow.mk S.f ≅
      F'.diagram.map (homOfLE (by simpa only [hij] using Order.pred_le j) : i ⟶ j)) :
    F'.πGr j ≫ (F'.grIsoOfShortExact i j hij S hS e).hom = e.inv.right ≫ S.g := by
  simpa using! IsColimit.comp_coconePointUniqueUpToIso_hom
    (F'.shortExact_shortComplexGr i j hij).gIsCokernel
      ((IsColimit.precomposeInvEquiv
        (parallelPair.ext (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)) _).symm
          hS.gIsCokernel) .one

end

end

section

variable {Y : A} (G : Filtration Y I) {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (fg : i ⟶ k)

/-- If `G : Filtration Y I`, and morphisms `f : i ⟶ j`, `g : j ⟶ k`, `fg : i ⟶ k`
are such that `f ≫ g = fg`, this is the short exact short complex
`cokernel (G.obj i ⟶ G.obj j) ⟶ cokernel (G.obj i ⟶ G.obj k) ⟶ cokernel (G.obj j ⟶ G.obj k)` -/
@[expose, simps, implicit_reducible]
noncomputable def shortComplex (hfg : f ≫ g = fg := by cat_disch) :
    ShortComplex C where
  X₁ := F.cokernelDiagramMapArrowFunctor.obj (Arrow.mk f)
  X₂ := F.cokernelDiagramMapArrowFunctor.obj (Arrow.mk fg)
  X₃ := F.cokernelDiagramMapArrowFunctor.obj (Arrow.mk g)
  f := F.cokernelDiagramMapArrowFunctor.map (Arrow.homMk (𝟙 i) g)
  g := F.cokernelDiagramMapArrowFunctor.map (Arrow.homMk f (𝟙 k))

lemma shortExact_shortComplex (hfg : f ≫ g = fg := by cat_disch) :
    (G.shortComplex f g fg hfg).ShortExact :=
  CokernelCofork.shortExact_shortComplexOfComp
    (cokernelIsCokernel _) (cokernelIsCokernel _) (cokernelIsCokernel _) _ _

end

end Filtration

namespace FilteredObject

variable [HasZeroMorphisms C] [HasCokernels C]
  {F G : FilteredObject C I}

namespace Hom

/-- The natural transformation between `F.filtration.cokernelDiagramMapFunctor i`
and `G.filtration.cokernelDiagramMapFunctor i` that is induced by a morphism
of filtered objects. -/
@[expose, simps]
noncomputable def mapCokernelDiagramMapFunctor (φ : F ⟶ G) (i : I) :
    F.filtration.cokernelDiagramMapFunctor i ⟶
    G.filtration.cokernelDiagramMapFunctor i where
  app f := cokernel.map _ _ (φ.natTrans.app _) (φ.natTrans.app _)
    (φ.natTrans.naturality f.hom).symm

end Hom

/-- Given a morphism `f : i ⟶ j`, this is the functor `FilteredObject C I ⥤ C`
which sends `F` to the cokernel of `F.filtration.obj i ⟶ F.filtration.obj j`. -/
@[expose, simps, implicit_reducible]
noncomputable def quotientFunctor {i j : I} (f : i ⟶ j) : FilteredObject C I ⥤ C where
  obj F := cokernel (F.filtration.diagram.map f)
  map φ := cokernel.map _ _ (φ.natTrans.app _) (φ.natTrans.app _)
    (φ.natTrans.naturality f).symm

instance {i j : I} (f : i ⟶ j) :
    (quotientFunctor (C := C) f).PreservesZeroMorphisms where

lemma isZero_quotientFunctor_obj (F : FilteredObject C I) {i j : I} (f : i ⟶ j) [IsIso f] :
    IsZero ((quotientFunctor f).obj F) :=
  isZero_cokernel_of_epi _

/-- The natural transformation `quotientFunctor f ⟶ quotientFunctor f'` induced
by a morphism of arrows `f ⟶ f'`. -/
@[expose, simps]
noncomputable def quotientNatTrans {i i' j j' : I} (f : i ⟶ j) (f' : i' ⟶ j')
    (τ : Arrow.mk f ⟶ Arrow.mk f') :
    quotientFunctor (C := C) f ⟶ quotientFunctor f' where
  app F := F.filtration.cokernelDiagramMapArrowFunctor.map τ
  naturality F G φ := by
    simp [← cancel_epi (cokernel.π _), dsimp% φ.natTrans.naturality_assoc τ.right]

/-- Given morphisms `f : i ⟶ j`, `g : j ⟶ k` and `fg : i ⟶ k` such that `f ≫ g = fg`,
this is the functor `FilteredObject C I ⥤ ShortComplex C` which sends `F`
to `F.filtration.shortComplex f g fg`. -/
@[expose, simps, implicit_reducible]
noncomputable def quotientShortComplexFunctor
    {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (fg : i ⟶ k) (hfg : f ≫ g = fg := by cat_disch) :
    FilteredObject C I ⥤ ShortComplex C where
  obj F := F.filtration.shortComplex f g fg hfg
  map φ :=
    { τ₁ := (quotientFunctor f).map φ
      τ₂ := (quotientFunctor fg).map φ
      τ₃ := (quotientFunctor g).map φ
      comm₁₂ := (quotientNatTrans f fg (Arrow.homMk (𝟙 i) g)).naturality φ
      comm₂₃ := (quotientNatTrans fg g (Arrow.homMk f (𝟙 k))).naturality φ }

section

variable [LinearOrder J] [PredOrder J] (j : J)

/-- Given `j : J`, this is the functor `FilteredObject C J ⥤ C` which sends `F`
to the cokernel `F.gr j` which is the cokernel of
`F.filtration.obj (Order.pred j) ⟶ F.filtration.obj j`. -/
noncomputable abbrev grFunctor : FilteredObject C J ⥤ C :=
  quotientFunctor (homOfLE (Order.pred_le j))

/-- If `F : FilteredObject C J` and `j : J`, this is the cokernel
of `F.filtration.obj (Order.pred j) ⟶ F.filtration.obj j`. -/
noncomputable abbrev gr (F : FilteredObject C J) (j : J) : C :=
  F.filtration.gr j

lemma isZero_gr_of_isMin (F : FilteredObject C J) (j : J) (hj : IsMin j) :
    IsZero (F.gr j) := by
  have : IsIso (homOfLE (Order.pred_le j)) :=
    ⟨homOfLE (Order.le_pred_iff_isMin.mpr hj), by simp⟩
  exact isZero_quotientFunctor_obj ..

/-- The morphism `F.gr j ⟶ G.gr j` induced by a morphism of filtered objects. -/
@[expose]
noncomputable def Hom.mapGr
    {F G : FilteredObject C J} (f : F ⟶ G) (j : J) :
    F.gr j ⟶ G.gr j :=
  (grFunctor j).map f

@[simp]
lemma Hom.mapGr_id (F : FilteredObject C J) (j : J) :
    Hom.mapGr (𝟙 F) j = 𝟙 _ :=
  (grFunctor j).map_id _

@[simp, reassoc]
lemma Hom.mapGr_comp
    {F G H : FilteredObject C J} (f : F ⟶ G) (g : G ⟶ H) (j : J) :
    (f ≫ g).mapGr j = f.mapGr j ≫ g.mapGr j :=
  (grFunctor j).map_comp f g

lemma Hom.isIso_mapGr_of_isMin
    {F G : FilteredObject C J} (f : F ⟶ G) (j : J) (hj : IsMin j) :
    IsIso (f.mapGr j) :=
  IsZero.isIso (F.isZero_gr_of_isMin j hj) (G.isZero_gr_of_isMin j hj) _

/-- The epimorphism `F.filtration.obj j ⟶ F.gr j`. -/
@[expose]
noncomputable def πGr (F : FilteredObject C J) (j : J) : F.filtration.obj j ⟶ F.gr j :=
  cokernel.π _
deriving Epi

@[reassoc]
lemma map_πGr_eq_zero (F : FilteredObject C J) (i j : J) (hij : i ≤ Order.pred j := by grind) :
    dsimp% F.filtration.diagram.map (homOfLE (hij.trans (Order.pred_le j))) ≫ F.πGr j = 0 :=
  F.filtration.map_πGr_eq_zero i j

@[reassoc (attr := simp)]
lemma map_πGr_eq_zero' (F : FilteredObject C J) (j : J) :
    dsimp% F.filtration.diagram.map (homOfLE (Order.pred_le j)) ≫ F.πGr j = 0 :=
  F.map_πGr_eq_zero ..

/-- The short complex `F.filtration i ⟶ F.filtration j ⟶ F.gr j`
when `i ≤ Order.pred j`. It is short exact when `Order.pred j = i`. -/
@[expose, simps, implicit_reducible]
noncomputable def shortComplexGr
    (F : FilteredObject C J) (i j : J) (hij : i ≤ Order.pred j := by grind) :
    ShortComplex C where
  X₁ := F.filtration.obj i
  X₂ := F.filtration.obj j
  X₃ := F.gr j
  f := F.filtration.diagram.map (homOfLE (hij.trans (Order.pred_le j)))
  g := F.πGr j
  zero := by exact F.filtration.map_πGr_eq_zero i j hij

instance (F : FilteredObject C J) (i j : J) (hij : i ≤ Order.pred j) :
    Mono (F.shortComplexGr i j hij).f := by
  dsimp
  infer_instance

instance (F : FilteredObject C J) (i j : J) (hij : i ≤ Order.pred j) :
    Epi (F.shortComplexGr i j hij).g := by
  dsimp
  infer_instance

lemma shortExact_shortComplexGr
    (F : FilteredObject A J) (i j : J) (hij : Order.pred j = i := by grind) :
    (F.shortComplexGr i j (by rw [hij])).ShortExact :=
  F.filtration.shortExact_shortComplexGr i j hij

end

end FilteredObject

end CategoryTheory
