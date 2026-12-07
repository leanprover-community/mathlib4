/-
Copyright (c) 2026 Yannis Monbru-Carcelero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannis Monbru Carcelero
-/
module

public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompleteLattice.MulticoequalizerDiagram
public import Mathlib.Topology.Sets.BaseChangeNhds
public import Mathlib.Topology.Sheaves.Presheaf

/-!
# KPresheaves on a topological space

We define `TopCat.KPresheaf A X` simply as `(Compacts X)ᵒᵖ ⥤ A`,
and inherit the category structure with natural transformations as morphisms.

We define constructions that will allow to state the condition of being a K-sheaf.

We define the functors `toKPresheafFunctor` and `toPresheafFunctor` that gives rise to an adjunction
between `KPresheaf A X` and `Presheaf A X`.

We also define the pushforward of a presheaf by a proper map.
-/

@[expose] public section

universe w v u

open Topology CategoryTheory TopologicalSpace Opposite Limits Compacts

variable {A : Type u} [Category.{v} A] {X : TopCat.{w}}

namespace TopCat

variable (A X) in
/-- The category of `A`-valued K-presheaves on a (bundled) topological space `X` -/
abbrev KPresheaf : Type max u v w := (Compacts X)ᵒᵖ ⥤ A

namespace KPresheaf

/-- If `P` is a K-presheaf, and `K` a compact subset then `P.obj (op K)` is equipped with a
structure of cocone over the diagram defined by the `P.obj (op L)` for `L` a compact
neighbourhood of `K` -/
@[simps, implicit_reducible]
def coconeOfCompacts (P : KPresheaf A X) (K : Compacts X) :
    Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ P) where
  pt := P.obj (op K)
  ι.app K' := P.map <| opHomOfLE (Compacts.subset_of_mem_compactNhds K'.unop.prop)
  ι.naturality _ _ _ := by
    dsimp
    rw [← P.map_comp, Category.comp_id]
    rfl

/-- For `P` a K-presheaf, and `K` a compact subset then `P.obj (op K)` is equipped with a
structure of cocone over the diagram defined by the `P.obj (op (closure (U : Set X))`
for `U` an open neighbourhood of `K` -/
@[simps!, implicit_reducible]
def coconeOfClosureOfOpens (P : KPresheaf A X) (K : Compacts X) :=
  Cocone.whisker K.openRcNhdsToCompactNhds_mono.functor.op <| P.coconeOfCompacts K

variable [T2Space X]

/-- For `K` a compact and `P` a K-presheaf verifying the third axiom of K-sheaves, this is
a recipe to build maps from `P.obj (op K)` by only using the open relatively
compact neighbourhoods and not all the compacts neighbourhoods. -/
@[no_expose]
noncomputable def descOfOpenClosure (P : KPresheaf A X) (K : Compacts X)
    (h : (IsColimit (P.coconeOfCompacts K))) {Z : A}
    (ι : K.openRcNhdsToCompactNhds_mono.functor.op ⋙ (Set.subtypeVal_monotone _).functor.op ⋙ P ⟶
      (Functor.const _).obj Z) :
    P.obj (op K) ⟶ Z :=
  ((Functor.Final.isColimitWhiskerEquiv
    K.openRcNhdsToCompactNhds_mono.functor.op _).symm h).desc (Cocone.mk _ ι)

@[reassoc (attr := simp)]
lemma map_comp_descOfOpenClosure (P : KPresheaf A X) {K : Compacts X} (V : K.openRcNhds)
    (h : (IsColimit (P.coconeOfCompacts K))) {Z : A}
    (ι : K.openRcNhdsToCompactNhds_mono.functor.op ⋙ (Set.subtypeVal_monotone _).functor.op ⋙ P ⟶
      (Functor.const _).obj Z) :
    dsimp% P.map (op (homOfLE (V.property.2.trans subset_closure))) ≫ P.descOfOpenClosure K h ι =
      ι.app (op V) :=
  ((Functor.Final.isColimitWhiskerEquiv
    K.openRcNhdsToCompactNhds_mono.functor.op _).symm h).fac (Cocone.mk _ ι) (op V)

@[ext]
lemma hom_ext_of_isColimit_coconeOfCompacts (P : KPresheaf A X) {K : Compacts X}
    (h : IsColimit (P.coconeOfCompacts K))
    {W : A} {f f' : P.obj (op K) ⟶ W}
    (w : ∀ V, dsimp% (P.coconeOfClosureOfOpens K).ι.app V ≫ f =
      (P.coconeOfClosureOfOpens K).ι.app V ≫ f') :
    f = f' :=
  ((Functor.Final.isColimitWhiskerEquiv K.openRcNhdsToCompactNhds_mono.functor.op
    _).symm h).hom_ext w

/-- The pushforward by a proper map as a functor over K-presheaves -/
@[simps!, implicit_reducible]
def pushforward {Y : TopCat.{w}} (f : X ⟶ Y) (pf : IsProperMap f) :
    KPresheaf A X ⥤ KPresheaf A Y :=
  (Functor.whiskeringLeft ..).obj (Compacts.properPreimage_mono pf).functor.op

end KPresheaf

noncomputable section

namespace Presheaf

variable [HasFilteredColimitsOfSize.{w, w} A] (F : Presheaf A X) {K : Compacts X}

variable (K) in
/-- The `.obj` component of `TopCat.Presheaf.toKPresheafFunctorObj` -/
@[no_expose]
def toKPresheafObj : A := colimit ((Set.subtypeVal_monotone K.openNhds).functor.op ⋙ F)

/-- The canonical map from a value of the presheaf over an open subset to a value of it's
  coresponding K-presheaf -/
@[no_expose]
def ιToKPresheafFunctorObjObj (U : (K.openNhds)) :
    F.obj (op U.val) ⟶ F.toKPresheafObj K :=
  colimit.ι ((Set.subtypeVal_monotone K.openNhds).functor.op ⋙ F) _

@[reassoc (attr := simp)]
lemma toKPresheafFunctorObjObj_w {U V : (K.openNhds)} (i : op U ⟶ op V) :
    F.map i ≫ F.ιToKPresheafFunctorObjObj V = F.ιToKPresheafFunctorObjObj U :=
  colimit.w ((Set.subtypeVal_monotone K.openNhds).functor.op ⋙ F) i

variable (K) in
/-- The cocone structure of `F.toKPresheafFunctorObjObj K` over all values of opens subset
that contains `K` -/
@[simps, implicit_reducible]
def toKPresheafFunctorObjObjCocone :
    Cocone ((Set.subtypeVal_monotone K.openNhds).functor.op ⋙ F) where
  pt := F.toKPresheafObj K
  ι.app U := ιToKPresheafFunctorObjObj F U.unop

variable (K) in
/-- The evidence that `F.toKPresheafFunctorObjObjCocone` is a colimit cocone -/
@[no_expose]
def isColimitToKPresheafFunctorObjObjCocone : IsColimit (toKPresheafFunctorObjObjCocone F K) :=
  colimit.isColimit _

variable {F} in
@[ext]
lemma toKPresheafFunctorObjObj_hom_ext {Y : A} (f g : F.toKPresheafObj K ⟶ Y)
    (h : ∀ U : K.openNhds, F.ιToKPresheafFunctorObjObj U ≫ f = F.ιToKPresheafFunctorObjObj U ≫ g) :
    f = g :=
  (F.isColimitToKPresheafFunctorObjObjCocone K).hom_ext (fun _ ↦ h _)

@[reassoc (attr := simp)]
lemma toKPresheafFunctorObjObj_ι_desc {K : Compacts X}
    (c : Cocone <| (Set.subtypeVal_monotone K.openNhds).functor.op ⋙ F) (U : K.openNhds) :
    F.ιToKPresheafFunctorObjObj U ≫ (isColimitToKPresheafFunctorObjObjCocone F K).desc c =
    c.ι.app (op U) :=
  (isColimitToKPresheafFunctorObjObjCocone F K).fac ..

/-- The canonical map from a value of the presheaf over an open subset relatively compact to a
value of it's coresponding K-presheaf.

It correspond to `ιToKPresheafFunctorObjObj` in the case where we want to work only with
the opens neigbourhoods of `K` that are relatively compact.

In particular, this will allow to prove that the adjunction below is an equivalence of categories
at the level of (K-)sheaves. -/
def ιToKPresheafFunctorObjObjRc (U : (K.openRcNhds)) :
    F.obj (op U.val) ⟶ F.toKPresheafObj K :=
  F.ιToKPresheafFunctorObjObj (K.openRcNhdsToOpenNhds_mono.functor.obj U)

@[reassoc (attr := simp)]
lemma toKPresheafFunctorObjObjRc_w {U V : (K.openRcNhds)} (i : op U ⟶ op V) :
    F.map i ≫ F.ιToKPresheafFunctorObjObjRc V = F.ιToKPresheafFunctorObjObjRc U :=
  F.toKPresheafFunctorObjObj_w <| op (K.openRcNhdsToOpenNhds_mono.functor.map i.unop)

variable (K) in
/-- The cocone structure of `F.toKPresheafFunctorObjObj K` over all values of opens subset
 relatively compact that contains `K` -/
@[simps, implicit_reducible]
def toKPresheafFunctorObjObjRcCocone :
    Cocone ((Set.subtypeVal_monotone K.openRcNhds).functor.op ⋙ F) where
  pt := toKPresheafObj F K
  ι.app U := ιToKPresheafFunctorObjObjRc F U.unop

variable (K) in
/-- The evidence that `F.toKPresheafFunctorObjObjRcCocone` is a colimit cocone -/
def isColimitToKPresheafFunctorObjObjRcCocone [T2Space X] [LocallyCompactSpace X] :
    IsColimit (toKPresheafFunctorObjObjRcCocone F K) :=
  (Functor.Final.isColimitWhiskerEquiv (K.openRcNhdsToOpenNhds_mono.functor.op) _).symm
  (isColimitToKPresheafFunctorObjObjCocone ..)

variable {F} in
@[ext]
lemma toKPresheafFunctorObjObjRC_hom_ext [T2Space X] [LocallyCompactSpace X] {Y : A}
    (f g : F.toKPresheafObj K ⟶ Y)
    (h : ∀ U : K.openRcNhds, F.ιToKPresheafFunctorObjObjRc U ≫ f =
    F.ιToKPresheafFunctorObjObjRc U ≫ g) : f = g :=
  (isColimitToKPresheafFunctorObjObjRcCocone F K).hom_ext (fun _ ↦ h _)

@[reassoc (attr := simp)]
lemma toKPresheafFunctorObjObjRc_ι_desc [T2Space X] [LocallyCompactSpace X] {K : Compacts X}
    (c : Cocone <| (Set.subtypeVal_monotone K.openRcNhds).functor.op ⋙ F) (U : K.openRcNhds) :
    F.ιToKPresheafFunctorObjObjRc U ≫ (isColimitToKPresheafFunctorObjObjRcCocone F K).desc c =
    c.ι.app (op U) :=
  (isColimitToKPresheafFunctorObjObjRcCocone F K).fac ..

/-- The `.map` component of `TopCat.Presheaf.toKPresheafFunctorObj` -/
@[no_expose]
def toKPresheafMap {K L : Compacts X} (i : K ⟶ L) :
    F.toKPresheafObj L ⟶ F.toKPresheafObj K :=
  colimit.pre ((Set.subtypeVal_monotone K.openNhds).functor.op ⋙ F)
    (baseChangeOpenNhds_mono i).functor.op

@[reassoc (attr := simp)]
lemma ι_toKPresheafMap {K L : Compacts X} (i : K ⟶ L) (U : L.openNhds) :
    F.ιToKPresheafFunctorObjObj U ≫ F.toKPresheafMap i =
    F.ιToKPresheafFunctorObjObj ((baseChangeOpenNhds_mono i).functor.obj U) :=
  colimit.ι_pre ((Set.subtypeVal_monotone K.openNhds).functor.op ⋙ F)
  (baseChangeOpenNhds_mono i).functor.op _

/-- The K-presheaf associated to a presheaf -/
@[simps, implicit_reducible]
def toKPresheaf (F : Presheaf A X) : KPresheaf A X where
  obj K := F.toKPresheafObj (K.unop)
  map i := F.toKPresheafMap i.unop

variable {F} in
@[ext]
lemma toKPresheafFunctorObjObj_hom_ext' {Y : A} {K : (Compacts X)ᵒᵖ}
    (f g : F.toKPresheaf.obj K ⟶ Y)
    (h : ∀ U : K.unop.openNhds, F.ιToKPresheafFunctorObjObj U ≫ f =
      F.ιToKPresheafFunctorObjObj U ≫ g) :
    f = g :=
  toKPresheafFunctorObjObj_hom_ext _ _ h

@[simp, reassoc]
lemma toKPresheafMap_comp {K L M : Compacts X} (i : K ⟶ L) (j : L ⟶ M) :
    F.toKPresheafMap (i ≫ j) = F.toKPresheafMap j ≫
    F.toKPresheafMap i :=
  F.toKPresheaf.map_comp ..

/-- The `.app` component of `TopCat.Presheaf.toKPresheafFunctorMap` -/
@[no_expose]
def toKPresheafFunctorMapApp {F1 F2 : Presheaf A X} (τ : F1 ⟶ F2) (K : Compacts X) :
    F1.toKPresheafObj K ⟶ F2.toKPresheafObj K :=
  colimMap <| Functor.whiskerLeft _ τ

@[reassoc (attr := simp)]
lemma ι_toKPresheafFunctorMapApp {F1 F2 : Presheaf A X} (τ : F1 ⟶ F2) {K : Compacts X}
    (U : K.openNhds) : F1.ιToKPresheafFunctorObjObj U ≫ toKPresheafFunctorMapApp τ K =
    τ.app (op U.val) ≫ F2.ιToKPresheafFunctorObjObj U :=
  ι_colimMap ..

/-- The morphism of `K`-presheaves that induces by a morphism of presheaves. -/
@[simps]
def toKPresheafFunctorMap {F1 F2 : Presheaf A X} (τ : F1 ⟶ F2) :
    F1.toKPresheaf ⟶ F2.toKPresheaf where
  app K := toKPresheafFunctorMapApp τ K.unop

/-- The functor sending presheaves into K-presheaves -/
@[simps, implicit_reducible]
def toKPresheafFunctor : Presheaf A X ⥤ KPresheaf A X where
  obj := toKPresheaf
  map := toKPresheafFunctorMap

variable {F} in
@[ext]
lemma toKPresheafFunctorObjObj_hom_ext'' {Y : A} {K : (Compacts X)ᵒᵖ}
    (f g : (toKPresheafFunctor.obj F).obj K ⟶ Y)
    (h : ∀ U : K.unop.openNhds, F.ιToKPresheafFunctorObjObj U ≫ f =
      F.ιToKPresheafFunctorObjObj U ≫ g) :
    f = g :=
  toKPresheafFunctorObjObj_hom_ext _ _ h

end Presheaf

namespace KPresheaf

open Opens

variable [HasCofilteredLimitsOfSize.{w, w} A] (G : KPresheaf A X) {U : Opens X}

variable (U) in
/-- The `.obj` component of `TopCat.KPresheaf.toPresheafFunctorObj` -/
@[no_expose]
def toPresheafObj (U : Opens X) : A :=
  limit ((Set.subtypeVal_monotone U.compactsInside).functor.op ⋙ G)

/-- The canonical map to a value of the K-presheaf over a compact subset to a value of it's
coresponding presheaf -/
@[no_expose]
def πToPresheafObj (K : U.compactsInside) :
    G.toPresheafObj U ⟶ G.obj (op K.val) :=
  limit.π ((Set.subtypeVal_monotone U.compactsInside).functor.op ⋙ G) _

@[reassoc (attr := simp)]
lemma toPresheafObj_w {K L : U.compactsInside} (i : op K ⟶ op L) :
    G.πToPresheafObj K ≫ G.map i = G.πToPresheafObj L := limit.w _ i

variable (U) in
/-- The cone structure of `G.toPresheafFunctorObjObj U` over all values of compact subsets
inside `U` -/
@[simp, implicit_reducible]
def toPresheafFunctorObjObjCone :
    Cone ((Set.subtypeVal_monotone U.compactsInside).functor.op ⋙ G) where
  pt := G.toPresheafObj U
  π.app U := πToPresheafObj G U.unop

variable (U) in
/-- The evidence that `G.toPresheafFunctorObjObjCone` is a limit cone. -/
@[no_expose]
def isLimitToPresheafFunctorObjObjCone : IsLimit (toPresheafFunctorObjObjCone G U) :=
  limit.isLimit _

variable {G} in
@[ext]
lemma toPresheafFunctorObjObj_hom_ext {Y : A} (f g : Y ⟶ G.toPresheafObj U)
    (h : ∀ K : U.compactsInside, (f ≫ G.πToPresheafObj K =
    g ≫ G.πToPresheafObj K)) : f = g :=
  (G.isLimitToPresheafFunctorObjObjCone _).hom_ext (fun _ ↦ h _)

@[reassoc (attr := simp)]
lemma toPresheafFunctorObjObj_lift_π {U : Opens X}
    (c : Cone <| (Set.subtypeVal_monotone U.compactsInside).functor.op ⋙ G) (K : U.compactsInside) :
    (G.isLimitToPresheafFunctorObjObjCone _).lift c ≫ G.πToPresheafObj K =
  c.π.app (op K) := limit.lift_π c (op K)

/-- The `.map` component of `TopCat.KPresheaf.toPresheafFunctorObj` -/
@[no_expose]
def toPresheafMap {U V : Opens X} (i : U ⟶ V) :
    G.toPresheafObj V ⟶ G.toPresheafObj U :=
  limit.pre ((Set.subtypeVal_monotone V.compactsInside).functor.op ⋙ G)
  (baseChangeCompactsInside_mono i).functor.op

@[reassoc (attr := simp)]
lemma toPresheafMap_π {U V : Opens X} (i : U ⟶ V) (K : U.compactsInside) :
    G.toPresheafMap i ≫ G.πToPresheafObj K =
    G.πToPresheafObj ((baseChangeCompactsInside_mono i).functor.obj K) :=
  limit.pre_π _ (baseChangeCompactsInside_mono i).functor.op (op K)

/-- The presheaf associated to a K-presheaf -/
@[simps, implicit_reducible]
def toPresheaf (G : KPresheaf A X) : Presheaf A X where
  obj U := G.toPresheafObj U.unop
  map i := G.toPresheafMap i.unop

variable {G} in
@[ext]
lemma toPresheafFunctorObjObj_hom_ext' {Y : A} {U : (Opens X)ᵒᵖ}
    (f g : Y ⟶ G.toPresheaf.obj U)
    (h : ∀ K : U.unop.compactsInside, (f ≫ G.πToPresheafObj K =
    g ≫ G.πToPresheafObj K)) : f = g :=
  toPresheafFunctorObjObj_hom_ext _ _ h

/-- The `.app` component of `TopCat.KPresheaf.toPresheafFunctorMap` -/
@[no_expose]
def toPresheafFunctorMapApp {G1 G2 : KPresheaf A X} (σ : G1 ⟶ G2) (U : Opens X) :
    G1.toPresheafObj U ⟶ G2.toPresheafObj U :=
  limMap <| Functor.whiskerLeft _ σ

@[reassoc (attr := simp)]
lemma toPresheafFunctorMapApp_π {G1 G2 : KPresheaf A X} (σ : G1 ⟶ G2) {U : Opens X}
    (K : U.compactsInside) : toPresheafFunctorMapApp σ U ≫ G2.πToPresheafObj K =
    G1.πToPresheafObj K ≫ σ.app (op K.val) := limMap_π _ (op K)

/-- The natural transformation between presheaves induced by a natural transformation between
their coresponding K-presheaves -/
@[simps]
def toPresheafFunctorMap {G1 G2 : KPresheaf A X} (σ : G1 ⟶ G2) :
    G1.toPresheaf ⟶ G2.toPresheaf where
  app U := toPresheafFunctorMapApp σ U.unop

@[simp]
lemma toPresheafFunctorMapId {G : KPresheaf A X} : toPresheafFunctorMap (𝟙 G) = 𝟙 _:= by
  aesop

/-- The functor sending K-presheaves into presheaves -/
@[simps, implicit_reducible]
def toPresheafFunctor : KPresheaf A X ⥤ Presheaf A X where
  obj := toPresheaf
  map := toPresheafFunctorMap

variable {G} in
@[ext]
lemma toPresheafFunctorObjObj_hom_ext'' {Y : A} {U : (Opens X)ᵒᵖ}
    (f g : Y ⟶ (toPresheafFunctor.obj G).obj U)
    (h : ∀ K : U.unop.compactsInside, (f ≫ G.πToPresheafObj K =
    g ≫ G.πToPresheafObj K)) : f = g :=
  toPresheafFunctorObjObj_hom_ext _ _ h

end KPresheaf

namespace KPresheaf

variable [HasFilteredColimitsOfSize.{w, w} A] [HasCofilteredLimitsOfSize.{w, w} A]

open TopCat Presheaf Compacts Opens

namespace adjunction

variable {F : Presheaf A X} {G : KPresheaf A X} (τ : F.toKPresheaf ⟶ G)
  (σ : F ⟶ G.toPresheaf) (K : Compacts X) (U : Opens X)

/-- The cone to build `KPresheaf.adjunction.homEquivToFunhomEquivToFun` -/
@[simps, implicit_reducible]
def homEquivToFunCone : Cone <| (Set.subtypeVal_monotone U.compactsInside).functor.op ⋙ G where
  pt := F.obj (op U)
  π.app K := F.ιToKPresheafFunctorObjObj (openNhdsOfCompactsInside K.unop) ≫ τ.app (op K.unop.val)
  π.naturality {_ _} _ := by
    simp [← τ.naturality]
    rfl

/-- The function from `F.toKPresheafFunctorObj ⟶ G` to `F ⟶ G.toPresheafFunctorObj` -/
@[simps]
def homEquivToFun : F ⟶ G.toPresheaf where
 app U := (G.isLimitToPresheafFunctorObjObjCone U.unop).lift (homEquivToFunCone τ U.unop)
 naturality {U V} i := by
  ext K
  simpa [baseChangeCompactsInside] using toKPresheafFunctorObjObj_w_assoc _ (show
    op (openNhdsOfCompactsInside (baseChangeCompactsInside i.unop K)) ⟶
    op (openNhdsOfCompactsInside K) from i) _

/-- The cocone to build `KPresheaf.adjunction.homEquivInvFunhomEquivToFun` -/
@[simps, implicit_reducible]
def homEquivInvFunCocone : Cocone <| (Set.subtypeVal_monotone K.openNhds).functor.op ⋙ F where
  pt := G.obj (op K)
  ι.app U := σ.app _ ≫ G.πToPresheafObj (compactsInsideOfOpenNhds U.unop)

/-- The function from `F ⟶ G.toPresheafFunctorObj` to `F.toKPresheafFunctorObj ⟶ G` -/
@[simps]
def homEquivInvFun : F.toKPresheaf ⟶ G where
  app K := (F.isColimitToKPresheafFunctorObjObjCocone K.unop).desc (homEquivInvFunCocone σ _)
  naturality {K L} i := by
    ext U
    simpa [baseChangeOpenNhds] using whisker_eq _ (toPresheafObj_w G (show
      op (compactsInsideOfOpenNhds U) ⟶ op (compactsInsideOfOpenNhds (baseChangeOpenNhds i.unop U))
      from i)).symm

variable (F) in
/-- The bijection between `F.toKPresheafFunctorObj ⟶ G` to `F ⟶ G.toPresheafFunctorObj` -/
def homEquiv : (F.toKPresheaf ⟶ G) ≃ (F ⟶ G.toPresheaf) where
 toFun := homEquivToFun
 invFun := homEquivInvFun
 left_inv _ := by aesop
 right_inv _ := by aesop

end adjunction

attribute [local simp] adjunction.homEquiv in
/-- The adjunction between `toKpresheafFunctor` and `toPresheafFunctor` -/
def adjunction : (toKPresheafFunctor (A := A) (X := X)) ⊣ (toPresheafFunctor) :=
  Adjunction.mkOfHomEquiv ⟨adjunction.homEquiv, by aesop, by aesop⟩

attribute [local simp] adjunction adjunction.homEquiv in
@[simp]
lemma adjunctionUnitEq (F : Presheaf A X) (U : (Opens X)ᵒᵖ) (K : U.unop.compactsInside) :
    (adjunction.unit.app F).app U ≫ (F.toKPresheaf.πToPresheafObj K) =
    F.ιToKPresheafFunctorObjObj (openNhdsOfCompactsInside K):= by
  aesop

attribute [local simp] adjunction adjunction.homEquiv in
@[simp]
lemma adjunctionCounitEq (G : KPresheaf A X) (K : (Compacts X)ᵒᵖ) (U : K.unop.openNhds) :
    (G.toPresheaf.ιToKPresheafFunctorObjObj U) ≫ (adjunction.counit.app G).app K =
    G.πToPresheafObj (compactsInsideOfOpenNhds U):= by
  aesop

end KPresheaf

end

end TopCat
