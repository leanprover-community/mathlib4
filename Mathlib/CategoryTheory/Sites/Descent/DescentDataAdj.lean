/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Christian Merten
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.BaseChange
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# ...

-/

@[expose] public section

universe t v' v u' u

namespace CategoryTheory

open Bicategory Opposite Limits

namespace Pseudofunctor

variable {C : Type u} [Category.{v} C]
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (sq₃ : ∀ (i₁ i₂ i₃ : ι), ChosenPullback₃ (sq i₁ i₂) (sq i₂ i₃) (sq i₁ i₃))

namespace DescentDataAdj

section

variable {X₁₂ X₁ X₂ : C}
  {obj₁ : (F.obj (.mk (op X₁))).obj} {obj₂ : (F.obj (.mk (op X₂))).obj}
  {p₁ : X₁₂ ⟶ X₁} {p₂ : X₁₂ ⟶ X₂}
  (hom : obj₁ ⟶ (F.map p₁.op.toLoc).r.toFunctor.obj
    ((F.map p₂.op.toLoc).l.toFunctor.obj obj₂))

def pullHom ⦃Y₁₂ : C⦄ (p₁₂ : Y₁₂ ⟶ X₁₂) (q₁ : Y₁₂ ⟶ X₁) (q₂ : Y₁₂ ⟶ X₂)
    (hq₁ : p₁₂ ≫ p₁ = q₁ := by cat_disch) (hq₂ : p₁₂ ≫ p₂ = q₂ := by cat_disch) :
    obj₁ ⟶ (F.map q₁.op.toLoc).r.toFunctor.obj ((F.map q₂.op.toLoc).l.toFunctor.obj obj₂) :=
  hom ≫ (F.map p₁.op.toLoc).r.toFunctor.map ((F.map p₁₂.op.toLoc).adj.unit.toNatTrans.app _) ≫
    (Adj.rIso (F.mapComp' p₁.op.toLoc p₁₂.op.toLoc q₁.op.toLoc)).inv.toNatTrans.app _ ≫
      (F.map q₁.op.toLoc).r.toFunctor.map
    ((Adj.lIso (F.mapComp' p₂.op.toLoc p₁₂.op.toLoc q₂.op.toLoc)).inv.toNatTrans.app _)

end


section

variable {sq} {obj : ∀ (i : ι), (F.obj (.mk (op (X i)))).obj}
  (hom : ∀ (i₁ i₂ : ι), obj i₁ ⟶ (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.obj
    ((F.map (sq i₁ i₂).p₂.op.toLoc).l.toFunctor.obj (obj i₂)))

def homComp (i₁ i₂ i₃ : ι) : obj i₁ ⟶ (F.map (sq₃ i₁ i₂ i₃).p₁.op.toLoc).r.toFunctor.obj
      ((F.map (sq₃ i₁ i₂ i₃).p₃.op.toLoc).l.toFunctor.obj (obj i₃)) :=
  hom i₁ i₂ ≫ (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
      ((F.map (sq i₁ i₂).p₂.op.toLoc).l.toFunctor.map (hom i₂ i₃)) ≫
        (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
          ((F.baseChange (sq₃ i₁ i₂ i₃).isPullback₂.toCommSq.flip.op.toLoc).toNatTrans.app _) ≫
    (Adj.rIso (F.mapComp' (sq i₁ i₂).p₁.op.toLoc (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc
          (sq₃ i₁ i₂ i₃).p₁.op.toLoc
            (by simp [← Quiver.Hom.comp_toLoc, ← op_comp]))).inv.toNatTrans.app _ ≫
    (F.map (sq₃ i₁ i₂ i₃).p₁.op.toLoc).r.toFunctor.map
      ((Adj.lIso (F.mapComp' (sq i₂ i₃).p₂.op.toLoc (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc
          (sq₃ i₁ i₂ i₃).p₃.op.toLoc
            (by simp [← Quiver.Hom.comp_toLoc, ← op_comp]))).inv.toNatTrans.app _)

end

end DescentDataAdj

open DescentDataAdj

variable (F) in
structure DescentDataAdj where
  obj (i : ι) : (F.obj (.mk (op (X i)))).obj
  hom (i j : ι) : obj i ⟶
    (F.map ((sq i j).p₁.op.toLoc)).r.toFunctor.obj
      ((F.map ((sq i j).p₂.op.toLoc)).l.toFunctor.obj (obj j))
  pullHom_δ_f (i : ι) (δ : (sq i i).Diagonal) :
      pullHom (hom i i) δ.f (𝟙 _) (𝟙 _) =
        (Adjunction.ofCat (F.map (𝟙 (X i)).op.toLoc).adj).unit.app _
  homComp_eq_pullHom (i₁ i₂ i₃ : ι) :
    homComp sq₃ hom i₁ i₂ i₃ =
      pullHom (hom i₁ i₃) (sq₃ i₁ i₂ i₃).p₁₃ (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₃

namespace DescentDataAdj

variable {sq sq₃}

@[ext]
structure Hom (D₁ D₂ : F.DescentDataAdj sq sq₃) where
  hom (i : ι) : D₁.obj i ⟶ D₂.obj i
  comm (i₁ i₂ : ι) :
    D₁.hom i₁ i₂ ≫ (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
        ((F.map (sq i₁ i₂).p₂.op.toLoc).l.toFunctor.map (hom i₂)) =
      hom i₁ ≫ D₂.hom i₁ i₂ := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

@[simps id_hom comp_hom]
instance : Category (F.DescentDataAdj sq sq₃) where
  Hom := Hom
  id _ := { hom _ := 𝟙 _ }
  comp f g := { hom i := f.hom i ≫ g.hom i }

attribute [reassoc] comp_hom

@[ext]
lemma hom_ext {D₁ D₂ : F.DescentDataAdj sq sq₃} {f g : D₁ ⟶ D₂}
    (h : ∀ i, f.hom i = g.hom i) : f = g :=
  Hom.ext (funext h)

@[simps]
def isoMk {D₁ D₂ : F.DescentDataAdj sq sq₃} (e : ∀ (i : ι), D₁.obj i ≅ D₂.obj i)
    (comm : ∀ (i₁ i₂ : ι), D₁.hom i₁ i₂ ≫ (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
      ((F.map (sq i₁ i₂).p₂.op.toLoc).l.toFunctor.map (e i₂).hom) =
        (e i₁).hom ≫ D₂.hom i₁ i₂ := by cat_disch) :
    D₁ ≅ D₂ where
  hom :=
    { hom i := (e i).hom
      comm := comm }
  inv :=
    { hom i := (e i).inv
      comm i₁ i₂ := by
        simp [← cancel_epi (e i₁).hom, ← reassoc_of% comm i₁ i₂, ← Functor.map_comp] }

@[simps, implicit_reducible]
def ofObj (T : (F.obj (.mk (op S))).obj) :
    F.DescentDataAdj sq sq₃ where
  obj i := (F.map (f i).op.toLoc).l.toFunctor.obj T
  hom i₁ i₂ :=
    (F.map (sq i₁ i₂).p₁.op.toLoc).adj.unit.toNatTrans.app _ ≫
      (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
      ((Adj.lIso (F.isoMapOfCommSq (sq i₁ i₂).isPullback.toCommSq.op.toLoc)).inv.toNatTrans.app T)
  pullHom_δ_f := sorry
  homComp_eq_pullHom := sorry

end DescentDataAdj

variable (F) in
@[simps, implicit_reducible]
def toDescentDataAdj : (F.obj (.mk (op S))).obj ⥤ F.DescentDataAdj sq sq₃ where
  obj := .ofObj
  map g :=
    { hom i := (F.map (f i).op.toLoc).l.toFunctor.map g
      comm i₁ i₂ := by
        dsimp
        simp only [dsimp% (F.map (sq i₁ i₂).p₁.op.toLoc).adj.unit.toNatTrans.naturality_assoc
          ((F.map (f i₁).op.toLoc).l.toFunctor.map g),
          dsimp% (Adj.lIso (F.isoMapOfCommSq
            (sq i₁ i₂).isPullback.toCommSq.op.toLoc)).inv.toNatTrans.naturality g,
          Category.assoc, ← Functor.map_comp] }

end Pseudofunctor

end CategoryTheory
