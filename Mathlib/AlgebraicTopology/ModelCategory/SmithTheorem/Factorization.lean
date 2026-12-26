/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.CategoryTheory.SmallObject.Basic

import Mathlib.CategoryTheory.Comma.LocallySmall
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

/-!
# A factorization lemma

In this file, we obtain Lemma 1.8 from {cite "beke-2000"}[the paper by Tibor Beke]
which is an important step towards the proof of a theorem by Jeffrey Smith which allows
to construct model category structures. Let `C` be a locally small category with colimits.
Let `J`, `I` and `W` be classes of morphisms in `C`. We assume that `I` is a small family
of morphisms with `κ`-presentable domains (where `κ` is a regular cardinal), that `W` has
the two out of three property, and that `I.rlp.llp ⊓ W` is stable under cobase change,
transfinite compositions and coproducts. Moreover, we assume that `J ≤ I.rlp.llp ⊓ W`
and that any morphism `i ⟶ w` between arrows such that `i` belongs to `I` and `w` to `W`
factors through a morphism in `J`. Then, any morphism `f : X ⟶ Y` satisfying `W`
can be factored as a composition `a ≫ b = f` with `a` in `J.rlp.llp` and `b` in `I.rlp`
(see `HomotopicalAlgebra.SmithTheorem.exists_factorization`).
In this file, all the definitions are private apart from the main lemma
`exists_factorization`, the more precise version `exists_factorization'`
in which `a` is a relative `J`-cell complex, and the important lemma `llp_rlp`
which says that `J.rlp.llp = I.rlp.llp ⊓ W` when `W` is stable under retracts and `J`
admits the small object argument. (In Smith's theorem, there will be no
given class `J`: its existence under suitable assumptions (which involve the solution
set condition) will be given by the results in the file
`Mathlib/AlgebraicTopology/ModelCategory/SmithTheorem/Small.lean`.)

The proof proceeds as follows. The given morphism `f : X ⟶ Y` can be thought
as an object in the category `Over Y`. We do a construction by transfinite induction
in this category that is similar to the construction in the small object argument
in the file `Mathlib/CategoryTheory/SmallObject/IsCardinalForSmallObjectArgument.lean`.
Given an object `g : Over Y`, we introduce a type `Index I W g` which is empty
if `g.hom` does not belong to `W` and otherwise consists in the data of
an arrow `l : Arrow C` in `I` with a morphism `l ⟶ Arrow.mk g.hom`.
Given such an `i : Index I W g`, we choose an arrow `m : Arrow C` in `J`
through which the morphism of arrows `l ⟶ Arrow.mk g.hom` factors (the type of
all such factorizations is denoted `i.Factorization J`.).
This allows to consider the coproduct (indexed by `i : Index I W g`) of all
these morphisms `m` (this is the left map in the diagram below),
to form an object `succObj g _` which is over `Y`.

```
∐ m.left  ------->   g.left _
|                     |    \
|                     |     \
v          inr        v      >
∐ m.right -----> succObj g _ -> Y
```

The transfinite iteration of this construction over `κ.ord.ToType` gives
the expected factorization.

## References

* {cite "beke-2000"}[Tibor Beke, _Sheafifiable homotopy model categories_]

-/

universe w

namespace HomotopicalAlgebra.SmithTheorem

open CategoryTheory Limits SmallObject

variable {C : Type*} [Category* C] {J I W : MorphismProperty C}

namespace ExistsFactorization

variable {X Y : C} (f : X ⟶ Y) (g : Over Y)

variable (I W) in
/-- Given two classes of morphisms `I` and `W` and `g : Over Y`, this structure
is empty when `g.hom` does not belong to `W`. Otherwise, it consists of arrows
`l` in `I` equipped with a morphism of arrows `l ⟶ Arrow.mk g.hom`. -/
structure Index where
  /-- the arrow equipped with a morphism to `Arrow.mk g.hom` -/
  l : Arrow C
  hl : I l.hom
  /-- the morphism of arrows -/
  γ : l ⟶ Arrow.mk g.hom
  prop : W g.hom

namespace Index

variable {g} (i : Index I W g)

/-- With `i : Index I W g`, this structure contains all possible factorizations
of the morphism of arrows `i.γ` such that the intermediate arrow satisfies `J`. -/
structure Factorization (J : MorphismProperty C) where
  /-- the intermediate arrow in the factorization -/
  m : Arrow C
  hm : J m.hom
  /-- the first morphism of arrows in the factorization-/
  α : i.l ⟶ m
  /-- the second morphism of arrows in the factorization-/
  β : m ⟶ Arrow.mk g.hom
  fac : α ≫ β = i.γ := by cat_disch

namespace Factorization

variable {i} {Φ : i.Factorization J}

attribute [reassoc (attr := simp)] fac

@[reassoc (attr := simp)]
lemma fac_left : dsimp% Φ.α.left ≫ Φ.β.left = i.γ.left := by
  rw [← Arrow.comp_left Φ.α Φ.β, Φ.fac]

@[reassoc (attr := simp)]
lemma fac_right : Φ.α.right ≫ Φ.β.right = i.γ.right := by
  rw [← Arrow.comp_right Φ.α Φ.β, Φ.fac]

end Factorization

variable (hJ : ∀ {i w : Arrow C} (sq : i ⟶ w) (_ : I i.hom) (_ : W w.hom),
  ∃ (j : Arrow C) (_ : J j.hom) (a : i ⟶ j) (b : j ⟶ w), a ≫ b = sq)

include hJ in
lemma nonempty_factorization :
    Nonempty (i.Factorization J) := by
  obtain ⟨j, hj, a, b, fac⟩ := hJ i.γ i.hl i.prop
  exact ⟨{ m := j.hom, hm := hj, α := a, β := b }⟩

/-- When it exists, this is a choice of term in `i.Factorization J`
for any `i : Index I W g`. -/
@[irreducible]
noncomputable def factorization : i.Factorization J :=
  Nonempty.some (i.nonempty_factorization hJ)

end Index

variable (I) in
lemma isEmpty_index (hg : ¬ W g.hom) : IsEmpty (Index I W g) where
  false i := hg i.prop

variable [MorphismProperty.IsSmall.{w} I] [LocallySmall.{w} C]

variable (I W) in
instance : Small.{w} (Index I W g) := by
  by_cases hg : W g.hom
  · let φ (x : Σ (l : I.toSet), l.val ⟶ Arrow.mk g.hom) : Index I W g :=
      { l := x.1.val.hom, hl := x.1.prop, γ := x.2, prop := hg }
    exact small_of_surjective (f := φ) (fun i ↦ ⟨⟨⟨i.l, i.hl⟩, i.γ⟩, rfl⟩)
  · have := isEmpty_index I g hg
    infer_instance

variable [HasCoproducts.{w} C]

instance : HasCoproductsOfShape (Index I W g) C :=
  hasCoproductsOfShape_of_small.{w} C (Index I W g)

variable (hJ₁ : ∀ {i w : Arrow C} (sq : i ⟶ w) (_ : I i.hom) (_ : W w.hom),
  ∃ (j : Arrow C) (_ : J j.hom) (a : i ⟶ j) (b : j ⟶ w), a ≫ b = sq)

/-- Given `g : Over Y`, this is the coproduct over all `i : Index I W g`
of the left object in a choice of factorization of `i.γ` though an arrow satisfying `J`. -/
noncomputable abbrev sigmaSrc : C :=
  ∐ fun (i : Index I W g) ↦ (i.factorization hJ₁).m.left

/-- Given `g : Over Y`, this is the coproduct over all `i : Index I W g`
of the right object in a choice of factorization of `i.γ` though an arrow satisfying `J`. -/
noncomputable abbrev sigmaTgt : C :=
  ∐ fun (i : Index I W g) ↦ (i.factorization hJ₁).m.right

/-- The morphism `sigmaSrc g hJ₁ ⟶ sigmaTgt g hJ₁`. -/
noncomputable abbrev sigmaMap : sigmaSrc g hJ₁ ⟶ sigmaTgt g hJ₁ :=
  Limits.Sigma.map (fun i ↦ (i.factorization hJ₁).m.hom)

/-- The morphism `sigmaSrc g hJ₁ ⟶ g.left`. -/
noncomputable abbrev sigmaDesc : sigmaSrc g hJ₁ ⟶ g.left :=
  Sigma.desc (fun i ↦ (i.factorization hJ₁).β.left)

variable [HasPushouts C]

/-- The pushout of `sigmaDesc g hJ₁` and `sigmaMap g hJ₁`. (See the diagram in
the docstring of this file.) -/
noncomputable abbrev succObj : C :=
  pushout (sigmaDesc g hJ₁) (sigmaMap g hJ₁)

/-- The morphism `sigmaTgt g hJ₁ ⟶ succObj g hJ₁`. -/
noncomputable abbrev inr : sigmaTgt g hJ₁ ⟶ succObj g hJ₁ :=
  pushout.inr _ _

/-- The morphism `g.left ⟶ succObj g hJ₁`. -/
noncomputable abbrev ιSuccObj : g.left ⟶ succObj g hJ₁ :=
  pushout.inl _ _

/-- The morphism `succObj g hJ₁ ⟶ Y`. -/
noncomputable abbrev πSuccObj : succObj g hJ₁ ⟶ Y :=
  pushout.desc g.hom (Sigma.desc (fun i ↦ (i.factorization hJ₁).β.right))

@[reassoc (attr := simp)]
lemma m_hom_ι_inr (i : Index I W g) :
    (i.factorization hJ₁).m.hom ≫
      Sigma.ι (fun i ↦ (i.factorization hJ₁).m.right) i ≫ inr g hJ₁ =
        (i.factorization hJ₁).β.left ≫ ιSuccObj g hJ₁ := by
  simpa using (Sigma.ι (fun i ↦ (i.factorization hJ₁).m.left) i ≫=
    pushout.condition (f := sigmaDesc g hJ₁) (g := sigmaMap g hJ₁)).symm

/-- The morphism `ιSuccObj g hJ₁` is obtained by attaching `J`-cells.
(This is mostly by definition. The index type for cells is shrunk to the
universe `w` in the definition `attachCells` below.) -/
@[simps, implicit_reducible]
noncomputable def attachCells' : AttachCells J.homFamily (ιSuccObj g hJ₁) where
  ι := Index I W g
  π i := ⟨(i.factorization hJ₁).m, (i.factorization hJ₁).hm⟩
  cofan₁ := _
  cofan₂ := _
  isColimit₁ := coproductIsCoproduct _
  isColimit₂ := coproductIsCoproduct _
  m := sigmaMap g hJ₁
  g₁ := sigmaDesc g hJ₁
  g₂ := inr g hJ₁
  isPushout := IsPushout.of_hasPushout (sigmaDesc g hJ₁) (sigmaMap g hJ₁)

instance : Small.{w} (attachCells' g hJ₁).ι := by
  dsimp
  infer_instance

/-- The morphism `ιSuccObj g hJ₁` is obtained by attaching `J`-cells. -/
@[simps!, implicit_reducible]
noncomputable def attachCells : AttachCells.{w} J.homFamily (ιSuccObj g hJ₁) :=
  (attachCells' g hJ₁).reindex (equivShrink.{w} _).symm

lemma pushouts_coproducts_ιSuccObj :
    (MorphismProperty.coproducts.{w} J).pushouts (ιSuccObj g hJ₁) := by
  simpa using (attachCells g hJ₁).pushouts_coproducts

variable (hJ₂ : J ≤ I.rlp.llp ⊓ W)

include hJ₂ in
lemma ιSuccObj_mem [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange]
    [MorphismProperty.IsStableUnderCoproducts.{w} (I.rlp.llp ⊓ W)] :
    (I.rlp.llp ⊓ W) (ιSuccObj g hJ₁) :=
  have : (I.rlp.llp ⊓ W).IsStableUnderCoproductsOfShape (Index I W g) :=
    .of_equivalence (Discrete.equivalence (equivShrink.{w} (Index I W g)).symm)
  ((I.rlp.llp ⊓ W).of_isPushout
    (IsPushout.of_hasPushout _ _) (MorphismProperty.colimMap _
      (fun ⟨i⟩ ↦ hJ₂ _ ((i.factorization hJ₁).hm))))

/-- The successor structure in the category `Over Y` starting with `f : Y ⟶ X`
and with the successor given by `πSuccObj`. -/
@[simps, implicit_reducible]
noncomputable def succStruct : SuccStruct (Over Y) where
  X₀ := Over.mk f
  succ g := Over.mk (πSuccObj g hJ₁)
  toSucc g := Over.homMk (ιSuccObj g hJ₁)

include hJ₂ in
lemma prop_succStruct_succ_hom [W.HasTwoOutOfThreeProperty]
    [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange]
    [MorphismProperty.IsStableUnderCoproducts.{w} (I.rlp.llp ⊓ W)] (hg : W g.hom) :
    W ((succStruct f hJ₁).succ g).hom :=
  W.of_precomp _ _ ((ιSuccObj_mem g hJ₁ hJ₂).2) (by simpa)

/-- If a morphism in `Over Y` is a morphism from an arrow to its successor,
then `φ.left` is obtained by attaching `J`-cells. -/
noncomputable def attachCellsOfProp {Z₀ Z₁ : Over Y} (φ : Z₀ ⟶ Z₁)
    (hφ : (succStruct f hJ₁).prop φ) :
    AttachCells.{w} J.homFamily φ.left :=
  (attachCells Z₀ hJ₁).ofArrowIso
    ((Over.forget Y).mapArrow.mapIso hφ.arrowIso.symm)

include hJ₂ in
lemma prop_succStruct_le_inverseImage_rlp_llp_inter
    [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange]
    [MorphismProperty.IsStableUnderCoproducts.{w} (I.rlp.llp ⊓ W)] :
    (succStruct f hJ₁).prop ≤ (I.rlp.llp ⊓ W).inverseImage
      (Over.forget Y) := by
  intro Z₀ Z₁ φ hφ
  simp only [MorphismProperty.inverseImage_iff, Over.forget_obj, Over.forget_map]
  have : (MorphismProperty.coproducts.{w} (I.rlp.llp ⊓ W)).pushouts φ.left :=
    MorphismProperty.pushouts_monotone
      (MorphismProperty.coproducts_monotone (by simpa using hJ₂)) _
      ((attachCellsOfProp f hJ₁ φ hφ).pushouts_coproducts)
  exact MorphismProperty.pushouts_le _ (by simpa)

lemma exists_lift {Z₀ Z₁ : Over Y} (φ : Z₀ ⟶ Z₁) (hφ : (succStruct f hJ₁).prop φ)
    (h₀ : W Z₀.hom)
    {A B : C} (i : A ⟶ B) (hi : I i) (t : A ⟶ Z₀.left) (b : B ⟶ Y)
    (fac : t ≫ Z₀.hom = i ≫ b) :
    ∃ (l : B ⟶ Z₁.left), i ≫ l = t ≫ φ.left ∧ l ≫ Z₁.hom = b := by
  obtain rfl := hφ.succ_eq
  obtain rfl : φ = (succStruct f hJ₁).toSucc Z₀ := by simpa using hφ.fac
  let y : Index I W Z₀ := { l := i, hl := hi, γ := Arrow.homMk t b, prop := h₀ }
  refine ⟨(by exact (y.factorization hJ₁).α.right) ≫ Sigma.ι _ y ≫ inr Z₀ hJ₁,
    ?_, by cat_disch⟩
  rw [← dsimp% [y] Arrow.w_assoc (y.factorization hJ₁).α]
  cat_disch

end ExistsFactorization

open ExistsFactorization

variable [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange] [W.HasTwoOutOfThreeProperty]
  [MorphismProperty.IsStableUnderTransfiniteComposition.{w} (I.rlp.llp ⊓ W)]
  [MorphismProperty.IsStableUnderCoproducts.{w} (I.rlp.llp ⊓ W)]
  (hJ₁ : ∀ {i w : Arrow C} (sq : i ⟶ w) (_ : I i.hom) (_ : W w.hom),
    ∃ (j : Arrow C) (_ : J j.hom) (a : i ⟶ j) (b : j ⟶ w), a ≫ b = sq)
  (hJ₂ : J ≤ I.rlp.llp ⊓ W)
  [HasColimitsOfSize.{w, w} C] [MorphismProperty.IsSmall.{w} I] [LocallySmall.{w} C]
  (κ : Cardinal.{w}) [Fact κ.IsRegular]
  (hκ : ∀ {A B : C} (i : A ⟶ B), I i → IsCardinalPresentable A κ)

include hJ₁ hJ₂ hκ in
public lemma exists_factorization' [OrderBot κ.ord.ToType] {X Y : C} (f : X ⟶ Y) (hf : W f) :
    ∃ (Z : C) (a : X ⟶ Z) (b : Z ⟶ Y)
      (_ : RelativeCellComplex.{w} (basicCell := fun (_ : κ.ord.ToType) ↦ J.homFamily) a)
      (_ : I.rlp b), a ≫ b = f := by
  have : NoMaxOrder κ.ord.ToType :=
    Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  let σ := succStruct f hJ₁
  have hι (j : κ.ord.ToType) :
      (I.rlp.llp ⊓ W) ((σ.ιIterationFunctor κ.ord.ToType).app j).left := by
    refine (MorphismProperty.arrow_mk_iso_iff _ ?_).2
      ((((σ.transfiniteCompositionOfShapeιIteration κ.ord.ToType).iic j).ofLE
      (prop_succStruct_le_inverseImage_rlp_llp_inter f hJ₁ hJ₂)).mem_map
      (j := ⟨j, by simp⟩) (homOfLE bot_le))
    exact Arrow.isoMk ((Over.forget _).mapIso
      (σ.transfiniteCompositionOfShapeιIteration κ.ord.ToType).isoBot.symm) (Iso.refl _)
  refine ⟨(σ.iteration κ.ord.ToType).left, (σ.ιIteration κ.ord.ToType).left,
    (σ.iteration κ.ord.ToType).hom,
      { toTransfiniteCompositionOfShape :=
          (σ.transfiniteCompositionOfShapeιIteration
            κ.ord.ToType).toTransfiniteCompositionOfShape.map (Over.forget Y)
        attachCells j hj :=
          attachCellsOfProp f hJ₁ _ ((σ.transfiniteCompositionOfShapeιIteration
            κ.ord.ToType).map_mem j hj) }, fun A B i hi ↦ ⟨fun {t b} sq ↦ ?_⟩, by simp [σ]⟩
  have := hκ i hi
  obtain ⟨x, t, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    (isColimitOfPreserves (Over.forget _)
      (σ.isColimitIterationCocone κ.ord.ToType)) t
  obtain ⟨l, fac₁, fac₂⟩ := exists_lift f hJ₁ _
    ((σ.transfiniteCompositionOfShapeιIteration κ.ord.ToType).map_mem x (not_isMax x))
      (W.of_precomp _ _ (hι x).2 (by simpa)) i hi t b (by simpa using sq.w)
  exact ⟨⟨{
    l := l ≫ ((σ.iterationCocone κ.ord.ToType).ι.app (Order.succ x)).left
    fac_left := by
      simpa [reassoc_of% fac₁] using
        t ≫= (Over.forget _).congr_map
          ((σ.iterationCocone κ.ord.ToType).w (homOfLE (Order.le_succ x)))
  }⟩⟩

include hJ₁ hJ₂ hκ in
open MorphismProperty in
public lemma exists_factorization {X Y : C} (f : X ⟶ Y) (hf : W f) :
    ∃ (Z : C) (a : X ⟶ Z) (b : Z ⟶ Y), J.rlp.llp a ∧ I.rlp b ∧ a ≫ b = f := by
  have : Nonempty κ.ord.ToType := by
    simpa using Cardinal.IsRegular.ne_zero Fact.out
  let : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  obtain ⟨Z, a, b, ha, hb, fac⟩ := exists_factorization' hJ₁ hJ₂ κ hκ f hf
  refine ⟨Z, a, b,
    transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp J κ.ord.ToType _ ?_, hb, fac⟩
  simpa using ha.transfiniteCompositionOfShape.mem

include hJ₁ hJ₂ hκ in
open MorphismProperty in
public lemma llp_rlp [W.IsStableUnderRetracts] [HasSmallObjectArgument.{w} J] :
    J.rlp.llp = I.rlp.llp ⊓ W := by
  refine le_antisymm ?_ (fun X Y f ⟨hf₁, hf₂⟩ ↦ ?_)
  · rwa [J.llp_rlp_of_hasSmallObjectArgument, retracts_le_iff,
      transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
  · obtain ⟨Z, a, b, ha, hb, fac⟩ := exists_factorization hJ₁ hJ₂ κ hκ f hf₂
    have := hf₁ _ hb
    exact MorphismProperty.of_retract (.ofLeftLiftingProperty fac) ha

end HomotopicalAlgebra.SmithTheorem
