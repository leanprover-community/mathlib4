/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The projective model category structure on `Arrow C`

If `C` is a model category, we define a model category structure on `Arrow C`
such that fibrations and weak equivalences are defined in an obvious manner,
while cofibrations are morphisms `f : X ⟶ Y` such that `f.left` and
the obvious morphism `pushout f.left X.hom ⟶ Y.right` are cofibrations.

-/

public section

open CategoryTheory MorphismProperty Limits

namespace HomotopicalAlgebra

variable {C : Type*} [Category* C]

section

variable [CategoryWithWeakEquivalences C]

/-- If `f : X ⟶ Y` is a morphism in the category `Arrow C`, we say that
`f` is a weak equivalence if both `f.left` and `f.right` are weak equivalences. -/
instance : CategoryWithWeakEquivalences (Arrow C) where
  weakEquivalences := (weakEquivalences C).arrow

lemma weakEquivalences_arrow :
    weakEquivalences (Arrow C) = (weakEquivalences C).arrow := rfl

lemma weakEquivalence_arrow_iff {X Y : Arrow C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ WeakEquivalence f.left ∧ WeakEquivalence f.right := by
  simp [weakEquivalence_iff, weakEquivalences_arrow]

instance {X Y : Arrow C} (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence f.left :=
  ((weakEquivalence_arrow_iff f).1 inferInstance).1

instance {X Y : Arrow C} (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence f.right :=
  ((weakEquivalence_arrow_iff f).1 inferInstance).2

instance [(weakEquivalences C).HasTwoOutOfThreeProperty] :
    (weakEquivalences (Arrow C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_arrow]
  infer_instance

end

namespace projectiveStructureArrow

section

variable [CategoryWithFibrations C]

/-- For the projective model category structure on `Arrow C`, the fibrations
are the morphisms `f : X ⟶ Y` such that `f.left` and `f.right` are fibrations. -/
scoped instance : CategoryWithFibrations (Arrow C) where
  fibrations := (fibrations C).arrow

lemma fibrations_eq :
    fibrations (Arrow C) = (fibrations C).arrow := rfl

lemma fibration_arrow_iff {X Y : Arrow C} (f : X ⟶ Y) :
    Fibration f ↔ Fibration f.left ∧ Fibration f.right := by
  simp [fibration_iff, fibrations_eq]

instance {X Y : Arrow C} (f : X ⟶ Y) [Fibration f] :
    Fibration f.left :=
  ((fibration_arrow_iff f).1 inferInstance).1

instance {X Y : Arrow C} (f : X ⟶ Y) [Fibration f] :
    Fibration f.right :=
  ((fibration_arrow_iff f).1 inferInstance).2

lemma trivialFibrations_eq [CategoryWithWeakEquivalences C] :
    trivialFibrations (Arrow C) = (trivialFibrations C).arrow := by
  simp [trivialFibrations, fibrations_eq, weakEquivalences_arrow, arrow_inf]

end

section

variable [HasPushouts C] (W₁ W₂ : MorphismProperty C)

/-- Given a class of morphisms `W₁ : MorphismProperty C`, this is the class of morphisms
`f : X ⟶ Y` in `Arrow C` such that `f.left` and the obvious morphism
`pushout f.left X.hom ⟶ Y.right` belong to `W₁` -/
def leftMorphismProperty : MorphismProperty (Arrow C) :=
  fun _ _ f ↦ W₁ f.left ∧ W₁ (pushout.desc _ _ f.w)

namespace leftMorphismProperty

variable {W₁} {X Y : Arrow C} {f : X ⟶ Y} (hf : leftMorphismProperty W₁ f)

include hf

lemma left : W₁ f.left := hf.1

protected lemma pushout : W₁ (pushout.desc _ _ f.w) := hf.2

lemma right [W₁.IsStableUnderComposition] [W₁.IsStableUnderCobaseChange] :
    W₁ f.right := by
  rw [← pushout.inr_desc _ _ f.w]
  exact W₁.comp_mem _ _ (W₁.pushout_inr _ _ hf.left) hf.pushout

lemma prop_of_isPushout [W₁.RespectsIso] {T : C} {inl : Y.left ⟶ T} {inr : X.right ⟶ T}
    (sq : IsPushout f.left X.hom inl inr) (g : T ⟶ Y.right)
    (hg₁ : inl ≫ g = Y.hom := by cat_disch) (hg₂ : inr ≫ g = f.right := by cat_disch) :
    W₁ g := by
  refine (W₁.arrow_mk_iso_iff ?_).2 hf.pushout
  exact Arrow.isoMk sq.isoPushout (Iso.refl _) (sq.hom_ext (by cat_disch) (by cat_disch))

end leftMorphismProperty

instance [W₁.IsStableUnderRetracts] :
    (leftMorphismProperty W₁).IsStableUnderRetracts where
  of_retract {X Y X' Y' f g} h hg := ⟨W₁.of_retract (h.map Arrow.leftFunc) hg.left,
    W₁.of_retract
      { i := Arrow.homMk (pushout.map _ _ _ _ h.i.right.left h.i.left.right h.i.left.left
            (Arrow.leftFunc.congr_map h.i.w) (by simp)) h.i.right.right (by
              dsimp
              ext
              · simp
              · simpa using dsimp% Arrow.rightFunc.congr_map h.i.w)
        r :=
          Arrow.homMk (pushout.map _ _ _ _ h.r.right.left h.r.left.right h.r.left.left
            (Arrow.leftFunc.congr_map h.r.w) (by simp)) h.r.right.right (by
              dsimp
              ext
              · simp
              · simpa using dsimp% Arrow.rightFunc.congr_map h.r.w)
        retract := by
          ext
          · dsimp
            ext
            · simpa using (h.right.map Arrow.leftFunc).retract =≫
                pushout.inl (Arrow.Hom.left f) X.hom
            · simpa using (h.left.map Arrow.rightFunc).retract =≫
                pushout.inr (Arrow.Hom.left f) X.hom
          · exact (h.right.map Arrow.rightFunc).retract} hg.pushout⟩

instance [W₁.HasFactorization W₂] :
    (leftMorphismProperty W₁).HasFactorization W₂.arrow where
  nonempty_mapFactorizationData {X Y} f := by
    let Φ := factorizationData W₁ W₂ f.left
    let g : pushout Φ.i X.hom ⟶ Y.right := pushout.desc (Φ.p ≫ Y.hom) f.right
    let Ψ := factorizationData W₁ W₂ g
    exact ⟨{
      Z := Arrow.mk (pushout.inl _ _ ≫ Ψ.i)
      i := Arrow.homMk Φ.i (pushout.inr _ _ ≫ Ψ.i)
        (by simp [pushout.condition_assoc])
      p := Arrow.homMk Φ.p Ψ.p
      hi := ⟨Φ.hi, by dsimp; convert Ψ.hi; cat_disch⟩
      hp := ⟨Φ.hp, Ψ.hp⟩
    }⟩

instance [IsWeakFactorizationSystem W₁ W₂] :
    IsWeakFactorizationSystem (leftMorphismProperty W₁) W₂.arrow := by
  have : W₂.IsStableUnderRetracts := by
    rw [← W₁.rlp_eq_of_wfs W₂]
    infer_instance
  have : W₁.IsStableUnderRetracts := by
    rw [← W₁.llp_eq_of_wfs W₂]
    infer_instance
  refine .mk' _ _ (fun {A B X Y} i p hi hp ↦ ⟨fun {t b} sq ↦ ?_⟩)
  have sql : CommSq t.left i.left p.left b.left := sq.map Arrow.leftFunc
  have := hasLiftingProperty_of_wfs _ _ hi.left hp.left
  have := hasLiftingProperty_of_wfs _ _ hi.pushout hp.right
  obtain ⟨left, h₁, h₂⟩ := sql.exists_lift
  have sqr : CommSq (pushout.desc (left ≫ X.hom) t.right (by simp [reassoc_of% h₁]))
    (pushout.desc _ _ i.w) (Arrow.Hom.right p) b.right := ⟨by
      ext
      · simp [-Arrow.w, ← p.w, reassoc_of% h₂, b.w]
      · simpa using (sq.map Arrow.rightFunc).w⟩
  obtain ⟨right, h₃, h₄⟩ := sqr.exists_lift
  have h₃₁ := pushout.inl _ _ ≫= h₃
  have h₃₂ := pushout.inr _ _ ≫= h₃
  simp at h₃₁ h₃₂
  exact ⟨⟨{ l := Arrow.homMk left right }⟩⟩

end

section

variable [CategoryWithCofibrations C] [HasPushouts C]

/-- For the projective model category structure on `Arrow C`, the cofibrations
are the morphisms `f : X ⟶ Y` such that `f.left` and the obvious morphism
`pushout f.left X.hom ⟶ Y.right` are cofibrations. -/
scoped instance : CategoryWithCofibrations (Arrow C) where
  cofibrations  := leftMorphismProperty (cofibrations C)

lemma cofibrations_eq :
    cofibrations (Arrow C) = leftMorphismProperty (cofibrations C) := rfl

instance {X Y : Arrow C} (f : X ⟶ Y) [hf : Cofibration f] :
    Cofibration f.left := by
  simp only [cofibration_iff, cofibrations_eq] at hf ⊢
  exact hf.left

instance {X Y : Arrow C} (f : X ⟶ Y) [hf : Cofibration f] :
    Cofibration (pushout.desc _ _ f.w) := by
  simp only [cofibration_iff, cofibrations_eq] at hf ⊢
  exact hf.pushout

instance [(cofibrations C).IsStableUnderComposition]
    [(cofibrations C).IsStableUnderCobaseChange]
    {X Y : Arrow C} (f : X ⟶ Y) [hf : Cofibration f] :
    Cofibration f.right := by
  simp only [cofibration_iff, cofibrations_eq] at hf ⊢
  exact hf.right

end

instance [ModelCategory C] :
    (cofibrations (Arrow C)).IsWeakFactorizationSystem (trivialFibrations (Arrow C)) := by
  rw [cofibrations_eq, trivialFibrations_eq]
  infer_instance

lemma trivialCofibrations_eq [ModelCategory C] :
    trivialCofibrations (Arrow C) = leftMorphismProperty (trivialCofibrations C) := by
  ext X Y f
  suffices leftMorphismProperty (cofibrations C) f ∧ WeakEquivalence f.left ∧
      WeakEquivalence f.right ↔ leftMorphismProperty (trivialCofibrations C) f by
    simpa [trivialCofibrations, cofibrations_eq, weakEquivalences_arrow, inf_iff, arrow_iff,
      weakEquivalence_iff]
  refine ⟨fun ⟨hf, _, _⟩ ↦ ?_, fun hf ↦ ?_⟩
  · have : Cofibration f.left := by
      rw [cofibration_iff]
      exact hf.left
    refine ⟨mem_trivialCofibrations _, ?_⟩
    rw [mem_trivialCofibrations_iff, cofibration_iff]
    exact ⟨hf.pushout, weakEquivalence_of_precomp_of_fac (pushout.inr_desc _ _ f.w)⟩
  · obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff _).1 hf.left
    obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff _).1 hf.pushout
    refine ⟨⟨mem_cofibrations _, mem_cofibrations _⟩, inferInstance, ?_⟩
    rw [← (pushout.inr_desc _ _ f.w)]
    infer_instance

instance [ModelCategory C] :
    (trivialCofibrations (Arrow C)).IsWeakFactorizationSystem (fibrations (Arrow C)) := by
  rw [trivialCofibrations_eq, fibrations_eq]
  infer_instance

/-- If `C` is a model category, this is the model category structure on `Arrow C`
such that fibrations and weak equivalences are defined in an obvious manner,
while cofibrations are morphisms `f : X ⟶ Y` such that `f.left` and
the obvious morphism `pushout f.left X.hom ⟶ Y.right` are cofibrations. -/
scoped instance modelCategory [ModelCategory C] : ModelCategory (Arrow C) :=
  .mk' _

end projectiveStructureArrow

end HomotopicalAlgebra
