/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.FunctorCategory.Projective
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

/-!
# ...

-/

public section

namespace HomotopicalAlgebra.FunctorCategory.projectiveModelStructure

open CategoryTheory MorphismProperty Limits ModelCategory

variable {C T : Type*} [Category* C]

section

variable [HasPushouts C] (T) (W₁ W₂ : MorphismProperty C)

/-- Given a class of morphisms `W₁ : MorphismProperty C`, this is the class of
natural transformations `f : X ⟶ Y` in `WidePushoutShape T ⥤ C` such that
`f.app none` belongs to `W₁` and for any `t : T`, the obvious morphism
`pushout (X.map (.init t)) (f.app none) ⟶ Y.right` also belongs to `W₁` -/
def leftMorphismPropertyWidePushoutShape :
    MorphismProperty (WidePushoutShape T ⥤ C) :=
  fun _ _ f ↦ W₁ (f.app none) ∧ ∀ (t : T), W₁ (pushout.desc _ _ (f.naturality (.init t)))

namespace leftMorphismPropertyWidePushoutShape

variable {T W₁} {X Y : WidePushoutShape T ⥤ C} {f : X ⟶ Y}
  (hf : leftMorphismPropertyWidePushoutShape T W₁ f)

include hf

lemma none : W₁ (f.app none) := hf.1

lemma pushout (t : T) : W₁ (pushout.desc _ _ (f.naturality (.init t))) := hf.2 t

lemma some [W₁.IsStableUnderComposition] [W₁.IsStableUnderCobaseChange]
    (t : T) : W₁ (f.app (some t)) := by
  rw [← pushout.inl_desc _ _ (f.naturality (.init t))]
  exact W₁.comp_mem _ _ (W₁.pushout_inl _ _ hf.left) (hf.pushout t)

lemma app [W₁.IsStableUnderComposition] [W₁.IsStableUnderCobaseChange] (t : WidePushoutShape T) :
    W₁ (f.app t) := by
  obtain _ | t := t
  · exact hf.none
  · exact hf.some t

end leftMorphismPropertyWidePushoutShape

instance [W₁.IsStableUnderRetracts] :
    (leftMorphismPropertyWidePushoutShape T W₁).IsStableUnderRetracts where
  of_retract {X Y X' Y' f g} h hg :=
    ⟨W₁.of_retract (h.map ((evaluation _ _).obj none)) hg.none, fun t ↦
      W₁.of_retract
        { i := Arrow.homMk (pushout.map _ _ _ _
                (h.app (some t)).i.left (h.app none).i.right (h.app none).i.left
                (by simp) (congr($(h.i.w).app none))) (h.app (some t)).i.right (by
                dsimp
                ext
                · simpa using (h.app (some t)).i.w
                · simp)
          r := Arrow.homMk (pushout.map _ _ _ _
                (h.app (some t)).r.left (h.app none).r.right (h.app none).r.left
                (by simp) (congr($(h.r.w).app none))) (h.app (some t)).r.right (by
                dsimp
                ext
                · simpa using (h.app (some t)).r.w
                · simp)
          retract := by
            ext
            · dsimp
              ext
              · simpa using (h.app (some t)).left.retract =≫ pushout.inl _ _
              · simpa using (h.app none).right.retract =≫ pushout.inr _ _
            · exact (h.app (some t)).right.retract} (hg.pushout t)⟩

lemma leftMorphismPropertyWidePushoutShape_le_functorCategory
    [W₁.IsStableUnderComposition] [W₁.IsStableUnderCobaseChange] :
    leftMorphismPropertyWidePushoutShape T W₁ ≤ W₁.functorCategory _ :=
  fun _ _ _ hf ↦ hf.app

open WidePushoutShape in
instance [W₁.HasFactorization W₂] :
    (leftMorphismPropertyWidePushoutShape T W₁).HasFactorization
      (W₂.functorCategory _) where
  nonempty_mapFactorizationData {X Y} f :=
    let Φ := factorizationData W₁ W₂ (f.app none)
    let g (t : T) : pushout (X.map (.init t)) Φ.i ⟶ Y.obj (some t) :=
      pushout.desc (f.app _) (Φ.p ≫ Y.map (.init t))
    let Ψ (t : T) := factorizationData W₁ W₂ (g t)
    ⟨{Z := wideSpan _ _ (fun t ↦ pushout.inr _ _ ≫ (Ψ t).i)
      i := natTransMk Φ.i (fun t ↦ pushout.inl _ _ ≫ (Ψ t).i)
        (by simp [pushout.condition_assoc])
      p := natTransMk Φ.p (fun t ↦ (Ψ t).p)
      hi := ⟨Φ.hi, fun j ↦ by dsimp; convert (Ψ j).hi; cat_disch⟩
      hp := by
        rintro (_ | j)
        · exact Φ.hp
        · exact (Ψ j).hp
      fac := by ext (_ | j) <;> cat_disch }⟩

instance [W₁.IsWeakFactorizationSystem W₂] :
    (leftMorphismPropertyWidePushoutShape T W₁).IsWeakFactorizationSystem
      (W₂.functorCategory _) := by
  have : W₁.IsStableUnderRetracts := by
    rw [← W₁.llp_eq_of_wfs W₂]
    infer_instance
  have : W₂.IsStableUnderRetracts := by
    rw [← W₁.rlp_eq_of_wfs W₂]
    infer_instance
  refine .mk' _ _ (fun {A B X Y} i p hi hp ↦ ⟨fun {t b} sq ↦ ?_⟩)
  have sq₁ : CommSq (t.app none) (i.app none) (p.app none) (b.app none) :=
    sq.map ((evaluation (WidePushoutShape T) _).obj none)
  have := hasLiftingProperty_of_wfs _ _ hi.none (hp none)
  have (j : T) := hasLiftingProperty_of_wfs _ _ (hi.pushout j) (hp (some j))
  obtain ⟨φ, h₁, h₂⟩ := sq₁.exists_lift
  have sqr (j : T) :
      CommSq (pushout.desc (t.app (some j)) (φ ≫ X.map (.init j)) (by simp [reassoc_of% h₁]))
        ((pushout.desc _ _ (i.naturality (.init j)))) (p.app (some j)) (b.app (some j)) := ⟨by
    ext
    · simpa using congr($(sq.w).app (some j))
    · simp [reassoc_of% h₂]⟩
  choose ψ h₃ h₄ using fun j ↦ (sqr j).exists_lift
  have h₃₁ (j : T) := pushout.inl _ _ ≫= h₃ j
  have h₃₂ (j : T) := pushout.inr _ _ ≫= h₃ j
  simp at h₃₁ h₃₂
  exact ⟨⟨{
    l := WidePushoutShape.natTransMk φ ψ
    fac_left := by ext (_ | _) <;> cat_disch
    fac_right := by ext (_ | _) <;> cat_disch
  }⟩⟩

end

variable [ModelCategory C]

instance :
    (leftMorphismPropertyWidePushoutShape T (cofibrations C)).IsWeakFactorizationSystem
      (trivialFibrations (WidePushoutShape T ⥤ C)) := by
  rw [trivialFibrations_eq]
  infer_instance

instance :
    (leftMorphismPropertyWidePushoutShape T (trivialCofibrations C)).IsWeakFactorizationSystem
      (fibrations (WidePushoutShape T ⥤ C)) := by
  rw [fibrations_eq]
  infer_instance

instance : HasProjectiveModelStructure (WidePushoutShape T) C :=
  HasProjectiveModelStructure.mk'
    (leftMorphismPropertyWidePushoutShape T (cofibrations C))
    (leftMorphismPropertyWidePushoutShape T (trivialCofibrations C))
    (fun _ _ _ hf ↦ ⟨⟨hf.none.1, fun t ↦ (hf.pushout t).1⟩, fun t ↦ (hf.app t).2⟩)

lemma cofibrations_widePushoutShape_eq :
    cofibrations (WidePushoutShape T ⥤ C) =
      leftMorphismPropertyWidePushoutShape T (cofibrations C) :=
  cofibrations_eq_of_wfs _

lemma trivialCofibrations_widePushoutShape_eq :
    trivialCofibrations (WidePushoutShape T ⥤ C) =
      leftMorphismPropertyWidePushoutShape T (trivialCofibrations C) :=
  trivialCofibrations_eq_of_wfs _

lemma isCofibrant_widePushoutShape_iff (F : WidePushoutShape T ⥤ C) :
    IsCofibrant F ↔ IsCofibrant (F.obj none) ∧ ∀ (t : T), Cofibration (F.map (.init t)) := by
  let F₀ := (Functor.const (WidePushoutShape T)).obj (⊥_ C)
  let f : F₀ ⟶ F := { app _ := initial.to _ }
  rw [isCofibrant_iff_of_isInitial f (isColimitOfHasInitialOfPreservesColimit _),
    isCofibrant_iff, HomotopicalAlgebra.cofibration_iff, cofibrations_widePushoutShape_eq]
  refine and_congr (by rw [HomotopicalAlgebra.cofibration_iff]) (forall_congr' (fun t ↦ ?_))
  rw [HomotopicalAlgebra.cofibration_iff]
  exact arrow_mk_iso_iff _ (Iso.symm (Arrow.isoMk
    { hom := pushout.inr _ _
      inv := pushout.desc (initial.to _) (𝟙 _) } (Iso.refl _)))

instance (F : WidePushoutShape T ⥤ C) [IsCofibrant F] (t : T) :
    Cofibration (F.map (.init t)) :=
  ((isCofibrant_widePushoutShape_iff F).1 inferInstance).2 t

instance (F : WidePushoutShape T ⥤ C) [IsCofibrant F] (t : WidePushoutShape T) :
    IsCofibrant (F.obj t) := by
  have := ((isCofibrant_widePushoutShape_iff F).1 inferInstance).1
  obtain (_ | t) := t
  · infer_instance
  · have := ((isCofibrant_widePushoutShape_iff F).1 inferInstance).2 t
    exact isCofibrant_of_cofibration (F.map (.init t))

open WalkingSpan in
lemma isCofibrant_walkingSpan_iff
    (F : WalkingSpan ⥤ C) :
    IsCofibrant F ↔ IsCofibrant (F.obj .zero) ∧ Cofibration (F.map Hom.fst) ∧
      Cofibration (F.map Hom.snd) := by
  rw [isCofibrant_widePushoutShape_iff]
  exact and_congr .rfl ⟨fun h ↦ ⟨h _, h _⟩, fun ⟨_, _⟩ ↦ by rintro (_ | _) <;> assumption⟩

lemma isCofibrant_span_iff {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    IsCofibrant (span f g) ↔ IsCofibrant X ∧ Cofibration f ∧ Cofibration g :=
  isCofibrant_walkingSpan_iff _

instance {X Y Z : C} [IsCofibrant X] (f : X ⟶ Y) (g : X ⟶ Z) [Cofibration f] [Cofibration g] :
    IsCofibrant (span f g) := by
  rw [isCofibrant_span_iff]
  refine ⟨?_, ?_, ?_⟩ <;> assumption

end HomotopicalAlgebra.FunctorCategory.projectiveModelStructure
