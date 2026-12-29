/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem


/-!
# Lifting properties, adjunctions and weak factorization systems

Let `adj : F ⊣ G` be an adjunction where `F : C ⥤ D` and `G : D ⥤ C`
are functors between categories equipped with two factorization
systems `(W₁, W₂)` and `(W₁', W₂')`. In this file, we show
that `F` sends morphisms in `W₁` to `W₁'` iff
`G` sends morphisms in `W₂'` to `W₂'`.

-/

public section

namespace CategoryTheory.Adjunction

open MorphismProperty

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) (W₁ W₂ : MorphismProperty C) (W₁' W₂' : MorphismProperty D)
  [W₁.IsWeakFactorizationSystem W₂] [W₁'.IsWeakFactorizationSystem W₂']

include adj in
lemma le_inverseImage_iff_of_wfs :
    W₁ ≤ W₁'.inverseImage F ↔ W₂' ≤ W₂.inverseImage G := by
  refine ⟨fun hF _ _ p hp ↦ ?_, fun hG _ _ i hi ↦ ?_⟩
  · simp only [MorphismProperty.inverseImage_iff, ← rlp_eq_of_wfs W₁ W₂]
    intro _ _ i hi
    replace hi : W₂'.llp (F.map i) := by
      simpa [llp_eq_of_wfs W₁' W₂'] using hF i hi
    rw [← adj.hasLiftingProperty_iff]
    exact hi _ hp
  · simp only [MorphismProperty.inverseImage_iff, ← llp_eq_of_wfs W₁' W₂']
    intro _ _ p hp
    replace hp : W₁.rlp (G.map p) := by
      simpa [rlp_eq_of_wfs W₁ W₂] using hG p hp
    rw [adj.hasLiftingProperty_iff]
    exact hp _ hi

end CategoryTheory.Adjunction
