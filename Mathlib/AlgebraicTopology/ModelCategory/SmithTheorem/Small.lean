/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.ObjectProperty.SolutionSetCondition

import Mathlib.CategoryTheory.Comma.LocallySmall

/-!
# Small generating set of trivial cofibrations

Let `C` be a locally small category with pushouts. Let `I` and `W` be classes of morphisms
in `C`. We assume `I.rlp.llp.HasFactorization I.rlp` (which is satisfied when `I` permits
the small object argument), that `W` satisfies the solution set condition at `I`
(i.e. `I ≤ W.solutionSetCondition`) and that `I.rlp ≤ W`. We construct a small class
of morphisms `J` (see `HomotopicalAlgebra.SmithTheorem.ExistsSmall.J`)
such that `J ≤ I.rlp.llp ⊓ W` and such that any morphism of arrows `sq : i ⟶ w`
from an arrow in `I` to an arrow in `W` factors through an arrow in `J`, which are
assumptions to the lemma `HomotopicalAlgebra.SmithTheorem.exists_factorization`
in the file `Mathlib/AlgebraicTopological/ModelCategory/SmithTheorem/Factorization.lean`.
These are intemediate results towards the proof of the theorem by Jeffey Smith
on the construction of model category structures. The results in this file correspond
to Lemma 1.9 from {cite "beke-2000"}[the paper by Tibor Beke].

## References

* {cite "beke-2000"}[Tibor Beke, _Sheafifiable homotopy model categories_]

-/

universe w

namespace HomotopicalAlgebra.SmithTheorem

open CategoryTheory Limits MorphismProperty

variable {C : Type*} [Category* C] [HasPushouts C]
  {I W : MorphismProperty C}
  [HasFactorization I.rlp.llp I.rlp]
  (hIW₁ : I.rlp ≤ W)
  (hIW₂ : I ≤ solutionSetCondition.{w} W)

namespace ExistsSmall

structure Index where
  f : Arrow C
  hf : I f.hom
  w : Arrow C
  hw : (hIW₂ _ hf).morphismProperty w.hom
  τ : f ⟶ w

instance [LocallySmall.{w} C] [MorphismProperty.IsSmall.{w} I] :
    Small.{w} (Index hIW₂) :=
  let π (x : Σ (f : I.toSet) (w : (hIW₂ _ f.prop).morphismProperty.toSet), f.val ⟶ w.val) :
      Index hIW₂ :=
    { f := x.1.val, hf := x.1.prop, w := x.2.1.val, hw := x.2.1.prop, τ := x.2.2 }
  small_of_surjective (f := π) (fun y ↦ ⟨⟨⟨_, y.hf⟩, ⟨_, y.hw⟩, y.τ⟩, rfl⟩)

namespace Index

variable {hIW₂} (i : Index hIW₂)

protected noncomputable nonrec abbrev pushout : C :=
  pushout i.f.hom i.τ.left

noncomputable abbrev c : i.pushout ⟶ i.w.right :=
  pushout.desc i.τ.right i.w.hom

end Index

public def J : MorphismProperty C :=
  .ofHoms (fun (i : Index hIW₂) ↦
    pushout.inr _ _ ≫ (factorizationData I.rlp.llp I.rlp i.c).i)

public instance [LocallySmall.{w} C] [MorphismProperty.IsSmall.{w} I] :
    MorphismProperty.IsSmall.{w} (J hIW₂) := by
  dsimp [J]
  infer_instance

public lemma J_le_llp_rlp : J hIW₂ ≤ I.rlp.llp := by
  rintro _ _ _ ⟨i⟩
  exact comp_mem _ _ _
    (pushout_inr _ _ (MorphismProperty.le_llp_rlp _ _ i.hf))
    (factorizationData I.rlp.llp I.rlp i.c).hi

include hIW₁ in
public lemma J_le [W.HasTwoOutOfThreeProperty] :
    J hIW₂ ≤ W := by
  rintro _ _ _ ⟨i⟩
  refine W.of_postcomp _ _ (hIW₁ _ (factorizationData I.rlp.llp I.rlp i.c).hp) ?_
  simpa using solutionSetCondition.morphismProperty_le _ _ i.hw

include hIW₁ in
public lemma J_le_inter [W.HasTwoOutOfThreeProperty] :
    J hIW₂ ≤ I.rlp.llp ⊓ W := by
  simp only [le_inf_iff]
  exact ⟨J_le_llp_rlp hIW₂, J_le hIW₁ hIW₂⟩

public lemma exists_fac {i w : Arrow C} (sq : i ⟶ w) (hi : I i.hom) (hw : W w.hom) :
    ∃ (j : Arrow C) (_ : J hIW₂ j.hom) (a : i ⟶ j) (b : j ⟶ w), a ≫ b = sq := by
  obtain ⟨X, Y, w', hw', α, β, rfl⟩ := (hIW₂ _ hi).exists_fac sq hw
  let u : Index hIW₂ := { f := i, hf := hi, w := w', hw := hw', τ := α }
  refine ⟨Arrow.mk _, ⟨u⟩,
    Arrow.homMk α.left (pushout.inl _ _ ≫ (factorizationData I.rlp.llp I.rlp u.c).i) ?_,
    Arrow.homMk β.left ((factorizationData I.rlp.llp I.rlp u.c).p ≫ β.right) ?_, ?_⟩
  · simp [u, pushout.condition_assoc]
  · cat_disch
  · cat_disch

end ExistsSmall

end HomotopicalAlgebra.SmithTheorem
