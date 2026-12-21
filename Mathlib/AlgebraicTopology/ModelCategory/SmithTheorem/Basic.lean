/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.SmithTheorem.Small
public import Mathlib.CategoryTheory.Presentable.SmallObject

import Mathlib.AlgebraicTopology.ModelCategory.JoyalTrick
import Mathlib.AlgebraicTopology.ModelCategory.SmithTheorem.Factorization

/-!
# The theorem by Jeffrey Smith

In this file, we obtain the theorem by Jeffery Smith's in the version
given as theorem 1.7 in {cite "beke-2000"}[the paper by Tibor Beke].
If `I` is a small class of morphisms in a locally presentable category `C`
and a class of morphisms `W` is such that
- `W` is stable under retracts and has the two-out-of-three property,
- `I.rlp ≤ W`,
- `I.rlp.llp ⊓ W` is closed under transfinite compositions and pushouts,
- `W` satisfies the solution set condition as `I`,
then, there exists a model category structure on `C` with `W` as weak equivalences,
`I.rlp.llp` as cofibrations and `(I.rlp.llp ⊓ W).rlp` as fibrations.

The formalized statement is `HomotopicalAlgebra.smithTheorem`. The proof
proceeds by showing that there is a small class of morphisms `J`
such that the class of trivial cofibrations (`I.rlp.llp ⊓ W`) is
exactly `J.rlp.llp` (this was obtained in the files
`Mathlib/AlgebraicTopology/ModelCategory/SmithTheorem/Small.lean` and
`Mathlib/AlgebraicTopology/ModelCategory/SmithTheorem/Factorization.lean`).
In particular, the model category that is constructed here is
cofibrantly generated.

## References

* {cite "beke-2000"}[Tibor Beke, _Sheafifiable homotopy model categories_]

-/

public section

universe w

namespace CategoryTheory.MorphismProperty

open Limits

-- done in #25848
-- Mathlib/CategoryTheory/MorphismProperty/TransfiniteCompositionCoproducts.lean
instance {C : Type*} [Category* C] [HasCoproducts.{w} C] (W : MorphismProperty C)
    [IsStableUnderTransfiniteComposition.{w} W]
    [W.IsStableUnderCobaseChange] : IsStableUnderCoproducts.{w} W := sorry

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty ModelCategory

variable {C : Type*} [Category* C]

namespace SmithTheorem

variable (I : MorphismProperty C) [CategoryWithCofibrations C]
  (h₁ : cofibrations C = I.rlp.llp)

include h₁ in
lemma isStableUnderCobaseChange_cofibrations :
    (cofibrations C).IsStableUnderCobaseChange := by
  rw [h₁]
  infer_instance

include h₁ in
lemma isMultiplicative_cofibrations :
    (cofibrations C).IsMultiplicative := by
  rw [h₁]
  infer_instance

variable [CategoryWithWeakEquivalences C]

include h₁ in
lemma trivialCofibrations_eq_inter :
    trivialCofibrations C = I.rlp.llp ⊓ weakEquivalences C := by
  rw [trivialCofibrations, h₁]

include h₁ in
lemma isStableUnderTransfiniteComposition_inter
    [IsStableUnderTransfiniteComposition.{w} (trivialCofibrations C)] :
    IsStableUnderTransfiniteComposition.{w} (I.rlp.llp ⊓ weakEquivalences C) := by
  rwa [← trivialCofibrations_eq_inter _ h₁]

include h₁ in
lemma isStableUnderCobaseChange_inter
    [(trivialCofibrations C).IsStableUnderCobaseChange] :
    (I.rlp.llp ⊓ weakEquivalences C).IsStableUnderCobaseChange := by
  rwa [← trivialCofibrations_eq_inter _ h₁]

variable [CategoryWithFibrations C]
  (h₂ : fibrations C = (trivialCofibrations C).rlp)

include h₂ in
lemma cm4a {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    [hi₁ : Cofibration i] [hi₂ : WeakEquivalence i] [hp : Fibration p] :
    HasLiftingProperty i p := by
  --rw [cofibration_iff, h₁] at hi₁
  --rw [weakEquivalence_iff] at hi₂
  rw [fibration_iff, h₂] at hp
  exact hp _ (mem_trivialCofibrations i)

variable (h₃ : I.rlp ≤ weakEquivalences C)
  (h₄ : I ≤ solutionSetCondition.{w} (weakEquivalences C))

include h₁ h₂ h₃ in
lemma cm5b' [HasSmallObjectArgument.{w} I] :
    (cofibrations C).HasFunctorialFactorization (trivialFibrations C) := by
  have le : I.rlp ≤ trivialFibrations C := by
    simp [trivialFibrations, ← le_llp_iff_le_rlp, trivialCofibrations, h₁, h₂, h₃]
  exact .of_le h₁.symm.le le

include h₁ h₂ h₃ in
lemma cm5b [HasSmallObjectArgument.{w} I] :
    (cofibrations C).HasFactorization (trivialFibrations C) := by
  have := cm5b' I h₁ h₂ h₃
  infer_instance

open ExistsSmall

variable [MorphismProperty.IsSmall.{w} I] [IsLocallyPresentable.{w} C]
  [(weakEquivalences C).HasTwoOutOfThreeProperty]
  [(weakEquivalences C).IsStableUnderRetracts]
  [IsStableUnderTransfiniteComposition.{w} (trivialCofibrations C)]
  [IsStableUnderCobaseChange (trivialCofibrations C)]

omit [CategoryWithFibrations C] in
include h₁ h₃ h₄ in
lemma trivialCofibrations_eq_llp_rlp :
    trivialCofibrations C = (J h₄).rlp.llp := by
  obtain ⟨κ, _, hκ⟩ := IsPresentable.exists_cardinal_of_small (fun (f : I.toSet) ↦ f.val.left)
  have := isStableUnderTransfiniteComposition_inter I h₁
  have := isStableUnderCobaseChange_inter I h₁
  rw [llp_rlp (exists_fac h₄) (J_le_inter h₃ h₄) κ (fun i hi ↦ hκ ⟨Arrow.mk i, by simpa⟩),
    trivialCofibrations, h₁]

include h₁ h₂ h₃ h₄ in
lemma cm5a :
    (trivialCofibrations C).HasFactorization (fibrations C) := by
  simp only [h₂, trivialCofibrations_eq_llp_rlp I h₁ h₃ h₄, rlp_llp_rlp]
  infer_instance

end SmithTheorem

variable [HasFiniteLimits C] -- TODO: remove this as a consequence of the representation theorem

open SmithTheorem in
/-- The theorem by Jeffrey Smith's in the version given as theorem 1.7 in
{cite "beke-2000"}[the paper by Tibor Beke].
If `I` is a small class of morphisms in a locally presentable category `C` and a class
of morphisms `W` is such that
- `W` is stable under retracts and has the two-out-of-three property,
- `I.rlp ≤ W`,
- `I.rlp.llp ⊓ W` is closed under transfinite compositions and pushouts,
- `W` satisfies the solution set condition as `I`,
then, there exists a model category structure on `C` with `W` as weak equivalences,
`I.rlp.llp` as cofibrations and `(I.rlp.llp ⊓ W).rlp` as fibrations. -/
@[instance_reducible]
def smithTheorem (I : MorphismProperty C)
    [CategoryWithCofibrations C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [IsLocallyPresentable.{w} C] [MorphismProperty.IsSmall.{w} I]
    [(weakEquivalences C).IsStableUnderRetracts]
    [(weakEquivalences C).HasTwoOutOfThreeProperty]
    [IsStableUnderTransfiniteComposition.{w} (trivialCofibrations C)]
    [IsStableUnderCobaseChange (trivialCofibrations C)]
    (h₁ : cofibrations C = I.rlp.llp)
    (h₂ : fibrations C = (trivialCofibrations C).rlp)
    (h₃ : I.rlp ≤ weakEquivalences C)
    (h₄ : I ≤ solutionSetCondition.{w} (weakEquivalences C)) :
    ModelCategory C where
  cm3b := by rw [h₂]; infer_instance
  cm3c := by rw [h₁]; infer_instance
  cm4a _ _ _ _ _ := SmithTheorem.cm4a h₂ ..
  cm4b _ _ _ _ _ := by
    have := isStableUnderCobaseChange_cofibrations I h₁
    have := isMultiplicative_cofibrations I h₁
    have := cm5b I h₁ h₂ h₃
    exact hasLiftingProperty_of_joyalTrick (fun _ _ _ _ _ ↦ cm4a h₂ ..) ..
  cm5a := cm5a I h₁ h₂ h₃ h₄
  cm5b := cm5b I h₁ h₂ h₃

end HomotopicalAlgebra
