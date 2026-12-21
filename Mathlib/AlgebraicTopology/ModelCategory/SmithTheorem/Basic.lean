/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.JoyalTrick
public import Mathlib.AlgebraicTopology.ModelCategory.SmithTheorem.Factorization
public import Mathlib.AlgebraicTopology.ModelCategory.SmithTheorem.Small
public import Mathlib.CategoryTheory.Presentable.SmallObject

/-!
# The theorem by Jeffrey Smith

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

variable [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
  (h₂ : fibrations C = (I.rlp.llp ⊓ weakEquivalences C).rlp)

include h₁ h₂ in
lemma cm4a {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    [hi₁ : Cofibration i] [hi₂ : WeakEquivalence i] [hp : Fibration p] :
    HasLiftingProperty i p := by
  rw [cofibration_iff, h₁] at hi₁
  rw [weakEquivalence_iff] at hi₂
  rw [fibration_iff, h₂] at hp
  exact hp _ ⟨hi₁, hi₂⟩

variable (h₃ : I.rlp ≤ weakEquivalences C)
  (h₄ : I ≤ solutionSetCondition.{w} (weakEquivalences C))

include h₁ h₂ h₃ in
lemma cm5b' [HasSmallObjectArgument.{w} I] :
    (cofibrations C).HasFunctorialFactorization (trivialFibrations C) := by
  have le : I.rlp ≤ trivialFibrations C := by
    simp [trivialFibrations, h₂, ← le_llp_iff_le_rlp, h₃]
  exact .of_le h₁.symm.le le

include h₁ h₂ h₃ in
lemma cm5b [HasSmallObjectArgument.{w} I] :
    (cofibrations C).HasFactorization (trivialFibrations C) := by
  have := cm5b' I h₁ h₂ h₃
  infer_instance

include h₁ h₂ h₃ h₄ in
open ExistsSmall in
lemma cm5a [MorphismProperty.IsSmall.{w} I] [IsLocallyPresentable.{w} C]
    [(weakEquivalences C).HasTwoOutOfThreeProperty]
    [(weakEquivalences C).IsStableUnderRetracts]
    [IsStableUnderTransfiniteComposition.{w} (I.rlp.llp ⊓ weakEquivalences C)]
    [IsStableUnderCobaseChange (I.rlp.llp ⊓ weakEquivalences C)] :
    (trivialCofibrations C).HasFactorization (fibrations C) := by
  -- TODO: make separate lemma for this
  obtain ⟨κ, _, hκ⟩ : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      ∀ {A B : C} (i : A ⟶ B) (hi : I i), IsCardinalPresentable A κ := by
    choose κ' _ hκ' using fun (x : I.toSet) ↦ IsPresentable.exists_cardinal.{w} x.val.left
    obtain ⟨κ, _, hκ⟩ :=
      HasCardinalLT.exists_regular_cardinal_forall (fun x ↦ (κ' x).ord.ToType)
    have : Fact κ.IsRegular := ⟨by assumption⟩
    refine ⟨κ, inferInstance, fun {A _} i hi ↦ ?_⟩
    have : IsCardinalPresentable A (κ' ⟨Arrow.mk i, hi⟩) := hκ' ⟨i, hi⟩
    exact isCardinalPresentable_of_le _ (by simpa using (hκ ⟨i, hi⟩).le)
  simp only [trivialCofibrations, h₁, h₂, ← llp_rlp (exists_fac h₄) (J_le_inter h₃ h₄) κ hκ,
    rlp_llp_rlp]
  infer_instance

-- TODO: add a lemma saying that trivial cofibrations are "generated" by `ExistsSmall.J`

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
    [MorphismProperty.IsSmall.{w} I]
    [IsLocallyPresentable.{w} C]
    [(weakEquivalences C).IsStableUnderRetracts]
    [(weakEquivalences C).HasTwoOutOfThreeProperty]
    [IsStableUnderTransfiniteComposition.{w} (I.rlp.llp ⊓ weakEquivalences C)]
    [IsStableUnderCobaseChange (I.rlp.llp ⊓ weakEquivalences C)]
    (h₁ : cofibrations C = I.rlp.llp)
    (h₂ : fibrations C = (I.rlp.llp ⊓ weakEquivalences C).rlp)
    (h₃ : I.rlp ≤ weakEquivalences C)
    (h₄ : I ≤ solutionSetCondition.{w} (weakEquivalences C)) :
    ModelCategory C where
  cm3b := by rw [h₂]; infer_instance
  cm3c := by rw [h₁]; infer_instance
  cm4a i p _ _ _ := cm4a I h₁ h₂ i p
  cm4b i p _ _ _ := by
    have := isStableUnderCobaseChange_cofibrations I h₁
    have := isMultiplicative_cofibrations I h₁
    have := cm5b I h₁ h₂ h₃
    exact hasLiftingProperty_of_joyalTrick (fun _ _ _ _ _ ↦ cm4a I h₁ h₂ _ _) i p
  cm5a := cm5a I h₁ h₂ h₃ h₄
  cm5b := cm5b I h₁ h₂ h₃

end HomotopicalAlgebra
