/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Functors which preserves cofibrations, weak equivalences or fibrations

-/

public section

namespace CategoryTheory.Functor

open HomotopicalAlgebra Limits

variable {C D : Type*} [Category* C] [Category* D]

section

variable [CategoryWithCofibrations C] [CategoryWithCofibrations D]
  [CategoryWithFibrations C] [CategoryWithFibrations D]
  [CategoryWithWeakEquivalences C] [CategoryWithWeakEquivalences D]

/-- The property that a functor preserves weak equivalences. -/
@[mk_iff]
class PreservesWeakEquivalences (F : C ⥤ D) where
  weakEquivalences_le_inverseImage (F) :
    weakEquivalences C ≤ (weakEquivalences D).inverseImage F

/-- The property that a functor preserves cofibrations. -/
@[mk_iff]
class PreservesCofibrations (F : C ⥤ D) where
  cofibrations_le_inverseImage (F) :
    cofibrations C ≤ (cofibrations D).inverseImage F

/-- The property that a functor preserves trivial cofibrations. -/
@[mk_iff]
class PreservesTrivialCofibrations (F : C ⥤ D) where
  trivialCofibrations_le_inverseImage (F) :
    trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F

/-- The property that a functor preserves fibrations. -/
@[mk_iff]
class PreservesFibrations (F : C ⥤ D) where
  fibrations_le_inverseImage (F) :
    fibrations C ≤ (fibrations D).inverseImage F

/-- The property that a functor preserves trivial fibrations. -/
@[mk_iff]
class PreservesTrivialFibrations (F : C ⥤ D) where
  trivialFibrations_le_inverseImage (F) :
    trivialFibrations C ≤ (trivialFibrations D).inverseImage F

export PreservesWeakEquivalences (weakEquivalences_le_inverseImage)
export PreservesCofibrations (cofibrations_le_inverseImage)
export PreservesTrivialCofibrations (trivialCofibrations_le_inverseImage)
export PreservesFibrations (fibrations_le_inverseImage)
export PreservesTrivialFibrations (trivialFibrations_le_inverseImage)

instance (F : C ⥤ D) [F.PreservesCofibrations] [F.PreservesWeakEquivalences] :
    F.PreservesTrivialCofibrations where
  trivialCofibrations_le_inverseImage := by
    simp only [trivialCofibrations, MorphismProperty.inverseImage_inf]
    exact inf_le_inf (cofibrations_le_inverseImage F) (weakEquivalences_le_inverseImage F)

instance (F : C ⥤ D) [F.PreservesFibrations] [F.PreservesWeakEquivalences] :
    F.PreservesTrivialFibrations where
  trivialFibrations_le_inverseImage := by
    simp only [trivialFibrations, MorphismProperty.inverseImage_inf]
    exact inf_le_inf (fibrations_le_inverseImage F) (weakEquivalences_le_inverseImage F)

section

variable (F : C ⥤ D) {X Y : C} (f : X ⟶ Y)

instance [F.PreservesWeakEquivalences] [WeakEquivalence f] :
    WeakEquivalence (F.map f) :=
  (weakEquivalence_iff _).2
    (weakEquivalences_le_inverseImage F _ (mem_weakEquivalences f))

instance [F.PreservesCofibrations] [Cofibration f] :
    Cofibration (F.map f) :=
  (cofibration_iff _).2
    (cofibrations_le_inverseImage F _ (mem_cofibrations f))

instance [F.PreservesFibrations] [Fibration f] :
    Fibration (F.map f) :=
  (fibration_iff _).2
    (fibrations_le_inverseImage F _ (mem_fibrations f))

instance [F.PreservesTrivialCofibrations] [Cofibration f] [WeakEquivalence f] :
    Cofibration (F.map f) :=
  (cofibration_iff _).2
    (trivialCofibrations_le_inverseImage F f (mem_trivialCofibrations f)).1

instance [F.PreservesTrivialCofibrations] [Cofibration f] [WeakEquivalence f] :
    WeakEquivalence (F.map f) :=
  (weakEquivalence_iff _).2
    (trivialCofibrations_le_inverseImage F f (mem_trivialCofibrations f)).2

instance [F.PreservesTrivialFibrations] [Fibration f] [WeakEquivalence f] :
    Fibration (F.map f) :=
  (fibration_iff _).2
    (trivialFibrations_le_inverseImage F f (mem_trivialFibrations f)).1

instance [F.PreservesTrivialFibrations] [Fibration f] [WeakEquivalence f] :
    WeakEquivalence (F.map f) :=
  (weakEquivalence_iff _).2
    (trivialFibrations_le_inverseImage F f (mem_trivialFibrations f)).2

end

/-- The property that a functor sends weak equivalences between cofibrant objects
to weak equivalences. -/
class PreservesWeakEquivalencesBetweenCofibrant [HasInitial C] (F : C ⥤ D) : Prop where
  weakEquivalence_map {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    WeakEquivalence (F.map f) := by intros; infer_instance

/-- The property that a functor sends weak equivalences between fibrant objects
to weak equivalences. -/
class PreservesWeakEquivalencesBetweenFibrant [HasTerminal C] (F : C ⥤ D) : Prop where
  weakEquivalence_map (F) {X Y : C} (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [WeakEquivalence f] :
    WeakEquivalence (F.map f) := by intros; infer_instance

attribute [instance] PreservesWeakEquivalencesBetweenCofibrant.weakEquivalence_map
  PreservesWeakEquivalencesBetweenFibrant.weakEquivalence_map

instance [HasInitial C] (F : C ⥤ D) [F.PreservesWeakEquivalences] :
    F.PreservesWeakEquivalencesBetweenCofibrant where

instance [HasTerminal C] (F : C ⥤ D) [F.PreservesWeakEquivalences] :
    F.PreservesWeakEquivalencesBetweenFibrant where

end

section ModelCategory

instance [ModelCategory C] [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
    [(weakEquivalences D).HasTwoOutOfThreeProperty]
    [(weakEquivalences D).ContainsIdentities]
    (F : C ⥤ D) [F.PreservesTrivialCofibrations] :
    F.PreservesWeakEquivalencesBetweenCofibrant where
  weakEquivalence_map f _ _ _ := by
    have Φ : CofibrantBrownFactorization f := Classical.arbitrary _
    have := weakEquivalence_of_precomp_of_fac
      (show F.map Φ.s ≫ F.map Φ.p = 𝟙 _ by simp [← Functor.map_comp])
    rw [← Φ.fac, Functor.map_comp]
    infer_instance

instance [ModelCategory C] [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
    [(weakEquivalences D).HasTwoOutOfThreeProperty]
    [(weakEquivalences D).ContainsIdentities]
    (F : C ⥤ D) [F.PreservesTrivialFibrations] :
    F.PreservesWeakEquivalencesBetweenFibrant where
  weakEquivalence_map f _ _ _ := by
    have Φ : FibrantBrownFactorization f := Classical.arbitrary _
    have := weakEquivalence_of_postcomp_of_fac
      (show F.map Φ.i ≫ F.map Φ.r = 𝟙 _ by simp [← Functor.map_comp])
    rw [← Φ.fac, Functor.map_comp]
    infer_instance

end ModelCategory

end CategoryTheory.Functor
