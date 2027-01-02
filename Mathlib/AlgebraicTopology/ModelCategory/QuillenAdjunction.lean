/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.PreservesWeakEquivalences
public import Mathlib.CategoryTheory.LiftingProperties.WeakFactorizationSystem

/-!
# Quillen adjunction

## References

* {cite "Quillen1967"}[Daniel G. Quillen, Homotopical algebra]

-/

public section

open HomotopicalAlgebra

namespace CategoryTheory

namespace Adjunction

variable {C D : Type*} [Category* C] [Category* D]
  [ModelCategory C] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}

protected lemma preservesTrivialCofibrations_iff (adj : F ⊣ G) :
    F.PreservesTrivialCofibrations ↔ G.PreservesFibrations := by
  rw [F.preservesTrivialCofibrations_iff, G.preservesFibrations_iff]
  apply adj.le_inverseImage_iff_of_wfs

protected lemma preservesTrivialFibrations_iff (adj : F ⊣ G) :
    G.PreservesTrivialFibrations ↔ F.PreservesCofibrations := by
  rw [G.preservesTrivialFibrations_iff, F.preservesCofibrations_iff]
  exact (adj.le_inverseImage_iff_of_wfs _ _ _ _).symm

/-- An adjunction `F ⊣ G` is a Quillen adjunction if `F` preserves cofibrations
and `G` preserves fibrations. See lemmas `Adjunction.preservesTrivialCofibrations_iff`
and `Adjunction.preservesTrivialFibrations_iff` for alternative characterizations. -/
class IsQuillen (adj : F ⊣ G) : Prop where
  preservesCofibrations (adj) : F.PreservesCofibrations := by infer_instance
  preservesFibrations (adj) : G.PreservesFibrations := by infer_instance

export IsQuillen (preservesCofibrations preservesFibrations)

protected lemma preservesTrivialCofibrations (adj : F ⊣ G) [adj.IsQuillen] :
    F.PreservesTrivialCofibrations := by
  rw [adj.preservesTrivialCofibrations_iff]
  exact adj.preservesFibrations

protected lemma preservesTrivialFibrations (adj : F ⊣ G) [adj.IsQuillen] :
    G.PreservesTrivialFibrations := by
  rw [adj.preservesTrivialFibrations_iff]
  exact adj.preservesCofibrations

end Adjunction

end CategoryTheory
