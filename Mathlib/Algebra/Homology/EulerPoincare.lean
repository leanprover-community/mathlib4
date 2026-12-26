/-
Copyright (c) 2025 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Euler-Poincaré formula

This file proves the Euler-Poincaré formula: for a homological complex of finite-dimensional
modules over a division ring with only finitely many nonzero terms, the alternating sum of the
dimensions of the terms equals the alternating sum of the dimensions of the homology.

## Main results

* `CategoryTheory.ShortComplex.finrank_X₂_eq`: for a short complex `X₁ ⟶ X₂ ⟶ X₃` of modules,
  the dimension of `X₂` is the dimension of the homology plus the ranks of the two maps.
* `HomologicalComplex.eulerChar_eq_homologyEulerChar`: the Euler-Poincaré formula, for any
  complex shape carrying `ComplexShape.EulerCharSigns`.

The acyclic case, for exact sequences indexed by `Fin (n + 2)`, is
`Module.sum_neg_one_pow_finrank_eq_zero_of_exact`.
-/

public section

open CategoryTheory Module

variable {k : Type*} [DivisionRing k]

/-- For a short complex `X₁ ⟶ X₂ ⟶ X₃` of modules over a division ring, the dimension of `X₂`
is the sum of the dimension of the homology and the ranks of the two maps. -/
lemma CategoryTheory.ShortComplex.finrank_X₂_eq (S : ShortComplex (ModuleCat k))
    [Module.Finite k S.X₂] :
    finrank k S.X₂ = finrank k S.homology +
      finrank k (LinearMap.range S.f.hom) + finrank k (LinearMap.range S.g.hom) := by
  rw [← S.g.hom.finrank_range_add_finrank_ker, S.moduleCatHomologyIso.toLinearEquiv.finrank_eq,
    ← (LinearMap.range S.moduleCatToCycles).finrank_quotient_add_finrank,
    ← Submodule.finrank_map_subtype_eq, ← LinearMap.range_comp]
  exact add_comm _ _

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} (C : HomologicalComplex (ModuleCat k) c)

/-- In each degree, the dimension of `C.X i` is the sum of the dimension of the homology and
the ranks of the incoming and outgoing differentials. -/
lemma finrank_X_eq (i : ι) [Module.Finite k (C.X i)] :
    finrank k (C.X i) = finrank k (C.homology i) +
      finrank k (LinearMap.range (C.dTo i).hom) + finrank k (LinearMap.range (C.dFrom i).hom) :=
  have : Module.Finite k (C.sc i).X₂ := ‹_›
  (C.sc i).finrank_X₂_eq

private lemma finrank_range_dTo_eq_dFrom {i j : ι} (r : c.Rel i j) :
    finrank k (LinearMap.range (C.dTo j).hom) = finrank k (LinearMap.range (C.dFrom i).hom) :=
  (show _ = finrank k (LinearMap.range (C.d i j).hom) by obtain rfl := c.prev_eq' r; rfl).trans
    (by obtain rfl := c.next_eq' r; rfl)

private lemma rel_next_of_finrank_range_dFrom_ne_zero {i : ι}
    (h : finrank k (LinearMap.range (C.dFrom i).hom) ≠ 0) : c.Rel i (c.next i) := by
  by_contra hr
  exact h (by rw [C.dFrom_eq_zero hr, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot])

private lemma rel_prev_of_finrank_range_dTo_ne_zero {j : ι}
    (h : finrank k (LinearMap.range (C.dTo j).hom) ≠ 0) : c.Rel (c.prev j) j := by
  by_contra hr
  exact h (by rw [C.dTo_eq_zero hr, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot])

variable [c.EulerCharSigns] [∀ i, Module.Finite k (C.X i)]

/-- The signed ranks of the outgoing differentials cancel against those of the incoming
differentials, because `i ↦ c.next i` is a sign-reversing bijection. -/
private lemma sum_χ_mul_finrank_range_dFrom (s : Finset ι)
    (hs : ∀ i ∉ s, finrank k (C.X i) = 0) :
    ∑ i ∈ s, (c.χ i : ℤ) * finrank k (LinearMap.range (C.dFrom i).hom) =
      -∑ j ∈ s, (c.χ j : ℤ) * finrank k (LinearMap.range (C.dTo j).hom) := by
  have hX (i : ι) (hi : finrank k (C.X i) ≠ 0) : i ∈ s := by
    by_contra h
    exact hi (hs i h)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij_ne_zero (fun i _ _ => c.next i) (fun i _ h => hX _ fun h0 => ?_)
    (fun i _ hi i' _ hi' h => ?_) (fun j _ h => ?_) (fun i _ h => ?_)
  · have := Submodule.finrank_le (LinearMap.range (C.dFrom i).hom)
    simp_all [xNext]
  · have r := C.rel_next_of_finrank_range_dFrom_ne_zero (by simpa using hi)
    have r' := C.rel_next_of_finrank_range_dFrom_ne_zero (by simpa using hi')
    exact c.prev_eq r (h ▸ r')
  · have hj : finrank k (LinearMap.range (C.dTo j).hom) ≠ 0 := by simpa using h
    have r := C.rel_prev_of_finrank_range_dTo_ne_zero hj
    refine ⟨c.prev j, hX _ fun h0 => hj ?_, ?_, c.next_eq' r⟩
    · have := LinearMap.finrank_range_le (C.dTo j).hom
      simp_all [xPrev]
    · simp [← C.finrank_range_dTo_eq_dFrom r, hj]
  · have r := C.rel_next_of_finrank_range_dFrom_ne_zero (by simpa using h)
    simp [C.finrank_range_dTo_eq_dFrom r, c.χ_next r]

/-- **Euler-Poincaré formula**: for a complex of finite-dimensional modules over a division ring
with only finitely many nonzero terms, the Euler characteristic equals the alternating sum of
the dimensions of the homology. -/
theorem eulerChar_eq_homologyEulerChar (hC : (GradedObject.finrankSupport C.X).Finite) :
    C.eulerChar = C.homologyEulerChar := by
  have hs (i : ι) (hi : i ∉ hC.toFinset) : finrank k (C.X i) = 0 := by
    simpa [GradedObject.finrankSupport] using hi
  rw [C.eulerChar_eq_sum_finSet_of_finrankSupport_subset hC.toFinset (by simp),
    C.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset hC.toFinset
      ((GradedObject.finrankSupport_subset_iff _ _).2 fun i hi => by
        have := C.finrank_X_eq i
        have := hs i (by simpa using hi)
        lia)]
  simp_rw [C.finrank_X_eq, Nat.cast_add, mul_add, Finset.sum_add_distrib,
    C.sum_χ_mul_finrank_range_dFrom hC.toFinset hs]
  ring

end HomologicalComplex
