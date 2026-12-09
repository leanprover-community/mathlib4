/-
Copyright (c) 2026 Zhenhua Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhenhua Wu
-/
module

public import Mathlib.Topology.EMetricSpace.ArcLength
public import Mathlib.Topology.Path

/-!
# Length of paths

This file defines the length of a path in a `WeakPseudoEMetricSpace` as the arc length of the
underlying map on the unit interval, equivalently as its variation on `Set.univ`, and develops
the basic API for this definition.

## Main declarations

* `Path.length`: the length of a path, defined as `arcLength γ 0 1`.
* `Path.length_eq_eVariationOn`: `Path.length` agrees with `eVariationOn` on `Set.univ`.
* `Path.edist_le_length`: the endpoint distance is bounded above by the length.
* `Path.IsShortestPath`: a path of minimal length among the paths between its endpoints.
* `Path.length_symm`: reversing a path does not change its length.
* `Path.length_monoReparam`: the length of a path is invariant under monotone reparametrization.
* `Path.length_trans`: the length of a concatenation is the sum of the lengths.
-/

open scoped ENNReal
open Set unitInterval

namespace Path

@[expose] public noncomputable section

variable {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E] {a b c : E}

/-! ## Definition and basic properties -/

/-- The length of a path is the arc length of its underlying map on the unit interval. -/
def length (γ : Path a b) : ℝ≥0∞ :=
  arcLength γ 0 1

/-- The length of a path agrees with the variation of its underlying map on `Set.univ`. -/
theorem length_eq_eVariationOn (γ : Path a b) : γ.length = eVariationOn γ univ := by
  rw [length, arcLength, ← univ_eq_Icc]

/-- The endpoint distance of a path is bounded above by its length. -/
theorem edist_le_length (γ : Path a b) : edist a b ≤ γ.length := by
  simp_rw [length, ← γ.source, ← γ.target]
  exact edist_le_arcLength _ zero_le_one

/-- A path is a shortest path between its endpoints if its length is minimal among all paths
between the endpoints. -/
def IsShortestPath (γ : Path a b) : Prop :=
  ∀ τ : Path a b, γ.length ≤ τ.length

/-- The constant path has zero length. -/
@[simp]
theorem length_refl (x : E) : (refl x).length = 0 :=
  Set.Subsingleton.arcLength_eq_zero (by simp)

/-- A path of zero length is within zero distance of its source at every point. -/
theorem edist_source_eq_zero_of_length_eq_zero (γ : Path a b) (h : γ.length = 0) (t : I) :
    edist a (γ t) = 0 :=
  calc
    _ = edist (γ 0) (γ t) := by rw [γ.source]
    _ = 0 := (eVariationOn.eq_zero_iff γ).mp (by rwa [← length_eq_eVariationOn γ]) 0 (mem_univ _)
      t (mem_univ _)

/-- Reversing a path does not change its length. -/
@[simp]
theorem length_symm (γ : Path a b) : γ.symm.length = γ.length := by
  rw [length, length, coe_symm γ, arcLength_comp_eq_of_antitoneOn _ _
    (antitone_symm.antitoneOn _) (symm_image_Icc 0 1), symm_one, symm_zero]

/-- The length of a path is invariant under monotone reparametrization. -/
theorem length_monoReparam (γ : Path a b) (f : continuousMonotoneFixEndsSubmonoid) :
    (γ.monoReparam f).length = γ.length := by
  rw [length, length]
  change arcLength (γ ∘ ⇑f) 0 1 = arcLength γ 0 1
  rw [arcLength_comp_eq_of_monotoneOn γ (⇑f) (f.property.2.1.monotoneOn _)
      ((f.property.1).continuousOn.image_Icc_of_monotoneOn nonneg' (f.property.2.1.monotoneOn _)),
    f.property.2.2.1, f.property.2.2.2]

/-- The length of a path is the variation of its extension on `[0,1]`. -/
lemma length_eq_eVariationOn_extend (γ : Path a b) :
    γ.length = eVariationOn γ.extend (Icc 0 1) := by
  rw [length_eq_eVariationOn, ← extend_comp_subtype_val γ, eVariationOn.comp_eq_of_monotoneOn _ _
    ((Subtype.val_monotone _).monotoneOn univ), Subtype.coe_image_univ I]

/-- The arc length of the left half of `γ.symm` is the arc length of the right half of `γ`. -/
lemma arcLength_symm_left_half (γ : Path a b) :
    arcLength γ.symm 0 half = arcLength γ half 1 := by
  rw [coe_symm γ, arcLength_comp_eq_of_antitoneOn _ _ (antitone_symm.antitoneOn _)
    (symm_image_Icc 0 half), symm_half, symm_zero]

/-! ## Length of concatenations -/

/-- The arc length of a concatenation on its left half is the length of the first path. -/
lemma arcLength_trans_left (γ : Path a b) (η : Path b c) :
    arcLength (γ.trans η) 0 half = γ.length := by
  rw [arcLength, length_eq_eVariationOn_extend γ, ← image_two_mul_Icc_zero_half,
    ← eVariationOn.comp_eq_of_monotoneOn _ _
    ((Subtype.val_monotone _ |>.const_mul zero_le_two |>.monotoneOn _))]
  refine eVariationOn.congr fun t ht => ?_
  rw [Function.comp_apply, ← extend_apply, extend_trans_of_le_half γ η ht.2]

/-- The arc length of a concatenation on its right half is the length of the second path. -/
lemma arcLength_trans_right (γ : Path a b) (η : Path b c) :
    arcLength (γ.trans η) half 1 = η.length := by
  rw [← arcLength_symm_left_half, trans_symm, ← length_symm]
  exact arcLength_trans_left η.symm γ.symm

/-- The length of a concatenation is the sum of the lengths of the two pieces. -/
theorem length_trans (γ : Path a b) (η : Path b c) :
    (γ.trans η).length = γ.length + η.length := by
  rw [length, ← arcLength_add_arcLength _ nonneg' le_one', arcLength_trans_left,
    arcLength_trans_right]

end

end Path
