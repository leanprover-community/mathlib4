/-
Copyright (c) 2026 Hang Lu Su, Katerina Hristova. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hang Lu Su, Katerina Hristova
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.GromovProduct
public import Mathlib.Topology.MetricSpace.Isometry
/-!

# Gromov hyperbolic pseudoemetric spaces

## Main definitions

* `IsHyperbolicWith`: A `PseudoEMetricSpace` is hyperbolic with constant `δ ≥ 0` if and only if for
  all `w x y z` the four-point condition
  `edist w x + edist y z ≤ max (edist w y + edist x z) (edist w z + edist x y) + 2 * δ` holds.
* `IsHyperbolic`: A `PseudoEMetricSpace` is hyperbolic if it is `δ`-hyperbolic for some `δ`.

## Main results

* `isHyperbolicWith_iff_gromovProduct`: A `PseudoMetricSpace` is `δ`-hyperbolic if and only if
  the four-point condition holds, using the `gromovProduct`.
* `IsHyperbolicWith.of_isometry`: A space with an isometry into a `δ`-hyperbolic space is also
  `δ`-hyperbolic.
* `IsHyperbolicWith.subtype`: A subspace of a `δ`-hyperbolic space is `δ`-hyperbolic.
* `isHyperbolicWith_diam_univ`: A bounded `PseudoMetricSpace` is `δ`-hyperbolic with respect to its
  diameter.

## Implementation notes

* `IsHyperbolicWith X δ` follows the design of `LipschitzWith` and `HolderWith`.
* The definition is the four-point condition stated with `edist` and `δ : ℝ≥0`, so that it applies
  to any `PseudoEMetricSpace`.

## Tags

Gromov hyperbolic pseudoemetric space
-/

@[expose] public section

open scoped NNReal

namespace Metric

/-! ### δ-hyperbolic spaces -/

/-- A `PseudoEMetricSpace` is `δ`-hyperbolic if for all `w x y z` the four-point condition holds. -/
@[wikidata Q3828581]
def IsHyperbolicWith (X : Type*) [PseudoEMetricSpace X] (δ : ℝ≥0) : Prop :=
  ∀ w x y z : X, edist w x + edist y z ≤ max (edist w y + edist x z) (edist w z + edist x y) + 2 * δ

variable {X Y : Type*} {δ δ' : ℝ≥0}

/-- A `PseudoMetricSpace` is `δ`-hyperbolic if and only if the four-point condition holds,
using the `gromovProduct`. -/
theorem isHyperbolicWith_iff_gromovProduct [PseudoMetricSpace X] :
    IsHyperbolicWith X δ ↔ ∀ w x y z : X,
      min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z := by
  trans ∀ w x y z : X,
      dist w x + dist y z ≤ max (dist w y + dist x z) (dist w z + dist x y) + 2 * δ
  · simp only [IsHyperbolicWith, eDist_nnDist, dist_nnDist]
    norm_cast
  · constructor <;> intro h w x y z <;> grind [h w y x z, gromovProduct_eq]

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

namespace IsHyperbolicWith

/-- If a space is δ-hyperbolic, and δ ≤ δ', then it is also δ'-hyperbolic. -/
@[grind →]
lemma mono (h : IsHyperbolicWith X δ) (hδ : δ ≤ δ') : IsHyperbolicWith X δ' := by
  grw [IsHyperbolicWith, ← hδ]
  exact h

/-- A space with an isometry into a `δ`-hyperbolic space is also `δ`-hyperbolic. -/
@[grind →]
theorem of_isometry {f : X → Y} (h : IsHyperbolicWith Y δ) (hf : Isometry f) :
    IsHyperbolicWith X δ := by
  intro w x y z
  grind [h (f w) (f x) (f y) (f z), gromovProduct_eq, Isometry.edist_eq]

/-- A subspace of a δ-hyperbolic space is δ-hyperbolic. -/
@[grind .]
theorem subtype (h : IsHyperbolicWith X δ) {p : X → Prop} : IsHyperbolicWith (Subtype p) δ :=
  h.of_isometry isometry_subtypeVal

end IsHyperbolicWith

/-- A pseudoemetric space with all distances bounded above by `k` is `k`-hyperbolic. -/
lemma isHyperbolicWith_of_forall_edist_le {k : ℝ≥0} (hk : ∀ x y : X, edist x y ≤ k) :
    IsHyperbolicWith X k := by
  intro w x y z
  grw [hk w x, hk y z, two_mul, ← le_add_self]

/-- A pseudoemetric space with at most one point is `0`-hyperbolic. -/
lemma isHyperbolicWith_zero_of_subsingleton [Subsingleton X] : IsHyperbolicWith X 0 :=
  isHyperbolicWith_of_forall_edist_le (by simp)

/-- A bounded space is δ-hyperbolic with respect to its diameter. -/
theorem isHyperbolicWith_diam_univ {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] :
    IsHyperbolicWith X (diam (Set.univ : Set X)).toNNReal :=
  isHyperbolicWith_of_forall_edist_le (by grind [ENNReal.ofNNReal_toNNReal,
    diam_nonneg, dist_le_diam_of_mem])

/-! ### Hyperbolic spaces -/

/-- A pseudoemetric space is hyperbolic if it is `δ`-hyperbolic for some constant `δ`. -/
@[wikidata Q3828581]
class IsHyperbolic (X : Type*) [PseudoEMetricSpace X] : Prop where
  exists_isHyperbolicWith : ∃ δ, IsHyperbolicWith X δ

/-- A `δ`-hyperbolic space is hyperbolic. -/
lemma IsHyperbolicWith.isHyperbolic (h : IsHyperbolicWith X δ) : IsHyperbolic X :=
  ⟨δ, h⟩

/-- A space with an isometry into a hyperbolic space is also hyperbolic. -/
theorem IsHyperbolic.of_isometry {f : X → Y} [h : IsHyperbolic Y] (hf : Isometry f) :
    IsHyperbolic X := by
  obtain ⟨_, hY⟩ := h
  exact ⟨_, hY.of_isometry hf⟩

/-- A subspace of a hyperbolic space is hyperbolic. -/
instance [IsHyperbolic X] (p : X → Prop) : IsHyperbolic (Subtype p) :=
  .of_isometry isometry_subtypeVal

/-- Every bounded pseudometric space is hyperbolic. -/
instance {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] : IsHyperbolic X :=
  ⟨_, isHyperbolicWith_diam_univ⟩

end Metric
