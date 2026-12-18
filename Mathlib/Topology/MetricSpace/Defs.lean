/-
Copyright (c) 2015 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Robert Y. Lewis, Johannes Hölzl, Mario Carneiro, Sébastien Gouëzel
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Metric spaces

This file defines metric spaces and shows some of their basic properties.

Many definitions and theorems expected on metric spaces are already introduced on uniform spaces and
topological spaces. This includes open and closed sets, compactness, completeness, continuity
and uniform continuity.

## Main definitions

* `MetricSpace X`: A pseudometric space with the guarantee `dist x y = 0 → x = y`.
* `MetricSpace.ofDistTopology`: Construct a metric space from a compatible topology and distance.
* `MetricSpace.replaceUniformity`, `MetricSpace.replaceTopology`,
  `MetricSpace.replaceBornology`: Tools to construct a metric space on a type with a pre-existing
  uniformity, topology, or bornology in such a way that the definitional equalities for these
  structures are preserved; these are essential to avoid type class synthesis issues.

## Main results

* `dist_eq_zero`, `dist_pos`, `eq_of_forall_dist_le`, `eq_of_nnDist_eq_zero`: core
  characterizations of equality via distance.

## Implementation notes

A lot of elementary properties don't require `eq_of_dist_eq_zero`, hence are stated and proven
for `PseudoMetricSpace`s in `Mathlib/Topology/MetricSpace/Pseudo/Defs.lean`.

## Tags

metric, pseudometric space, dist
-/

@[expose] public section

assert_not_exists Finset.sum

open Set Filter Bornology
open scoped NNReal Uniformity

universe u v w

variable {X : Type u} {β : Type v} {Z : Type*}
variable [PseudoMetricSpace X]

/--
A metric space is a type endowed with a `ℝ`-valued distance `dist` satisfying
`dist x y = 0 ↔ x = y`, commutativity `dist x y = dist y x`, and the triangle inequality
`dist x z ≤ dist x y + dist y z`.

See pseudometric spaces (`PseudoMetricSpace`) for the similar class with the `dist x y = 0 ↔ x = y`
assumption weakened to `dist x x = 0`.

Any metric space is a T1 topological space and a uniform space (see `TopologicalSpace`, `T1Space`,
`UniformSpace`), where the topology and uniformity come from the metric.

We make the uniformity/topology part of the data instead of deriving it from the metric.
This e.g. ensures that we do not get a diamond when doing
`[MetricSpace X] [MetricSpace Y] : TopologicalSpace (X × Y)`:
The product metric and product topology agree, but not definitionally so.
See {library_note}`forgetful inheritance`. -/
@[wikidata Q180953]
class MetricSpace (X : Type u) : Type u extends PseudoMetricSpace X where
  eq_of_dist_eq_zero : ∀ {x y : X}, dist x y = 0 → x = y

/-- Two metric space structures with the same distance coincide. -/
@[ext]
theorem MetricSpace.ext {X : Type*} {m m' : MetricSpace X} (h : m.toDist = m'.toDist) :
    m = m' := by
  cases m; cases m'; congr; ext1; assumption

/-- Construct a metric space structure whose underlying topological space structure
(definitionally) agrees which a pre-existing topology which is compatible with a given distance
function. -/
@[instance_reducible]
def MetricSpace.ofDistTopology {X : Type u} [TopologicalSpace X] (dist : X → X → ℝ)
    (dist_self : ∀ x : X, dist x x = 0) (dist_comm : ∀ x y : X, dist x y = dist y x)
    (dist_triangle : ∀ x y z : X, dist x z ≤ dist x y + dist y z)
    (H : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dist x y < ε → y ∈ s)
    (eq_of_dist_eq_zero : ∀ x y : X, dist x y = 0 → x = y) : MetricSpace X :=
  { PseudoMetricSpace.ofDistTopology dist dist_self dist_comm dist_triangle H with
    eq_of_dist_eq_zero := eq_of_dist_eq_zero _ _ }

variable {Y : Type w} [MetricSpace Y]

theorem eq_of_dist_eq_zero {x y : Y} : dist x y = 0 → x = y :=
  MetricSpace.eq_of_dist_eq_zero

@[simp]
theorem dist_eq_zero {x y : Y} : dist x y = 0 ↔ x = y :=
  Iff.intro eq_of_dist_eq_zero fun this => this ▸ dist_self _

@[simp]
theorem zero_eq_dist {x y : Y} : 0 = dist x y ↔ x = y := by rw [eq_comm, dist_eq_zero]

theorem dist_ne_zero {x y : Y} : dist x y ≠ 0 ↔ x ≠ y := by
  simpa only [not_iff_not] using dist_eq_zero

@[simp]
theorem dist_le_zero {x y : Y} : dist x y ≤ 0 ↔ x = y := by
  simpa [le_antisymm_iff, dist_nonneg] using @dist_eq_zero _ _ x y

@[simp]
theorem dist_pos {x y : Y} : 0 < dist x y ↔ x ≠ y := by
  simpa only [not_le] using not_congr dist_le_zero

theorem eq_of_forall_dist_le {x y : Y} (h : ∀ ε > 0, dist x y ≤ ε) : x = y :=
  eq_of_dist_eq_zero (eq_of_le_of_forall_lt_imp_le_of_dense dist_nonneg h)

/-- Deduce the equality of points from the vanishing of the nonnegative distance -/
theorem eq_of_nnDist_eq_zero {x y : Y} : nnDist x y = 0 → x = y := by
  simp only [NNReal.eq_iff, ← dist_nnDist, imp_self, NNReal.coe_zero, dist_eq_zero]

@[deprecated (since := "2026-11-07")] alias eq_of_nndist_eq_zero := eq_of_nnDist_eq_zero

/-- Characterize the equality of points as the vanishing of the nonnegative distance -/
@[simp]
theorem nnDist_eq_zero {x y : Y} : nnDist x y = 0 ↔ x = y := by
  simp only [NNReal.eq_iff, ← dist_nnDist, NNReal.coe_zero, dist_eq_zero]

@[deprecated (since := "2026-11-07")] alias nndist_eq_zero := nnDist_eq_zero

@[simp]
theorem zero_eq_nnDist {x y : Y} : 0 = nnDist x y ↔ x = y := by
  simp only [NNReal.eq_iff, ← dist_nnDist, NNReal.coe_zero, zero_eq_dist]

@[deprecated (since := "2026-11-07")] alias zero_eq_nndist := zero_eq_nnDist

namespace Metric

variable {x : Y}

@[simp] theorem closedBall_zero : closedBall x 0 = {x} := Set.ext fun _ => dist_le_zero

@[simp] theorem sphere_zero : sphere x 0 = {x} := Set.ext fun _ => dist_eq_zero

theorem subsingleton_closedBall (x : Y) {r : ℝ} (hr : r ≤ 0) : (closedBall x r).Subsingleton := by
  rcases hr.lt_or_eq with (hr | rfl)
  · rw [closedBall_eq_empty.2 hr]
    exact subsingleton_empty
  · rw [closedBall_zero]
    exact subsingleton_singleton

theorem subsingleton_sphere (x : Y) {r : ℝ} (hr : r ≤ 0) : (sphere x r).Subsingleton :=
  (subsingleton_closedBall x hr).anti sphere_subset_closedBall

end Metric

/-- Build a new metric space from an old one where the bundled uniform structure is provably
(but typically non-definitionally) equal to some given uniform structure.
See {library_note}`forgetful inheritance`.
See {library_note}`reducible non-instances`.
-/
abbrev MetricSpace.replaceUniformity {Y} [U : UniformSpace Y] (m : MetricSpace Y)
    (H : 𝓤[U] = 𝓤[PseudoEMetricSpace.toUniformSpace]) : MetricSpace Y where
  toPseudoMetricSpace := PseudoMetricSpace.replaceUniformity m.toPseudoMetricSpace H
  eq_of_dist_eq_zero := @eq_of_dist_eq_zero _ _

theorem MetricSpace.replaceUniformity_eq {Y} [U : UniformSpace Y] (m : MetricSpace Y)
    (H : 𝓤[U] = 𝓤[PseudoEMetricSpace.toUniformSpace]) : m.replaceUniformity H = m := by
  ext; rfl

/-- Build a new metric space from an old one where the bundled topological structure is provably
(but typically non-definitionally) equal to some given topological structure.
See {library_note}`forgetful inheritance`.
See {library_note}`reducible non-instances`.
-/
abbrev MetricSpace.replaceTopology {Y} [U : TopologicalSpace Y] (m : MetricSpace Y)
    (H : U = m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) : MetricSpace Y :=
  @MetricSpace.replaceUniformity Y (m.toUniformSpace.replaceTopology H) m rfl

theorem MetricSpace.replaceTopology_eq {Y} [U : TopologicalSpace Y] (m : MetricSpace Y)
    (H : U = m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) :
    m.replaceTopology H = m := by
  ext; rfl

/-- Build a new metric space from an old one where the bundled bornology structure is provably
(but typically non-definitionally) equal to some given bornology structure.
See {library_note}`forgetful inheritance`.
See {library_note}`reducible non-instances`.
-/
abbrev MetricSpace.replaceBornology {X} [B : Bornology X] (m : MetricSpace X)
    (H : ∀ s, @IsBounded _ B s ↔ @IsBounded _ PseudoMetricSpace.toBornology s) : MetricSpace X :=
  { PseudoMetricSpace.replaceBornology _ H, m with toBornology := B }

theorem MetricSpace.replaceBornology_eq {X} [m : MetricSpace X] [B : Bornology X]
    (H : ∀ s, @IsBounded _ B s ↔ @IsBounded _ PseudoMetricSpace.toBornology s) :
    MetricSpace.replaceBornology _ H = m := by
  ext
  rfl

instance : MetricSpace Empty where
  dist _ _ := 0
  dist_self _ := rfl
  dist_comm _ _ := rfl
  edist _ _ := 0
  eq_of_dist_eq_zero _ := Subsingleton.elim _ _
  dist_triangle _ _ _ := show (0 : ℝ) ≤ 0 + 0 by rw [add_zero]
  toUniformSpace := inferInstance
  uniformity_dist := Subsingleton.elim _ _

instance : MetricSpace PUnit.{u + 1} where
  dist _ _ := 0
  dist_self _ := rfl
  dist_comm _ _ := rfl
  edist _ _ := 0
  eq_of_dist_eq_zero _ := Subsingleton.elim _ _
  dist_triangle _ _ _ := show (0 : ℝ) ≤ 0 + 0 by rw [add_zero]
  toUniformSpace := inferInstance
  uniformity_dist := by
    simp +contextual [principal_univ, eq_top_of_neBot (𝓤 PUnit)]

/-!
### `Additive`, `Multiplicative`

The distance on those type synonyms is inherited without change.
-/

open Additive Multiplicative

section

variable [Dist Z]

instance : Dist (Additive Z) := ‹Dist Z›
instance : Dist (Multiplicative Z) := ‹Dist Z›

@[simp] theorem dist_ofMul (a b : Z) : dist (ofMul a) (ofMul b) = dist a b := rfl

@[simp] theorem dist_ofAdd (a b : Z) : dist (ofAdd a) (ofAdd b) = dist a b := rfl

@[simp] theorem dist_toMul (a b : Additive Z) : dist a.toMul b.toMul = dist a b := rfl

@[simp] theorem dist_toAdd (a b : Multiplicative Z) : dist a.toAdd b.toAdd = dist a b := rfl

end

instance [MetricSpace Z] : MetricSpace (Additive Z) := ‹MetricSpace Z›
instance [MetricSpace Z] : MetricSpace (Multiplicative Z) := ‹MetricSpace Z›

/-!
### Order dual

The distance on this type synonym is inherited without change.
-/

open OrderDual

section

variable [Dist Z]

instance : Dist Zᵒᵈ := ‹Dist Z›

@[simp] theorem dist_toDual (a b : Z) : dist (toDual a) (toDual b) = dist a b := rfl

@[simp] theorem dist_ofDual (a b : Zᵒᵈ) : dist (ofDual a) (ofDual b) = dist a b := rfl

end

instance [MetricSpace Z] : MetricSpace Zᵒᵈ := ‹MetricSpace Z›
