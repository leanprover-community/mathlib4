/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Countable a.e. disjoint coverings of almost all points of a set

In this file we define a structure `MeasureTheory.Measure.AECoveringOn ι μ s`.
A term of this structure is a countable family of pairwise a.e. disjoint measurable sets
that covers `μ`-almost every point of `s`, indexed by `i : ι`.
The set `s` is not assumed to be measurable, and the sets of the family need not be subsets of `s`.

Covering theorems, e.g., the Vitali covering theorem and the Besicovitch covering theorem,
produce coverings of this type.

## Main definitions

* `MeasureTheory.Measure.AECoveringOn ι μ s`: a family of pairwise a.e. disjoint measurable sets
  that covers almost every point of `s`, indexed by `i : ι`.
* `MeasureTheory.Measure.AECoveringOn.ofSets`: the covering given by a set of sets.
* `MeasureTheory.Measure.AECoveringOn.toAESubset`,
  `MeasureTheory.Measure.AECoveringOn.ofAbsolutelyContinuous`:
  the same family, interpreted as a covering of a smaller set
  or as a covering with respect to another measure.

## Main results

* `MeasureTheory.Measure.AECoveringOn.outerMeasure_le_tsum`:
  if an outer measure `ρ` vanishes on `μ`-null sets,
  then `ρ s` is at most the sum of the values of `ρ` on the sets of the covering.
* `MeasureTheory.Measure.AECoveringOn.exists_finset_measure_sdiff_biUnion_lt`:
  if `μ s ≠ ∞`, then a finite subfamily covers `s` up to a set of arbitrarily small measure.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Function Topology

variable {X : Type*}

namespace MeasureTheory.Measure

variable [MeasurableSpace X]

/-- A countable family of pairwise a.e. disjoint measurable sets
that covers almost every point of `s`.

We require neither that `s` is measurable, nor that the sets of the family are subsets of `s`. -/
structure AECoveringOn (ι : Type*) (μ : Measure X) (s : Set X) where
  /-- The sets of the covering. -/
  covering : ι → Set X
  /-- The family is countable. -/
  countable_index : Countable ι
  /-- The sets of the family are pairwise a.e. disjoint. -/
  pairwise_aedisjoint : Pairwise (AEDisjoint μ on covering)
  /-- The sets of the family are measurable. -/
  measurableSet_covering (i : ι) : MeasurableSet (covering i)
  /-- The family covers almost every point of `s`. -/
  ae_subset_iUnion : s ≤ᵐ[μ] ⋃ i, covering i

namespace AECoveringOn

variable {ι : Type*} {μ : Measure X} {s : Set X}

attribute [aesop (rule_sets := [Measurable]) safe apply] measurableSet_covering

theorem measure_sdiff_iUnion (f : μ.AECoveringOn ι s) :
    μ (s \ ⋃ x, f.covering x) = 0 :=
  ae_subset.mp f.ae_subset_iUnion

theorem outerMeasure_le_tsum (f : μ.AECoveringOn ι s) {ρ : OuterMeasure X}
    (hρ : ∀ ⦃s⦄, μ s = 0 → ρ s = 0) : ρ s ≤ ∑' x, ρ (f.covering x) := by
  let := f.countable_index
  grw [← measure_iUnion_le, measure_mono_ae]
  exact f.ae_subset_iUnion.filter_mono fun t ht ↦ hρ ht

theorem measure_le_tsum_of_absolutelyContinuous (f : μ.AECoveringOn ι s)
    {ν : Measure X} (hν : ν ≪ μ) : ν s ≤ ∑' x, ν (f.covering x) :=
  f.outerMeasure_le_tsum hν

theorem measure_le_tsum (f : μ.AECoveringOn ι s) : μ s ≤ ∑' x, μ (f.covering x) :=
  f.measure_le_tsum_of_absolutelyContinuous .rfl

/-- Interpret an a.e. covering of `s` as an a.e. covering of `t`,
where `t` is a set such that almost every point of `t` belongs to `s`. -/
def toAESubset (f : AECoveringOn ι μ s) (t : Set X) (h : t ≤ᵐ[μ] s) :
    AECoveringOn ι μ t where
  __ := f
  ae_subset_iUnion := h.trans f.ae_subset_iUnion

@[simp]
theorem covering_toAESubset (f : AECoveringOn ι μ s) (t : Set X) (h : t ≤ᵐ[μ] s) :
    (f.toAESubset t h).covering = f.covering :=
  (rfl)

/-- Interpret an a.e. covering with respect to `μ` as an a.e. covering with respect to `ν`,
where `ν` is a measure absolutely continuous with respect to `μ`. -/
def ofAbsolutelyContinuous (f : AECoveringOn ι μ s) (ν : Measure X) (hν : ν ≪ μ) :
    AECoveringOn ι ν s where
  __ := f
  pairwise_aedisjoint := f.pairwise_aedisjoint.mono fun _ _ h ↦ hν h
  ae_subset_iUnion := f.ae_subset_iUnion.filter_mono hν.ae_le

@[simp]
theorem covering_ofAbsolutelyContinuous (f : AECoveringOn ι μ s) (ν : Measure X) (hν : ν ≪ μ) :
    (f.ofAbsolutelyContinuous ν hν).covering = f.covering :=
  (rfl)

/-- If `s` has finite measure, then the measure of the part of `s`
not covered by a finite subfamily of an a.e. covering tends to zero. -/
theorem tendsto_measure_sdiff_biUnion_finset (f : μ.AECoveringOn ι s) (hs : μ s ≠ ∞) :
    Tendsto (fun t : Finset ι ↦ μ (s \ ⋃ i ∈ t, f.covering i)) atTop (𝓝 0) := by
  let := f.countable_index
  have key : Tendsto (fun t : Finset ι ↦ μ.restrict s (⋃ i ∈ t, f.covering i)ᶜ) atTop
      (𝓝 (μ.restrict s (⋂ t : Finset ι, (⋃ i ∈ t, f.covering i)ᶜ))) := by
    refine tendsto_measure_iInter_atTop (by measurability) ?_ ⟨∅, ?_⟩
    · exact fun t₁ t₂ h ↦ compl_subset_compl.2 <| biUnion_subset_biUnion_left h
    · simpa using hs
  simpa (disch := measurability) only [Measure.restrict_apply, ← sdiff_eq_compl_inter,
    ← compl_iUnion, ← iUnion_eq_iUnion_finset, f.measure_sdiff_iUnion] using key

/-- If `s` has finite measure, then any a.e. covering of `s` has a finite subfamily
that covers `s` up to a set of arbitrarily small measure. -/
theorem exists_finset_measure_sdiff_biUnion_lt (f : μ.AECoveringOn ι s) (hs : μ s ≠ ∞)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ t : Finset ι, μ (s \ ⋃ i ∈ t, f.covering i) < ε :=
  ((f.tendsto_measure_sdiff_biUnion_finset hs).eventually_lt_const
    (pos_iff_ne_zero.2 hε)).exists

/-- A countable family of pairwise a.e. disjoint measurable sets
that covers almost all points of `s`,
interpreted as an a.e. covering indexed by the elements of the family. -/
def ofSets (S : Set (Set X)) (hc : S.Countable) (hd : S.Pairwise (AEDisjoint μ))
    (hm : ∀ t ∈ S, MeasurableSet t) (hs : s ≤ᵐ[μ] ⋃₀ S) : μ.AECoveringOn S s where
  covering := (↑)
  countable_index := hc.to_subtype
  pairwise_aedisjoint := hd.subtype
  measurableSet_covering t := hm t t.property
  ae_subset_iUnion := by rwa [← sUnion_eq_iUnion]

@[simp]
theorem covering_ofSets (S : Set (Set X)) (hc : S.Countable) (hd : S.Pairwise (AEDisjoint μ))
    (hm : ∀ t ∈ S, MeasurableSet t) (hs : s ≤ᵐ[μ] ⋃₀ S) :
    (ofSets S hc hd hm hs).covering = (↑) :=
  (rfl)

end AECoveringOn

end MeasureTheory.Measure
