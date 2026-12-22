/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.DiscreteMeasure.Defs

/-!
# Basic properties of discrete measures

## Main statements

* `discrete_iUnion_le`, `discrete_iUnion`, `Measure.IsDiscrete.measure_iUnion`:
  subadditivity for arbitrary, not only countable, unions of measurable sets, and additivity for
  disjoint such unions.
* `discrete_id_apply`, `discrete_id_apply_singleton`: the measure of a set and of a
  point under `discrete w id`.
* `Measure.IsDiscrete.ext_iff`: a discrete measure with null measurable points is determined by the
  masses of its points.
* `Measure.IsDiscrete.isProbabilityMeasure_iff`: characterisation of probability measures among
  discrete measures, assuming `[MeasurableSingletonClass (NullMeasurableSpace α μ)]`.

## Implementation notes

Many results assume `[MeasurableSingletonClass (NullMeasurableSpace α μ)]`, i.e. that points are
null measurable for `μ`, rather than `[MeasurableSingletonClass α]`. This is the natural
assumption connecting discrete measures with measure theory: every point of positive mass is then
measurable (`measurableSet_singleton_of_discrete`), and a discrete measure is determined by the
masses of its points (`Measure.IsDiscrete.eq_discrete`, `Measure.IsDiscrete.ext_iff`), while
nothing is required of points of zero mass. The assumption is inferred from
`[MeasurableSingletonClass α]`. Where a result only needs particular sets to be null measurable,
a `₀` version takes this as an explicit hypothesis (e.g. `discrete_id_apply_singleton₀`), and the
version assuming `[MeasurableSingletonClass (NullMeasurableSpace α μ)]` is deduced from it.

## Tags

discrete measure, weight function, mass function, sum of Dirac measures
-/

@[expose] public section

open Function Set
open scoped ENNReal

namespace MeasureTheory

variable {α ι ι' : Type*} [MeasurableSpace α]

namespace Measure

lemma discrete_apply_eq_tsum_subtype₀ {p : ι → ℝ≥0∞} {x : ι → α} {s : Set α}
    (hs : NullMeasurableSet s (discrete p x)) :
    discrete p x s = ∑' i : x ⁻¹' s, p i := by
  rw [discrete_apply₀ hs, tsum_subtype]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : p i = 0
  · simp [hi, indicator_apply_eq_zero.2 fun _ ↦ hi]
  rw [dirac_apply₀ _ (hs.mono_ac (dirac_absolutelyContinuous_discrete x hi))]
  by_cases hxi : x i ∈ s <;> simp [hxi]

lemma discrete_apply_eq_tsum_subtype (p : ι → ℝ≥0∞) (x : ι → α) {s : Set α}
    (hs : MeasurableSet s) : discrete p x s = ∑' i : x ⁻¹' s, p i :=
  discrete_apply_eq_tsum_subtype₀ hs.nullMeasurableSet

/-- For an arbitrary set `s`, the total weight of the indices `i` with `x i ∈ s` is at most the
measure of `s`. -/
lemma tsum_subtype_le_discrete_apply (p : ι → ℝ≥0∞) (x : ι → α) (s : Set α) :
    ∑' i : x ⁻¹' s, p i ≤ discrete p x s := by
  rw [← measure_toMeasurable s, discrete_apply_eq_tsum_subtype₀
    (measurableSet_toMeasurable _ s).nullMeasurableSet]
  exact tsum_mono_subtype p (preimage_mono (subset_toMeasurable _ s))

/-- Subadditivity of a discrete measure holds for arbitrary, not only countable, unions of
null-measurable sets. -/
lemma discrete_iUnion_le₀ {p : ι → ℝ≥0∞} {x : ι → α} {s : ι' → Set α}
    (hU : NullMeasurableSet (⋃ j, s j) (discrete p x)) :
    discrete p x (⋃ j, s j) ≤ ∑' j, discrete p x (s j) := by
  rw [discrete_apply_eq_tsum_subtype₀ hU, preimage_iUnion]
  exact (tsum_iUnion_le_tsum p fun j ↦ x ⁻¹' s j).trans
    (tsum_le_tsum fun j ↦ tsum_subtype_le_discrete_apply p x (s j))

/-- Subadditivity of a discrete measure holds for arbitrary, not only countable, unions of
measurable sets. -/
lemma discrete_iUnion_le (p : ι → ℝ≥0∞) (x : ι → α) {s : ι' → Set α}
    (hU : MeasurableSet (⋃ j, s j)) :
    discrete p x (⋃ j, s j) ≤ ∑' j, discrete p x (s j) :=
  discrete_iUnion_le₀ hU.nullMeasurableSet

/-- Additivity of a discrete measure holds for arbitrary, not only countable, disjoint unions of
null-measurable sets. -/
lemma discrete_iUnion₀ {p : ι → ℝ≥0∞} {x : ι → α} {s : ι' → Set α}
    (hs : ∀ j, NullMeasurableSet (s j) (discrete p x))
    (hU : NullMeasurableSet (⋃ j, s j) (discrete p x))
    (hd : Pairwise (AEDisjoint (discrete p x) on s)) :
    discrete p x (⋃ j, s j) = ∑' j, discrete p x (s j) :=
  le_antisymm (discrete_iUnion_le₀ hU) (tsum_meas_le_meas_iUnion_of_disjoint₀ _ hs hd)

/-- Additivity of a discrete measure holds for arbitrary, not only countable, disjoint unions of
measurable sets. -/
lemma discrete_iUnion (p : ι → ℝ≥0∞) (x : ι → α) {s : ι' → Set α}
    (hs : ∀ j, MeasurableSet (s j)) (hU : MeasurableSet (⋃ j, s j))
    (hd : Pairwise (Disjoint on s)) :
    discrete p x (⋃ j, s j) = ∑' j, discrete p x (s j) :=
  discrete_iUnion₀ (fun j ↦ (hs j).nullMeasurableSet) hU.nullMeasurableSet hd.aedisjoint

lemma discrete_apply_eq_tsum_indicator₀ {p : ι → ℝ≥0∞} {x : ι → α} {s : Set α}
    (hs : NullMeasurableSet s (discrete p x)) :
    discrete p x s = ∑' i, p i * s.indicator 1 (x i) := by
  rw [discrete_apply_eq_tsum_subtype₀ hs, tsum_subtype]
  refine tsum_congr fun i ↦ ?_
  by_cases hxi : x i ∈ s <;> simp [hxi]

lemma discrete_apply_eq_tsum_indicator (p : ι → ℝ≥0∞) (x : ι → α) {s : Set α}
    (hs : MeasurableSet s) : discrete p x s = ∑' i, p i * s.indicator 1 (x i) :=
  discrete_apply_eq_tsum_indicator₀ hs.nullMeasurableSet

lemma discrete_apply_univ (p : ι → ℝ≥0∞) (x : ι → α) :
    discrete p x univ = ∑' i, p i := by
  simp [discrete_apply₀ MeasurableSet.univ.nullMeasurableSet]

/-! ### Weights indexed by the points themselves

`discrete w id` is the measure with weight `w a` at `a`. -/

section Id

variable {s t u : Set α}

lemma discrete_id_apply₀ {w : α → ℝ≥0∞} (hs : NullMeasurableSet s (discrete w id)) :
    discrete w id s = ∑' a, s.indicator w a := by
  rw [discrete_apply_eq_tsum_indicator₀ hs]
  refine tsum_congr fun a ↦ ?_
  by_cases h : a ∈ s <;> simp [h]

lemma discrete_id_apply (w : α → ℝ≥0∞) (hs : MeasurableSet s) :
    discrete w id s = ∑' a, s.indicator w a :=
  discrete_id_apply₀ hs.nullMeasurableSet

lemma discrete_id_apply_singleton₀ {w : α → ℝ≥0∞} {a : α}
    (ha : NullMeasurableSet {a} (discrete w id)) : discrete w id {a} = w a := by
  rw [discrete_id_apply₀ ha, tsum_eq_single a fun b hb ↦ by simp [hb]]
  simp

@[simp]
lemma discrete_id_apply_singleton (w : α → ℝ≥0∞)
    [MeasurableSingletonClass (NullMeasurableSpace α (discrete w id))] (a : α) :
    discrete w id {a} = w a :=
  discrete_id_apply_singleton₀ (nullMeasurableSet_singleton a)

lemma discrete_id_apply_eq_tsum_subtype (w : α → ℝ≥0∞) (hs : MeasurableSet s) :
    discrete w id s = ∑' a : s, w a := by
  rw [discrete_id_apply _ hs, tsum_subtype]

lemma discrete_id_apply_eq_zero_iff (w : α → ℝ≥0∞) (hs : MeasurableSet s) :
    discrete w id s = 0 ↔ Disjoint (support w) s := by
  rw [discrete_id_apply _ hs, tsum_eq_zero_iff]
  exact funext_iff.symm.trans indicator_eq_zero'

lemma discrete_id_mono {w : α → ℝ≥0∞} (hs : MeasurableSet s) (h : s ∩ support w ⊆ t) :
    discrete w id s ≤ discrete w id t := by
  rw [discrete_id_apply _ hs]
  refine le_trans ?_ (tsum_subtype_le_discrete_apply w id t)
  rw [tsum_subtype]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : w a = 0
  · simp [indicator_apply_eq_zero.2 fun _ ↦ ha]
  by_cases has : a ∈ s
  · simp [has, h ⟨has, ha⟩]
  · simp [has]

lemma discrete_id_apply_eq_of_inter_eq {w : α → ℝ≥0∞} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (h : s ∩ support w = t ∩ support w) :
    discrete w id s = discrete w id t :=
  le_antisymm (discrete_id_mono hs (h.trans_subset inter_subset_left))
    (discrete_id_mono ht (h.symm.trans_subset inter_subset_left))

lemma discrete_id_apply_inter {w : α → ℝ≥0∞} (hs : MeasurableSet s) (h : support w ⊆ u) :
    discrete w id (s ∩ u) = discrete w id s :=
  le_antisymm (measure_mono inter_subset_left) (discrete_id_mono hs fun _ ha ↦ ⟨ha.1, h ha.2⟩)

lemma restrict_discrete_id {w : α → ℝ≥0∞} (h : support w ⊆ u) :
    (discrete w id).restrict u = discrete w id := by
  ext s hs
  rw [restrict_apply hs, discrete_id_apply_inter hs h]

lemma discrete_id_apply_finset₀ {w : α → ℝ≥0∞} {s : Finset α}
    (hs : NullMeasurableSet (s : Set α) (discrete w id)) : discrete w id s = ∑ a ∈ s, w a := by
  rw [discrete_id_apply₀ hs, ← tsum_subtype, Finset.tsum_subtype']

lemma discrete_id_apply_finset (w : α → ℝ≥0∞)
    [MeasurableSingletonClass (NullMeasurableSpace α (discrete w id))] (s : Finset α) :
    discrete w id s = ∑ a ∈ s, w a :=
  discrete_id_apply_finset₀ (s.measurableSet (α := NullMeasurableSpace α (discrete w id)))

lemma discrete_id_apply_fintype₀ [Fintype α] {w : α → ℝ≥0∞}
    (hs : NullMeasurableSet s (discrete w id)) : discrete w id s = ∑ a, s.indicator w a := by
  rw [discrete_id_apply₀ hs, tsum_fintype]

@[simp]
lemma discrete_id_apply_fintype (w : α → ℝ≥0∞)
    [MeasurableSingletonClass (NullMeasurableSpace α (discrete w id))] [Fintype α]
    (s : Set α) : discrete w id s = ∑ a, s.indicator w a :=
  discrete_id_apply_fintype₀ (s.toFinite.measurableSet (α := NullMeasurableSpace α (discrete w id)))

lemma discrete_id_injective [MeasurableSingletonClass α] :
    Injective fun w : α → ℝ≥0∞ ↦ discrete w id := fun w w' h ↦ funext fun a ↦ by
  simpa using congrArg (· {a}) h

@[simp]
lemma discrete_id_inj [MeasurableSingletonClass α] {w w' : α → ℝ≥0∞} :
    discrete w id = discrete w' id ↔ w = w' :=
  discrete_id_injective.eq_iff

end Id

end Measure

open Measure

/-- Additivity of a discrete measure holds for arbitrary, not only countable, disjoint unions of
measurable sets. -/
lemma Measure.IsDiscrete.measure_iUnion (μ : Measure α) [μ.IsDiscrete] {s : ι → Set α}
    (hs : ∀ i, MeasurableSet (s i)) (hU : MeasurableSet (⋃ i, s i))
    (hd : Pairwise (Disjoint on s)) : μ (⋃ i, s i) = ∑' i, μ (s i) := by
  obtain ⟨p, rfl⟩ := μ.exists_eq_discrete
  exact discrete_iUnion _ _ hs hU hd

section MeasurableSingletonClass

variable {μ ν : Measure α} [μ.IsDiscrete]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

variable (μ) in
lemma Measure.IsDiscrete.eq_discrete : μ = discrete (fun a ↦ μ {a}) id := by
  obtain ⟨p, rfl⟩ := μ.exists_eq_discrete
  simp

lemma Measure.IsDiscrete.ext_iff [ν.IsDiscrete]
    [MeasurableSingletonClass (NullMeasurableSpace α ν)] : μ = ν ↔ ∀ a, μ {a} = ν {a} := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [IsDiscrete.eq_discrete μ, IsDiscrete.eq_discrete ν]
  simp_rw [h]

lemma Measure.IsDiscrete.apply_eq_tsum₀ {s : Set α} (hs : NullMeasurableSet s μ) :
    μ s = ∑' a, s.indicator (fun a ↦ μ {a}) a := by
  rw [IsDiscrete.eq_discrete μ] at hs
  conv_lhs => rw [IsDiscrete.eq_discrete μ]
  exact discrete_id_apply₀ hs

variable (μ) in
lemma Measure.IsDiscrete.apply_eq_tsum {s : Set α} (hs : MeasurableSet s) :
    μ s = ∑' a, s.indicator (fun a ↦ μ {a}) a :=
  apply_eq_tsum₀ hs.nullMeasurableSet

lemma Measure.IsDiscrete.isProbabilityMeasure_iff : IsProbabilityMeasure μ ↔ ∑' a, μ {a} = 1 := by
  rw [MeasureTheory.isProbabilityMeasure_iff, IsDiscrete.apply_eq_tsum μ .univ]
  simp

end MeasurableSingletonClass

end MeasureTheory
