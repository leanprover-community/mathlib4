/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Discrete measures

A discrete measure is a sum of weighted Dirac measures.

## Main definitions

* `Measure.discreteMeasure p x`: the measure `∑ i, p i • dirac (x i)`.
* `IsDiscreteMeasure μ`: the typeclass stating that `∃ p : α → ℝ≥0∞, μ = discreteMeasure p id`.

## Main statements

* API for `discreteMeasure` and `IsDiscreteMeasure`: these are closed under `•`
  (`discreteMeasure_smul`, `isDiscreteMeasure_smul`), `+` (`discreteMeasure_add`,
  `isDiscreteMeasure_add`), `sum` and `tsum` (`discreteMeasure_tsum`, `sum_discreteMeasure`,
  `isDiscreteMeasure_sum`).
* `discreteMeasure_iUnion_le`, `discreteMeasure_iUnion`, `IsDiscreteMeasure.measure_iUnion`:
  subadditivity for arbitrary, not only countable, unions of measurable sets, and additivity for
  disjoint such unions.
* `IsDiscreteMeasure.isProbabilityMeasure_iff`: characterisation of probability measures among
  discrete measures, assuming `[MeasurableSingletonClass (NullMeasurableSpace α μ)]`.

## Implementation notes

`IsDiscreteMeasure` neither implies `SFinite μ` nor `MeasurableSingletonClass`. Results that need
these properties assume them separately, typically as
`[SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]`. The condition
`MeasurableSingletonClass (NullMeasurableSpace α μ)` holds if `MeasurableSingletonClass α` does
(`NullMeasurableSet.instMeasurableSingletonClass`). It means that every point of positive mass is a
measurable set (`NullMeasurableSet.measurableSet_singleton_of_measure_ne_zero`).

## Tags

discrete measure, weight function, mass function, sum of Dirac measures
-/

@[expose] public section

open Function Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α ι ι' : Type*} [MeasurableSpace α]

namespace Measure

/-- The discrete measure with weights `p` at the points `x`. -/
noncomputable def discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) : Measure α :=
  sum fun i ↦ p i • dirac (x i)

lemma discreteMeasure_def (p : ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure p x = sum fun i ↦ p i • dirac (x i) := rfl

lemma discreteMeasure_apply₀ {p : ι → ℝ≥0∞} {x : ι → α} {s : Set α}
    (hs : NullMeasurableSet s (discreteMeasure p x)) :
    discreteMeasure p x s = ∑' i, p i * dirac (x i) s := by
  simp [discreteMeasure, sum_apply₀ _ hs]

lemma discreteMeasure_apply [Countable ι] (p : ι → ℝ≥0∞) (x : ι → α) (s : Set α) :
    discreteMeasure p x s = ∑' i, p i * dirac (x i) s := by
  simp [discreteMeasure, sum_apply_of_countable]

lemma smul_dirac_le_discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) (i : ι) :
    p i • dirac (x i) ≤ discreteMeasure p x :=
  le_sum (fun i ↦ p i • dirac (x i)) i

/-- The weight of a point is at most the mass of the point. -/
lemma le_discreteMeasure_apply_singleton (p : ι → ℝ≥0∞) (x : ι → α) (i : ι) :
    p i ≤ discreteMeasure p x {x i} := by
  simpa using Measure.le_iff'.1 (smul_dirac_le_discreteMeasure p x i) {x i}

lemma dirac_absolutelyContinuous_discreteMeasure {p : ι → ℝ≥0∞} (x : ι → α) {i : ι}
    (hi : p i ≠ 0) : dirac (x i) ≪ discreteMeasure p x :=
  absolutelyContinuous_sum_right i (absolutelyContinuous_smul hi)

/-- If points are null measurable for `discreteMeasure p x`, then every point `x i` with positive
weight is measurable. -/
lemma measurableSet_singleton_of_discreteMeasure {p : ι → ℝ≥0∞} (x : ι → α)
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure p x))] {i : ι}
    (hi : p i ≠ 0) : MeasurableSet {x i} := by
  have h : NullMeasurableSet {x i} (dirac (x i)) :=
    (nullMeasurableSet_singleton (x i)).mono_ac (dirac_absolutelyContinuous_discreteMeasure x hi)
  exact h.measurableSet_singleton_of_measure_ne_zero (by simp)

@[simp]
lemma discreteMeasure_zero (x : ι → α) : discreteMeasure 0 x = 0 := by
  simp [discreteMeasure]

@[simp]
lemma discreteMeasure_single [DecidableEq ι] (i : ι) (c : ℝ≥0∞) (x : ι → α) :
    discreteMeasure (Pi.single i c) x = c • dirac (x i) := by
  ext s hs
  simp [discreteMeasure, hs, Pi.single_apply, apply_ite, ite_apply]

lemma dirac_eq_discreteMeasure (a : α) :
    dirac a = discreteMeasure (fun _ : Unit ↦ 1) fun _ ↦ a := by
  simp [discreteMeasure]

lemma discreteMeasure_smul (c : ℝ≥0∞) (p : ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure (c • p) x = c • discreteMeasure p x := by
  ext s hs
  simp [discreteMeasure_apply₀ hs.nullMeasurableSet, ← ENNReal.tsum_mul_left, mul_assoc]

lemma discreteMeasure_add (p q : ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure (p + q) x = discreteMeasure p x + discreteMeasure q x := by
  ext s hs
  simp [discreteMeasure_apply₀ hs.nullMeasurableSet, add_mul, tsum_add]

lemma discreteMeasure_tsum (p : ι' → ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure (fun i ↦ ∑' j, p j i) x = sum fun j ↦ discreteMeasure (p j) x := by
  ext s hs
  simp [discreteMeasure, hs, ← ENNReal.tsum_mul_right, tsum_comm (ι := ι)]

/-- A sum of discrete measures, over any index type, is a discrete measure. -/
lemma sum_discreteMeasure (p : ι' → ι → ℝ≥0∞) (x : ι' → ι → α) :
    (sum fun j ↦ discreteMeasure (p j) (x j)) =
      discreteMeasure (fun k : ι' × ι ↦ p k.1 k.2) fun k ↦ x k.1 k.2 := by
  simp [discreteMeasure, sum_sum]

/-- Regrouping along the fibres of `x`: every `discreteMeasure p x` is of the form
`discreteMeasure w id`. -/
lemma discreteMeasure_eq_discreteMeasure_id (p : ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure p x = discreteMeasure (fun a ↦ ∑' i : x ⁻¹' {a}, p i) id := by
  ext s hs
  simp only [discreteMeasure_apply₀ hs.nullMeasurableSet, ← ENNReal.tsum_mul_right, id_eq]
  rw [← tsum_fiberwise]
  exact tsum_congr fun a ↦ tsum_congr fun i ↦ by rw [i.property]

lemma discreteMeasure_apply_eq_tsum_subtype₀ {p : ι → ℝ≥0∞} {x : ι → α} {s : Set α}
    (hs : NullMeasurableSet s (discreteMeasure p x)) :
    discreteMeasure p x s = ∑' i : x ⁻¹' s, p i := by
  rw [discreteMeasure_apply₀ hs, tsum_subtype]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : p i = 0
  · simp [hi, indicator_apply_eq_zero.2 fun _ ↦ hi]
  rw [dirac_apply₀ _ (hs.mono_ac (dirac_absolutelyContinuous_discreteMeasure x hi))]
  by_cases hxi : x i ∈ s <;> simp [hxi]

/-- For an arbitrary set `s`, the total weight of the indices `i` with `x i ∈ s` is at most the
measure of `s`. -/
lemma tsum_subtype_le_discreteMeasure_apply (p : ι → ℝ≥0∞) (x : ι → α) (s : Set α) :
    ∑' i : x ⁻¹' s, p i ≤ discreteMeasure p x s := by
  rw [← measure_toMeasurable s, discreteMeasure_apply_eq_tsum_subtype₀
    (measurableSet_toMeasurable _ s).nullMeasurableSet]
  exact tsum_mono_subtype p (preimage_mono (subset_toMeasurable _ s))

/-- Subadditivity of a discrete measure holds for arbitrary, not only countable, unions of
null-measurable sets. -/
lemma discreteMeasure_iUnion_le₀ {p : ι → ℝ≥0∞} {x : ι → α} {s : ι' → Set α}
    (hU : NullMeasurableSet (⋃ j, s j) (discreteMeasure p x)) :
    discreteMeasure p x (⋃ j, s j) ≤ ∑' j, discreteMeasure p x (s j) := by
  rw [discreteMeasure_apply_eq_tsum_subtype₀ hU, preimage_iUnion]
  exact (tsum_iUnion_le_tsum p fun j ↦ x ⁻¹' s j).trans
    (tsum_le_tsum fun j ↦ tsum_subtype_le_discreteMeasure_apply p x (s j))

/-- Subadditivity of a discrete measure holds for arbitrary, not only countable, unions of
measurable sets. -/
lemma discreteMeasure_iUnion_le (p : ι → ℝ≥0∞) (x : ι → α) {s : ι' → Set α}
    (hU : MeasurableSet (⋃ j, s j)) :
    discreteMeasure p x (⋃ j, s j) ≤ ∑' j, discreteMeasure p x (s j) :=
  discreteMeasure_iUnion_le₀ hU.nullMeasurableSet

/-- Additivity of a discrete measure holds for arbitrary, not only countable, disjoint unions of
null-measurable sets. -/
lemma discreteMeasure_iUnion₀ {p : ι → ℝ≥0∞} {x : ι → α} {s : ι' → Set α}
    (hs : ∀ j, NullMeasurableSet (s j) (discreteMeasure p x))
    (hU : NullMeasurableSet (⋃ j, s j) (discreteMeasure p x))
    (hd : Pairwise (AEDisjoint (discreteMeasure p x) on s)) :
    discreteMeasure p x (⋃ j, s j) = ∑' j, discreteMeasure p x (s j) :=
  le_antisymm (discreteMeasure_iUnion_le₀ hU) (tsum_meas_le_meas_iUnion_of_disjoint₀ _ hs hd)

/-- Additivity of a discrete measure holds for arbitrary, not only countable, disjoint unions of
measurable sets. -/
lemma discreteMeasure_iUnion (p : ι → ℝ≥0∞) (x : ι → α) {s : ι' → Set α}
    (hs : ∀ j, MeasurableSet (s j)) (hU : MeasurableSet (⋃ j, s j))
    (hd : Pairwise (Disjoint on s)) :
    discreteMeasure p x (⋃ j, s j) = ∑' j, discreteMeasure p x (s j) :=
  discreteMeasure_iUnion₀ (fun j ↦ (hs j).nullMeasurableSet) hU.nullMeasurableSet hd.aedisjoint

lemma discreteMeasure_apply_eq_tsum_indicator₀ {p : ι → ℝ≥0∞} {x : ι → α} {s : Set α}
    (hs : NullMeasurableSet s (discreteMeasure p x)) :
    discreteMeasure p x s = ∑' i, p i * s.indicator 1 (x i) := by
  rw [discreteMeasure_apply_eq_tsum_subtype₀ hs, tsum_subtype]
  refine tsum_congr fun i ↦ ?_
  by_cases hxi : x i ∈ s <;> simp [hxi]

lemma discreteMeasure_apply_eq_tsum_indicator (p : ι → ℝ≥0∞) (x : ι → α) {s : Set α}
    (hs : MeasurableSet s) : discreteMeasure p x s = ∑' i, p i * s.indicator 1 (x i) :=
  discreteMeasure_apply_eq_tsum_indicator₀ hs.nullMeasurableSet

lemma discreteMeasure_apply_univ (p : ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure p x univ = ∑' i, p i := by
  simp [discreteMeasure_apply₀ MeasurableSet.univ.nullMeasurableSet]

/-! ### Weights indexed by the points themselves

`discreteMeasure w id` is the measure with weight `w a` at `a`. -/

section Id

variable {s t u : Set α}

lemma discreteMeasure_id_apply (w : α → ℝ≥0∞) (hs : MeasurableSet s) :
    discreteMeasure w id s = ∑' a, s.indicator w a := by
  rw [discreteMeasure_apply_eq_tsum_indicator _ _ hs]
  refine tsum_congr fun a ↦ ?_
  by_cases h : a ∈ s <;> simp [h]

lemma discreteMeasure_id_apply₀ {w : α → ℝ≥0∞} (hs : NullMeasurableSet s (discreteMeasure w id)) :
    discreteMeasure w id s = ∑' a, s.indicator w a := by
  rw [discreteMeasure, sum_apply₀ _ hs]
  refine tsum_congr fun a ↦ ?_
  by_cases hw : w a = 0
  · rw [smul_apply, hw, zero_smul, indicator_apply_eq_zero.2 fun _ ↦ hw]
  rw [smul_apply, smul_eq_mul,
    dirac_apply₀ _ (hs.mono_ac (dirac_absolutelyContinuous_discreteMeasure id hw))]
  by_cases ha : a ∈ s <;> simp [ha]

@[simp]
lemma discreteMeasure_id_apply_singleton (w : α → ℝ≥0∞)
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure w id))] (a : α) :
    discreteMeasure w id {a} = w a := by
  have h : NullMeasurableSet {a} (discreteMeasure w id) :=
    measurableSet_singleton (α := NullMeasurableSpace α (discreteMeasure w id)) a
  rw [discreteMeasure_id_apply₀ h, tsum_eq_single a fun b hb ↦ by simp [hb]]
  simp

lemma discreteMeasure_id_apply_eq_tsum_subtype (w : α → ℝ≥0∞) (hs : MeasurableSet s) :
    discreteMeasure w id s = ∑' a : s, w a := by
  rw [discreteMeasure_id_apply _ hs, tsum_subtype]

lemma discreteMeasure_id_apply_eq_zero_iff (w : α → ℝ≥0∞) (hs : MeasurableSet s) :
    discreteMeasure w id s = 0 ↔ Disjoint (support w) s := by
  rw [discreteMeasure_id_apply _ hs, tsum_eq_zero_iff]
  exact funext_iff.symm.trans indicator_eq_zero'

@[simp]
lemma discreteMeasure_id_apply_inter {w : α → ℝ≥0∞} (hs : MeasurableSet s) (hu : MeasurableSet u)
    (h : support w ⊆ u) : discreteMeasure w id (s ∩ u) = discreteMeasure w id s := by
  rw [discreteMeasure_id_apply _ (hs.inter hu), discreteMeasure_id_apply _ hs]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : w a = 0
  · rw [indicator_apply_eq_zero.2 fun _ ↦ ha, indicator_apply_eq_zero.2 fun _ ↦ ha]
  · have hau : a ∈ u := h ha
    by_cases has : a ∈ s <;> simp [has, hau]

lemma discreteMeasure_id_apply_eq_of_inter_eq {w : α → ℝ≥0∞} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hu : MeasurableSet u) (h : support w ⊆ u) (hst : s ∩ u = t ∩ u) :
    discreteMeasure w id s = discreteMeasure w id t := by
  rw [← discreteMeasure_id_apply_inter hs hu h, ← discreteMeasure_id_apply_inter ht hu h, hst]

lemma discreteMeasure_id_mono {w : α → ℝ≥0∞} (hs : MeasurableSet s) (hu : MeasurableSet u)
    (h : s ∩ u ⊆ t) (hw : support w ⊆ u) : discreteMeasure w id s ≤ discreteMeasure w id t := by
  rw [← discreteMeasure_id_apply_inter hs hu hw]
  exact measure_mono h

@[simp]
lemma restrict_discreteMeasure_id {w : α → ℝ≥0∞} (hu : MeasurableSet u) (h : support w ⊆ u) :
    (discreteMeasure w id).restrict u = discreteMeasure w id := by
  ext s hs
  rw [restrict_apply hs, discreteMeasure_id_apply_inter hs hu h]

lemma discreteMeasure_id_apply_finset (w : α → ℝ≥0∞)
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure w id))] (s : Finset α) :
    discreteMeasure w id s = ∑ a ∈ s, w a := by
  have h : NullMeasurableSet (s : Set α) (discreteMeasure w id) :=
    s.measurableSet (α := NullMeasurableSpace α (discreteMeasure w id))
  rw [discreteMeasure_id_apply₀ h, ← tsum_subtype, Finset.tsum_subtype']

@[simp]
lemma discreteMeasure_id_apply_fintype (w : α → ℝ≥0∞)
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure w id))] [Fintype α]
    (s : Set α) : discreteMeasure w id s = ∑ a, s.indicator w a := by
  have h : NullMeasurableSet s (discreteMeasure w id) :=
    s.toFinite.measurableSet (α := NullMeasurableSpace α (discreteMeasure w id))
  rw [discreteMeasure_id_apply₀ h, tsum_fintype]

lemma discreteMeasure_id_injective [MeasurableSingletonClass α] :
    Injective fun w : α → ℝ≥0∞ ↦ discreteMeasure w id := fun w w' h ↦ funext fun a ↦ by
  simpa using congrArg (· {a}) h

@[simp]
lemma discreteMeasure_id_inj [MeasurableSingletonClass α] {w w' : α → ℝ≥0∞} :
    discreteMeasure w id = discreteMeasure w' id ↔ w = w' :=
  discreteMeasure_id_injective.eq_iff

end Id

end Measure

open Measure

/-- A measure is discrete if it is a sum of weighted Dirac measures. -/
class IsDiscreteMeasure (μ : Measure α) : Prop where
  exists_eq_discreteMeasure : ∃ p : α → ℝ≥0∞, μ = discreteMeasure p id

section Instances

instance isDiscreteMeasure_discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) :
    IsDiscreteMeasure (discreteMeasure p x) :=
  ⟨⟨_, discreteMeasure_eq_discreteMeasure_id p x⟩⟩

lemma IsDiscreteMeasure.exists_eq (μ : Measure α) [IsDiscreteMeasure μ] :
    ∃ p : α → ℝ≥0∞, μ = discreteMeasure p id :=
  IsDiscreteMeasure.exists_eq_discreteMeasure

instance isDiscreteMeasure_dirac (a : α) : IsDiscreteMeasure (dirac a) := by
  rw [dirac_eq_discreteMeasure]
  infer_instance

instance isDiscreteMeasure_zero : IsDiscreteMeasure (0 : Measure α) := by
  rw [← discreteMeasure_zero (id : α → α)]
  infer_instance

instance isDiscreteMeasure_smul (μ : Measure α) [IsDiscreteMeasure μ] (c : ℝ≥0∞) :
    IsDiscreteMeasure (c • μ) := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  rw [← discreteMeasure_smul]
  infer_instance

instance isDiscreteMeasure_smul_nnreal (μ : Measure α) [IsDiscreteMeasure μ] (c : ℝ≥0) :
    IsDiscreteMeasure (c • μ) := by
  rw [ENNReal.smul_def]
  infer_instance

/-- A sum of discrete measures, over any index type, is discrete. -/
instance isDiscreteMeasure_sum (μ : ι → Measure α) [∀ i, IsDiscreteMeasure (μ i)] :
    IsDiscreteMeasure (sum μ) := by
  choose p hp using fun i ↦ IsDiscreteMeasure.exists_eq (μ i)
  rw [show μ = fun i ↦ discreteMeasure (p i) id from funext hp, sum_discreteMeasure]
  infer_instance

instance isDiscreteMeasure_add (μ ν : Measure α) [IsDiscreteMeasure μ] [IsDiscreteMeasure ν] :
    IsDiscreteMeasure (μ + ν) := by
  rw [← sum_cond]
  have : ∀ b : Bool, IsDiscreteMeasure (bif b then μ else ν) := by
    intro b; cases b <;> assumption
  infer_instance

instance isDiscreteMeasure_of_countable [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) : IsDiscreteMeasure μ :=
  ⟨⟨fun a ↦ μ {a}, (sum_smul_dirac μ).symm⟩⟩

/-- Additivity of a discrete measure holds for arbitrary, not only countable, disjoint unions of
measurable sets. -/
lemma IsDiscreteMeasure.measure_iUnion (μ : Measure α) [IsDiscreteMeasure μ] {s : ι → Set α}
    (hs : ∀ i, MeasurableSet (s i)) (hU : MeasurableSet (⋃ i, s i))
    (hd : Pairwise (Disjoint on s)) : μ (⋃ i, s i) = ∑' i, μ (s i) := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  exact discreteMeasure_iUnion _ _ hs hU hd

end Instances

section MeasurableSingletonClass

variable {μ ν : Measure α} [IsDiscreteMeasure μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

lemma IsDiscreteMeasure.eq_discreteMeasure (μ : Measure α) [IsDiscreteMeasure μ]
    [MeasurableSingletonClass (NullMeasurableSpace α μ)] :
    μ = discreteMeasure (fun a ↦ μ {a}) id := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  simp

lemma IsDiscreteMeasure.ext_iff [IsDiscreteMeasure ν]
    [MeasurableSingletonClass (NullMeasurableSpace α ν)] : μ = ν ↔ ∀ a, μ {a} = ν {a} := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [IsDiscreteMeasure.eq_discreteMeasure μ, IsDiscreteMeasure.eq_discreteMeasure ν]
  simp_rw [h]

lemma IsDiscreteMeasure.apply_eq_tsum₀ {s : Set α} (hs : NullMeasurableSet s μ) :
    μ s = ∑' a, s.indicator (fun a ↦ μ {a}) a := by
  rw [IsDiscreteMeasure.eq_discreteMeasure μ] at hs
  conv_lhs => rw [IsDiscreteMeasure.eq_discreteMeasure μ]
  exact discreteMeasure_id_apply₀ hs

lemma IsDiscreteMeasure.apply_eq_tsum {s : Set α} (hs : MeasurableSet s) :
    μ s = ∑' a, s.indicator (fun a ↦ μ {a}) a :=
  apply_eq_tsum₀ hs.nullMeasurableSet

lemma IsDiscreteMeasure.isProbabilityMeasure_iff : IsProbabilityMeasure μ ↔ ∑' a, μ {a} = 1 := by
  rw [MeasureTheory.isProbabilityMeasure_iff, IsDiscreteMeasure.apply_eq_tsum .univ]
  simp

end MeasurableSingletonClass

end MeasureTheory
