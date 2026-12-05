/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Discrete measures

A discrete measure is a countable or uncountable sum of weighted Dirac measures. We define
`Measure.discreteMeasure p x := sum fun i ↦ p i • dirac (x i)` for weights `p : ι → ℝ≥0∞` and
points `x : ι → α`, and the class `IsDiscreteMeasure μ`, stating that `μ = discreteMeasure p id`
for some `p : α → ℝ≥0∞`.

## Main definitions

* `Measure.discreteMeasure p x`: the measure `∑ i, p i • dirac (x i)`.
* `IsDiscreteMeasure μ`: `μ` is a sum of weighted Dirac measures.

## Main statements

* API for `discreteMeasure` without any assumption on `α`: `smul_discreteMeasure`,
  `discreteMeasure_add`, `discreteMeasure_tsum`, `sum_discreteMeasure`, `discreteMeasure_eq_id`,
  `join_discreteMeasure`, and the corresponding results for `discreteMeasure w id`.
* `discreteMeasure_iUnion`, `IsDiscreteMeasure.measure_iUnion`: additivity for arbitrary, not only
  countable, disjoint unions of measurable sets.
* `IsDiscreteMeasure` is closed under `dirac`, `0`, `•`, `+`, `sum` over any index type and `join`
  of discrete mixtures.
* If points are null measurable, i.e. `[MeasurableSingletonClass (NullMeasurableSpace α μ)]`
  (`SFinite μ` is not needed): `IsDiscreteMeasure.eq_discreteMeasure`, `IsDiscreteMeasure.ext_iff`,
  `IsDiscreteMeasure.apply_eq_tsum`, `IsDiscreteMeasure.lintegral_eq_tsum`,
  `IsDiscreteMeasure.isProbabilityMeasure_iff`.

## Implementation notes

`IsDiscreteMeasure` is unbundled: it does not imply `SFinite μ` (the counting measure on `ℝ` is a
sum of Dirac measures, but not s-finite), and it does not imply that points are measurable.
Results that need these properties assume them separately, typically as
`[SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]`.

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

variable {p q : ι → ℝ≥0∞} {x : ι → α}

lemma discreteMeasure_apply {s : Set α} (hs : MeasurableSet s) :
    discreteMeasure p x s = ∑' i, p i * dirac (x i) s := by
  simp [discreteMeasure, Measure.sum_apply _ hs]

lemma dirac_absolutelyContinuous_discreteMeasure {i : ι} (hi : p i ≠ 0) :
    dirac (x i) ≪ discreteMeasure p x := by
  intro s hs
  have h := Measure.le_iff'.1 (le_sum (fun i ↦ p i • dirac (x i)) i) s
  rw [← discreteMeasure, hs, nonpos_iff_eq_zero, smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hi

/-- A null-measurable singleton of positive mass is measurable. -/
lemma _root_.MeasureTheory.measurableSet_singleton_of_nullMeasurableSet {μ : Measure α} {a : α}
    (h : NullMeasurableSet ({a} : Set α) μ) (ha : μ {a} ≠ 0) : MeasurableSet ({a} : Set α) := by
  obtain ⟨t, hts, ht, hae⟩ := h.exists_measurable_subset_ae_eq
  rcases subset_singleton_iff_eq.1 hts with rfl | rfl
  · exact absurd ((measure_congr hae).symm.trans measure_empty) ha
  · exact ht

/-- If points are null measurable for `discreteMeasure p x`, then every point `x i` with positive
weight is measurable. -/
lemma measurableSet_singleton_of_discreteMeasure
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure p x))] {i : ι}
    (hi : p i ≠ 0) : MeasurableSet {x i} :=
  measurableSet_singleton_of_nullMeasurableSet
    (NullMeasurableSet.mono_ac
      (measurableSet_singleton (α := NullMeasurableSpace α (discreteMeasure p x)) (x i))
      (dirac_absolutelyContinuous_discreteMeasure hi))
    (by simp)

@[simp]
lemma discreteMeasure_zero : discreteMeasure (0 : ι → ℝ≥0∞) x = 0 := by
  simp [discreteMeasure]

lemma dirac_eq_discreteMeasure (a : α) :
    dirac a = discreteMeasure (fun _ : Unit ↦ 1) fun _ ↦ a := by
  simp [discreteMeasure]

lemma smul_discreteMeasure (c : ℝ≥0∞) : c • discreteMeasure p x = discreteMeasure (c • p) x := by
  ext s hs
  simp [discreteMeasure_apply hs, ← ENNReal.tsum_mul_left, mul_assoc]

lemma discreteMeasure_add :
    discreteMeasure p x + discreteMeasure q x = discreteMeasure (p + q) x := by
  ext s hs
  simp [discreteMeasure_apply hs, add_mul, tsum_add]

lemma discreteMeasure_tsum (p : ι' → ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure (fun i ↦ ∑' j, p j i) x = sum fun j ↦ discreteMeasure (p j) x := by
  ext s hs
  simp only [discreteMeasure_apply hs, Measure.sum_apply _ hs, ← ENNReal.tsum_mul_right]
  exact tsum_comm

/-- A sum of discrete measures, over any index type, is a discrete measure. -/
lemma sum_discreteMeasure (p : ι' → ι → ℝ≥0∞) (x : ι' → ι → α) :
    (sum fun j ↦ discreteMeasure (p j) (x j)) =
      discreteMeasure (fun k : ι' × ι ↦ p k.1 k.2) fun k ↦ x k.1 k.2 := by
  ext s hs
  simp only [discreteMeasure_apply hs, Measure.sum_apply _ hs]
  exact (tsum_prod (f := fun j i ↦ p j i * dirac (x j i) s)).symm

/-- Regrouping along the fibres of `x`: every `discreteMeasure p x` is of the form
`discreteMeasure w id`. -/
lemma discreteMeasure_eq_id (p : ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure p x = discreteMeasure (fun a ↦ ∑' i : {i // x i = a}, p i) id := by
  ext s hs
  rw [discreteMeasure_apply hs, discreteMeasure_apply hs,
    ← (Equiv.sigmaFiberEquiv x).tsum_eq, tsum_sigma']
  refine tsum_congr fun a ↦ ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun i ↦ ?_
  simp [i.property]

/-- Additivity of a discrete measure holds for arbitrary, not only countable, disjoint unions of
measurable sets. -/
lemma discreteMeasure_iUnion {s : ι' → Set α} (hs : ∀ j, MeasurableSet (s j))
    (hU : MeasurableSet (⋃ j, s j)) (hd : Pairwise (Disjoint on s)) :
    discreteMeasure p x (⋃ j, s j) = ∑' j, discreteMeasure p x (s j) := by
  simp_rw [discreteMeasure_apply hU, discreteMeasure_apply (hs _), dirac_apply' _ hU,
    dirac_apply' _ (hs _), indicator_iUnion_of_pairwise_disjoint s hd]
  rw [tsum_comm]
  exact tsum_congr fun i ↦ ENNReal.tsum_mul_left.symm

lemma discreteMeasure_univ_eq_tsum {s : ι' → Set α} (hs : ∀ j, MeasurableSet (s j))
    (hd : Pairwise (Disjoint on s)) (hU : ⋃ j, s j = univ) :
    discreteMeasure p x univ = ∑' j, discreteMeasure p x (s j) := by
  rw [← hU]
  exact discreteMeasure_iUnion hs (hU ▸ .univ) hd

/-- `join` of a discrete mixture of measures; no assumption is needed. -/
lemma join_discreteMeasure (p : ι → ℝ≥0∞) (ν : ι → Measure α) :
    join (discreteMeasure p ν) = sum fun i ↦ p i • ν i := by
  simp [discreteMeasure, join_sum, join_smul, join_dirac]

lemma lintegral_discreteMeasure
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure p x))] (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂discreteMeasure p x = ∑' i, p i * f (x i) := by
  rw [discreteMeasure, lintegral_sum_measure]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : p i = 0
  · simp [hi]
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac'' (measurableSet_singleton_of_discreteMeasure hi)]

/-! ### Weights indexed by the points themselves

`discreteMeasure w id` is the measure with weight `w a` at `a`. -/

section Id

variable {w : α → ℝ≥0∞} {s t u : Set α}

lemma discreteMeasure_apply_eq_tsum_indicator (hs : MeasurableSet s) :
    discreteMeasure p x s = ∑' i, p i * s.indicator 1 (x i) := by
  rw [discreteMeasure_apply hs]
  simp_rw [dirac_apply' _ hs]

lemma discreteMeasure_apply_univ : discreteMeasure p x univ = ∑' i, p i := by
  simp [discreteMeasure_apply .univ]

lemma discreteMeasure_id_apply (hs : MeasurableSet s) :
    discreteMeasure w id s = ∑' a, s.indicator w a := by
  rw [discreteMeasure_apply_eq_tsum_indicator hs]
  refine tsum_congr fun a ↦ ?_
  by_cases h : a ∈ s <;> simp [h]

lemma discreteMeasure_id_apply₀ (hs : NullMeasurableSet s (discreteMeasure w id)) :
    discreteMeasure w id s = ∑' a, s.indicator w a := by
  rw [discreteMeasure, sum_apply₀ _ hs]
  refine tsum_congr fun a ↦ ?_
  by_cases hw : w a = 0
  · rw [smul_apply, hw, zero_smul, indicator_apply_eq_zero.2 fun _ ↦ hw]
  rw [smul_apply, smul_eq_mul,
    dirac_apply₀ _ (hs.mono_ac (dirac_absolutelyContinuous_discreteMeasure (x := id) hw))]
  by_cases ha : a ∈ s <;> simp [ha]

@[simp]
lemma discreteMeasure_id_apply_singleton
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure w id))] (a : α) :
    discreteMeasure w id {a} = w a := by
  have h : NullMeasurableSet {a} (discreteMeasure w id) :=
    measurableSet_singleton (α := NullMeasurableSpace α (discreteMeasure w id)) a
  rw [discreteMeasure_id_apply₀ h, tsum_eq_single a fun b hb ↦ by simp [hb]]
  simp

lemma discreteMeasure_id_apply_eq_tsum_subtype (hs : MeasurableSet s) :
    discreteMeasure w id s = ∑' a : s, w a := by
  rw [discreteMeasure_id_apply hs, tsum_subtype]

lemma discreteMeasure_id_apply_eq_zero_iff (hs : MeasurableSet s) :
    discreteMeasure w id s = 0 ↔ Disjoint (support w) s := by
  rw [discreteMeasure_id_apply hs, tsum_eq_zero_iff]
  exact funext_iff.symm.trans indicator_eq_zero'

@[simp]
lemma discreteMeasure_id_apply_inter (hs : MeasurableSet s) (hu : MeasurableSet u)
    (h : support w ⊆ u) : discreteMeasure w id (s ∩ u) = discreteMeasure w id s := by
  rw [discreteMeasure_id_apply (hs.inter hu), discreteMeasure_id_apply hs]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : w a = 0
  · rw [indicator_apply_eq_zero.2 fun _ ↦ ha, indicator_apply_eq_zero.2 fun _ ↦ ha]
  · have hau : a ∈ u := h ha
    by_cases has : a ∈ s <;> simp [has, hau]

lemma discreteMeasure_id_apply_eq_of_inter_eq (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hu : MeasurableSet u) (h : support w ⊆ u) (hst : s ∩ u = t ∩ u) :
    discreteMeasure w id s = discreteMeasure w id t := by
  rw [← discreteMeasure_id_apply_inter hs hu h, ← discreteMeasure_id_apply_inter ht hu h, hst]

lemma discreteMeasure_id_mono (hs : MeasurableSet s) (hu : MeasurableSet u) (h : s ∩ u ⊆ t)
    (hw : support w ⊆ u) : discreteMeasure w id s ≤ discreteMeasure w id t := by
  rw [← discreteMeasure_id_apply_inter hs hu hw]
  exact measure_mono h

@[simp]
lemma restrict_discreteMeasure_id (hu : MeasurableSet u) (h : support w ⊆ u) :
    (discreteMeasure w id).restrict u = discreteMeasure w id := by
  ext s hs
  rw [restrict_apply hs, discreteMeasure_id_apply_inter hs hu h]

lemma discreteMeasure_id_apply_finset
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure w id))] (s : Finset α) :
    discreteMeasure w id s = ∑ a ∈ s, w a := by
  have h : NullMeasurableSet (s : Set α) (discreteMeasure w id) :=
    s.measurableSet (α := NullMeasurableSpace α (discreteMeasure w id))
  rw [discreteMeasure_id_apply₀ h, ← tsum_subtype, Finset.tsum_subtype']

@[simp]
lemma discreteMeasure_id_apply_fintype
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure w id))] [Fintype α]
    (s : Set α) : discreteMeasure w id s = ∑ a, s.indicator w a := by
  have h : NullMeasurableSet s (discreteMeasure w id) :=
    s.toFinite.measurableSet (α := NullMeasurableSpace α (discreteMeasure w id))
  rw [discreteMeasure_id_apply₀ h, tsum_fintype]

lemma discreteMeasure_id_injective [MeasurableSingletonClass α] :
    Injective fun w : α → ℝ≥0∞ ↦ discreteMeasure w id := fun w w' h ↦ funext fun a ↦ by
  simpa using congrArg (· {a}) h

@[simp]
lemma discreteMeasure_id_inj [MeasurableSingletonClass α] {w' : α → ℝ≥0∞} :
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
  ⟨⟨_, discreteMeasure_eq_id p x⟩⟩

lemma IsDiscreteMeasure.exists_eq (μ : Measure α) [IsDiscreteMeasure μ] :
    ∃ p : α → ℝ≥0∞, μ = discreteMeasure p id :=
  IsDiscreteMeasure.exists_eq_discreteMeasure

instance isDiscreteMeasure_dirac (a : α) : IsDiscreteMeasure (dirac a) := by
  rw [dirac_eq_discreteMeasure]
  infer_instance

instance isDiscreteMeasure_zero : IsDiscreteMeasure (0 : Measure α) := by
  rw [← discreteMeasure_zero (x := (id : α → α))]
  infer_instance

instance isDiscreteMeasure_smul (μ : Measure α) [IsDiscreteMeasure μ] (c : ℝ≥0∞) :
    IsDiscreteMeasure (c • μ) := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  rw [smul_discreteMeasure]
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

/-- `join` of a discrete mixture of discrete measures is discrete. -/
instance isDiscreteMeasure_join (p : ι → ℝ≥0∞) (ν : ι → Measure α)
    [∀ i, IsDiscreteMeasure (ν i)] : IsDiscreteMeasure (join (discreteMeasure p ν)) := by
  rw [join_discreteMeasure]
  infer_instance

/-- Additivity of a discrete measure holds for arbitrary, not only countable, disjoint unions of
measurable sets. -/
lemma IsDiscreteMeasure.measure_iUnion (μ : Measure α) [IsDiscreteMeasure μ] {s : ι → Set α}
    (hs : ∀ i, MeasurableSet (s i)) (hU : MeasurableSet (⋃ i, s i))
    (hd : Pairwise (Disjoint on s)) : μ (⋃ i, s i) = ∑' i, μ (s i) := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  exact discreteMeasure_iUnion hs hU hd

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

lemma IsDiscreteMeasure.lintegral_eq_tsum (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂μ = ∑' a, μ {a} * f a := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  rw [lintegral_discreteMeasure]
  simp

lemma IsDiscreteMeasure.isProbabilityMeasure_iff : IsProbabilityMeasure μ ↔ ∑' a, μ {a} = 1 := by
  rw [MeasureTheory.isProbabilityMeasure_iff, IsDiscreteMeasure.apply_eq_tsum .univ]
  simp

end MeasurableSingletonClass

end MeasureTheory
