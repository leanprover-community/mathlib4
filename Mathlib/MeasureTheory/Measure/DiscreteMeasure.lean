/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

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
  `isDiscreteMeasure_sum`) and `join` (`join_discreteMeasure`, `isDiscreteMeasure_join`).
* `discreteMeasure_iUnion`, `IsDiscreteMeasure.measure_iUnion`: additivity for arbitrary, not only
  countable, disjoint unions of measurable sets.
* `IsDiscreteMeasure.isProbabilityMeasure_iff`: characterisation of probability measures among
  discrete measures, assuming `[MeasurableSingletonClass (NullMeasurableSpace α μ)]`.
* `isDiscreteMeasure_sFinite_nullMeasurable_iff`: `[IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]` holds if and only if there is a countable
  set `C` of measurable points with `μ Cᶜ = 0`. Under these assumptions, every set is
  null measurable (`IsDiscreteMeasure.nullMeasurableSet`) and every function is a.e.-measurable
  (`IsDiscreteMeasure.aemeasurable`).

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

variable {p q : ι → ℝ≥0∞} {x : ι → α}

lemma discreteMeasure_apply {s : Set α} (hs : MeasurableSet s) :
    discreteMeasure p x s = ∑' i, p i * dirac (x i) s := by
  simp [discreteMeasure, Measure.sum_apply _ hs]

lemma smul_dirac_le_discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) (i : ι) :
    p i • dirac (x i) ≤ discreteMeasure p x :=
  le_sum (fun i ↦ p i • dirac (x i)) i

/-- The weight of a point is at most the mass of the point. -/
lemma le_discreteMeasure_apply_singleton (i : ι) : p i ≤ discreteMeasure p x {x i} := by
  simpa using Measure.le_iff'.1 (smul_dirac_le_discreteMeasure p x i) {x i}

lemma dirac_absolutelyContinuous_discreteMeasure {i : ι} (hi : p i ≠ 0) :
    dirac (x i) ≪ discreteMeasure p x := by
  intro s hs
  have h := Measure.le_iff'.1 (smul_dirac_le_discreteMeasure p x i) s
  rw [hs, nonpos_iff_eq_zero, smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hi

/-- If points are null measurable for `discreteMeasure p x`, then every point `x i` with positive
weight is measurable. -/
lemma measurableSet_singleton_of_discreteMeasure
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure p x))] {i : ι}
    (hi : p i ≠ 0) : MeasurableSet {x i} :=
  NullMeasurableSet.measurableSet_singleton_of_measure_ne_zero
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

lemma discreteMeasure_smul (c : ℝ≥0∞) : discreteMeasure (c • p) x = c • discreteMeasure p x := by
  ext s hs
  simp [discreteMeasure_apply hs, ← ENNReal.tsum_mul_left, mul_assoc]

lemma discreteMeasure_add :
    discreteMeasure (p + q) x = discreteMeasure p x + discreteMeasure q x := by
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

/-! ### Measures living on countably many measurable points -/

section Countable

variable {β : Type*} [MeasurableSpace β] {μ : Measure α} {C : Set α}

lemma measurableSet_of_countable_of_singleton (hC : C.Countable)
    (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α)) : MeasurableSet C := by
  rw [← biUnion_of_singleton C]
  exact .biUnion hC hCm

variable (hC : C.Countable) (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α)) (hμ : μ Cᶜ = 0)
include hC hCm hμ

lemma aemeasurable_of_countable (f : α → β) : AEMeasurable f μ := by
  have : Countable C := hC.to_subtype
  have : MeasurableSingletonClass C := ⟨fun c ↦ by
    have := (hCm c c.property).preimage (measurable_subtypeVal (p := (· ∈ C)))
    convert this using 1
    ext x
    simp [Subtype.ext_iff]⟩
  rw [← restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)]
  exact aemeasurable_restrict_of_measurable_subtype
    (measurableSet_of_countable_of_singleton hC hCm) .of_discrete

lemma nullMeasurableSet_of_countable (s : Set α) : NullMeasurableSet s μ := by
  have h1 : NullMeasurableSet (s ∩ C) μ :=
    (measurableSet_of_countable_of_singleton (hC.mono inter_subset_right)
      fun c hc ↦ hCm c hc.2).nullMeasurableSet
  have h2 : NullMeasurableSet (s \ C) μ :=
    .of_null (measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ)
  simpa [inter_union_sdiff] using h1.union h2

lemma eq_discreteMeasure_of_countable :
    μ = discreteMeasure (fun c : C ↦ μ {(c : α)}) Subtype.val := by
  ext s hs
  have hdiff : μ (s \ C) = 0 := measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ
  rw [discreteMeasure_apply hs]
  calc μ s = μ (s ∩ C) := by
        rw [← measure_inter_add_sdiff s (measurableSet_of_countable_of_singleton hC hCm), hdiff,
          add_zero]
    _ = ∑' x : ↑(s ∩ C), μ {(x : α)} :=
        (tsum_measure_preimage_singleton (f := id) (hC.mono inter_subset_right)
          (fun y hy ↦ hCm y hy.2)).symm
    _ = ∑' a, (s ∩ C).indicator (fun a ↦ μ {a}) a := tsum_subtype (s ∩ C) (fun a ↦ μ {a})
    _ = ∑' c : C, s.indicator (fun a ↦ μ {a}) c := by
        rw [tsum_subtype C, indicator_indicator, inter_comm]
    _ = _ := tsum_congr fun c ↦ by by_cases h : (c : α) ∈ s <;> simp [h, dirac_apply' _ hs]

lemma isDiscreteMeasure_of_measure_compl_eq_zero : IsDiscreteMeasure μ := by
  rw [eq_discreteMeasure_of_countable hC hCm hμ]
  infer_instance

lemma sFinite_of_countable : SFinite μ := by
  have : Countable C := hC.to_subtype
  rw [eq_discreteMeasure_of_countable hC hCm hμ, discreteMeasure]
  infer_instance

lemma measurableSingletonClass_nullMeasurableSpace_of_countable :
    MeasurableSingletonClass (NullMeasurableSpace α μ) :=
  ⟨fun a ↦ nullMeasurableSet_of_countable hC hCm hμ {a}⟩

end Countable

/-! ### Consequences of the three instances -/

section Three

variable {β : Type*} [MeasurableSpace β] (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

/-- A discrete, s-finite measure whose points of positive mass are measurable lives on countably
many measurable points. -/
lemma IsDiscreteMeasure.exists_countable :
    ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0 := by
  obtain ⟨p, hp⟩ := IsDiscreteMeasure.exists_eq μ
  have hnm (a : α) : NullMeasurableSet ({a} : Set α) μ :=
    measurableSet_singleton (α := NullMeasurableSpace α μ) a
  set C := {a | 0 < μ {a}}
  have hC : C.Countable :=
    countable_meas_pos_of_disjoint_iUnion₀ (As := fun a : α ↦ ({a} : Set α)) hnm
      (fun a b hab ↦ (disjoint_singleton.2 hab).aedisjoint)
  have hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α) := fun c hc ↦
    (hnm c).measurableSet_singleton_of_measure_ne_zero (ne_of_gt hc)
  have hCmeas := measurableSet_of_countable_of_singleton hC hCm
  refine ⟨C, hC, hCm, ?_⟩
  have hle (a : α) : p a ≤ μ {a} := hp ▸ le_discreteMeasure_apply_singleton (x := id) a
  rw [hp, discreteMeasure_apply hCmeas.compl, tsum_eq_zero_iff]
  intro a
  by_cases ha : a ∈ C
  · rw [dirac_apply' _ hCmeas.compl, indicator_of_notMem (show id a ∉ Cᶜ from fun h ↦ h ha),
      mul_zero]
  · have h0 : μ {a} = 0 := by simpa [C, pos_iff_ne_zero] using ha
    have : p a = 0 := le_antisymm ((hle a).trans h0.le) zero_le
    simp [this]

lemma IsDiscreteMeasure.nullMeasurableSet (s : Set α) : NullMeasurableSet s μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  nullMeasurableSet_of_countable hC hCm hμ s

lemma IsDiscreteMeasure.aemeasurable (f : α → β) : AEMeasurable f μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  aemeasurable_of_countable hC hCm hμ f

end Three

lemma isDiscreteMeasure_sFinite_nullMeasurable_iff (μ : Measure α) :
    (IsDiscreteMeasure μ ∧ SFinite μ ∧ MeasurableSingletonClass (NullMeasurableSpace α μ)) ↔
      ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0 := by
  refine ⟨fun ⟨_, _, _⟩ ↦ IsDiscreteMeasure.exists_countable μ, fun ⟨C, hC, hCm, hμ⟩ ↦
    ⟨isDiscreteMeasure_of_measure_compl_eq_zero hC hCm hμ, sFinite_of_countable hC hCm hμ,
      measurableSingletonClass_nullMeasurableSpace_of_countable hC hCm hμ⟩⟩


end MeasureTheory
