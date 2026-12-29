/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.DiscreteMeasure.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Discrete measures on countably many measurable points

The most useful discrete measures (weighted sums of Dirac measures) are concentrated on at most
countably many points. For this, one typically has that `μ` is s-finite and that points are null
measurable for `μ`. We show here that `μ.IsDiscrete`, `SFinite μ` and
`MeasurableSingletonClass (NullMeasurableSpace α μ)` together are equivalent to the fact that `μ`
lives on countably many measurable points.

Under these conditions, every set is null measurable and every function is a.e.-measurable. Hence
no measurability assumptions on functions or kernels are needed, e.g. for `map`, `bind` or
integrals with respect to such a measure.

## Main statements

* `Measure.isDiscrete_sFinite_nullMeasurable_iff`: `[μ.IsDiscrete] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]` holds if and only if there is a countable
  set `C` of measurable points with `μ Cᶜ = 0`.
* `Measure.IsDiscrete.nullMeasurableSet`, `Measure.IsDiscrete.aemeasurable`: under these
  assumptions, every set is null measurable and every function is a.e.-measurable.
* `Measure.IsDiscrete.apply_eq_tsum`, `Measure.IsDiscrete.measure_iUnion_le`,
  `Measure.IsDiscrete.measure_iUnion`: hence the measure of any set is the sum of the masses of its
  points, and (sub-)additivity holds for arbitrary (disjoint) unions, without measurability
  assumptions.
* `Measure.isDiscrete_of_measure_compl_eq_zero`, `sFinite_of_countable`,
  `measurableSingletonClass_nullMeasurableSpace_of_countable`: conversely, a measure living on
  countably many measurable points satisfies the three conditions.
* `Measure.sFinite_discrete`: `discrete p x` is s-finite if the index type is countable.

## Implementation notes

We do not introduce a single class for measures living on countably many measurable points.
Instead, results assume the three instances `[μ.IsDiscrete] [SFinite μ]
[MeasurableSingletonClass (NullMeasurableSpace α μ)]`, which are inferred for the usual
constructions, and use `Measure.IsDiscrete.exists_countable` to obtain the countable set.
-/

@[expose] public section

open Function Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

open Measure

/-- A discrete measure with countably many atoms is s-finite. -/
instance Measure.sFinite_discrete {ι : Type*} [Countable ι] (p : ι → ℝ≥0∞) (x : ι → α) :
    SFinite (discrete p x) := by
  rw [discrete_def]
  infer_instance

/-! ### Measures living on countably many measurable points -/

section Countable

variable {β : Type*} [MeasurableSpace β] {μ : Measure α} {C : Set α}

variable (hC : C.Countable) (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α)) (hμ : μ Cᶜ = 0)
include hC hCm hμ

lemma aemeasurable_of_countable (f : α → β) : AEMeasurable f μ := by
  have : Countable C := hC.to_subtype
  have : MeasurableSingletonClass C := ⟨fun c ↦ by
    rw [← Subtype.val_injective.preimage_image {c}, image_singleton]
    exact (hCm c c.property).preimage measurable_subtypeVal⟩
  rw [← restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)]
  exact aemeasurable_restrict_of_measurable_subtype (hC.measurableSet_of_singleton hCm) .of_discrete

lemma nullMeasurableSet_of_countable (s : Set α) : NullMeasurableSet s μ := by
  have h1 : NullMeasurableSet (s ∩ C) μ :=
    ((hC.mono inter_subset_right).measurableSet_of_singleton
      fun c hc ↦ hCm c hc.2).nullMeasurableSet
  have h2 : NullMeasurableSet (s \ C) μ :=
    .of_null (measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ)
  simpa [inter_union_sdiff] using h1.union h2

lemma eq_discrete_of_countable :
    μ = discrete (fun c : C ↦ μ {(c : α)}) Subtype.val := by
  have : Countable C := hC.to_subtype
  conv_lhs => rw [← restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ), ← iUnion_of_singleton_coe C,
    restrict_iUnion (fun a b hab ↦ disjoint_singleton.2 (Subtype.coe_ne_coe.2 hab))
      fun c ↦ hCm c c.property]
  simp [discrete_def, restrict_singleton]

lemma Measure.isDiscrete_of_measure_compl_eq_zero : μ.IsDiscrete := by
  rw [eq_discrete_of_countable hC hCm hμ]
  infer_instance

lemma sFinite_of_countable : SFinite μ := by
  have : Countable C := hC.to_subtype
  rw [eq_discrete_of_countable hC hCm hμ]
  infer_instance

lemma measurableSingletonClass_nullMeasurableSpace_of_countable :
    MeasurableSingletonClass (NullMeasurableSpace α μ) :=
  ⟨fun a ↦ nullMeasurableSet_of_countable hC hCm hμ {a}⟩

end Countable

/-! ### Discrete s-finite measures with null measurable points -/

section SFinite

variable {β : Type*} [MeasurableSpace β] (μ : Measure α) [μ.IsDiscrete] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

/-- A discrete, s-finite measure with null measurable points lives on countably many measurable
points. -/
lemma Measure.IsDiscrete.exists_countable :
    ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0 := by
  have hnm (a : α) : NullMeasurableSet ({a} : Set α) μ :=
    measurableSet_singleton (α := NullMeasurableSpace α μ) a
  set C := {a | 0 < μ {a}}
  have hC : C.Countable :=
    countable_meas_pos_of_disjoint_iUnion₀ (As := fun a : α ↦ ({a} : Set α)) hnm
      (fun a b hab ↦ (disjoint_singleton.2 hab).aedisjoint)
  have hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α) := fun c hc ↦
    (hnm c).measurableSet_of_measure_singleton_ne_zero (by simpa using hc.ne')
  have hCmeas := hC.measurableSet_of_singleton hCm
  have hμ : μ Cᶜ = 0 := by
    simp [IsDiscrete.apply_eq_tsum₀ hCmeas.compl.nullMeasurableSet, C, indicator_apply]
  exact ⟨C, hC, hCm, hμ⟩

lemma Measure.IsDiscrete.nullMeasurableSet (s : Set α) : NullMeasurableSet s μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscrete.exists_countable μ
  nullMeasurableSet_of_countable hC hCm hμ s

lemma Measure.IsDiscrete.aemeasurable (f : α → β) : AEMeasurable f μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscrete.exists_countable μ
  aemeasurable_of_countable hC hCm hμ f

/-- The measure of any set is the sum of the masses of its points. -/
lemma Measure.IsDiscrete.apply_eq_tsum (s : Set α) :
    μ s = ∑' a, s.indicator (fun a ↦ μ {a}) a :=
  apply_eq_tsum₀ (IsDiscrete.nullMeasurableSet μ s)

/-- Subadditivity holds for arbitrary, not only countable, unions of arbitrary sets. -/
lemma Measure.IsDiscrete.measure_iUnion_le {ι : Type*} (s : ι → Set α) :
    μ (⋃ i, s i) ≤ ∑' i, μ (s i) :=
  IsDiscrete.measure_iUnion_le₀ (IsDiscrete.nullMeasurableSet μ _)

/-- Additivity holds for arbitrary, not only countable, disjoint unions of arbitrary sets. -/
lemma Measure.IsDiscrete.measure_iUnion {ι : Type*} {s : ι → Set α}
    (hd : Pairwise (Disjoint on s)) : μ (⋃ i, s i) = ∑' i, μ (s i) :=
  IsDiscrete.measure_iUnion₀ (fun _ ↦ IsDiscrete.nullMeasurableSet μ _)
    (IsDiscrete.nullMeasurableSet μ _) hd.aedisjoint

end SFinite

lemma Measure.isDiscrete_sFinite_nullMeasurable_iff (μ : Measure α) :
    (μ.IsDiscrete ∧ SFinite μ ∧ MeasurableSingletonClass (NullMeasurableSpace α μ)) ↔
      ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0 := by
  constructor
  · rintro ⟨_, _, _⟩
    exact IsDiscrete.exists_countable μ
  · rintro ⟨C, hC, hCm, hμ⟩
    exact ⟨isDiscrete_of_measure_compl_eq_zero hC hCm hμ, sFinite_of_countable hC hCm hμ,
      measurableSingletonClass_nullMeasurableSpace_of_countable hC hCm hμ⟩

end MeasureTheory
