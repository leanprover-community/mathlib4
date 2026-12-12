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

## Main statements

* `isDiscreteMeasure_sFinite_nullMeasurable_iff`: `[IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]` holds if and only if there is a countable
  set `C` of measurable points with `μ Cᶜ = 0`. Under these assumptions, every set is
  null measurable (`IsDiscreteMeasure.nullMeasurableSet`) and every function is a.e.-measurable
  (`IsDiscreteMeasure.aemeasurable`).
-/

@[expose] public section

open Function Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

open Measure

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
  rw [discreteMeasure_apply₀ hs.nullMeasurableSet]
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
  rw [eq_discreteMeasure_of_countable hC hCm hμ, discreteMeasure_def]
  infer_instance

lemma measurableSingletonClass_nullMeasurableSpace_of_countable :
    MeasurableSingletonClass (NullMeasurableSpace α μ) :=
  ⟨fun a ↦ nullMeasurableSet_of_countable hC hCm hμ {a}⟩

end Countable

/-! ### Discrete s-finite measures with null measurable points -/

section SFinite

variable {β : Type*} [MeasurableSpace β] (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

/-- A discrete, s-finite measure whose points of positive mass are measurable lives on countably
many measurable points. -/
lemma IsDiscreteMeasure.exists_countable :
    ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0 := by
  have hnm (a : α) : NullMeasurableSet ({a} : Set α) μ :=
    measurableSet_singleton (α := NullMeasurableSpace α μ) a
  set C := {a | 0 < μ {a}}
  have hC : C.Countable :=
    countable_meas_pos_of_disjoint_iUnion₀ (As := fun a : α ↦ ({a} : Set α)) hnm
      (fun a b hab ↦ (disjoint_singleton.2 hab).aedisjoint)
  have hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α) := fun c hc ↦
    (hnm c).measurableSet_singleton_of_measure_ne_zero (ne_of_gt hc)
  have hCmeas := measurableSet_of_countable_of_singleton hC hCm
  have hμ : μ Cᶜ = 0 := by simp [IsDiscreteMeasure.apply_eq_tsum hCmeas.compl, C, indicator_apply]
  exact ⟨C, hC, hCm, hμ⟩

lemma IsDiscreteMeasure.nullMeasurableSet (s : Set α) : NullMeasurableSet s μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  nullMeasurableSet_of_countable hC hCm hμ s

lemma IsDiscreteMeasure.aemeasurable (f : α → β) : AEMeasurable f μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  aemeasurable_of_countable hC hCm hμ f

end SFinite

lemma isDiscreteMeasure_sFinite_nullMeasurable_iff (μ : Measure α) :
    (IsDiscreteMeasure μ ∧ SFinite μ ∧ MeasurableSingletonClass (NullMeasurableSpace α μ)) ↔
      ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0 := by
  constructor
  · rintro ⟨_, _, _⟩
    exact IsDiscreteMeasure.exists_countable μ
  · rintro ⟨C, hC, hCm, hμ⟩
    exact ⟨isDiscreteMeasure_of_measure_compl_eq_zero hC hCm hμ, sFinite_of_countable hC hCm hμ,
      measurableSingletonClass_nullMeasurableSpace_of_countable hC hCm hμ⟩

end MeasureTheory
