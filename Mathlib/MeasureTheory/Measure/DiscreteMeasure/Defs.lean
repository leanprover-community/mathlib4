/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Discrete measures

A discrete measure is a sum of weighted Dirac measures. This file contains the definitions and
their closure properties.

## Main definitions

* `Measure.discreteMeasure p x`: the discrete measure $\sum_i p_i \delta_{x_i}$, giving weight
  `p i` to `x i` (if `x` is injective).
* `Measure.IsDiscrete μ`: predicate for a measure to be discrete.

## Main statements

* `discreteMeasure` and `Measure.IsDiscrete` are closed under `•`
  (`discreteMeasure_smul`, `isDiscrete_smul`), `+` (`discreteMeasure_add`,
  `isDiscrete_add`), `sum` and `tsum` (`discreteMeasure_tsum`, `sum_discreteMeasure`,
  `isDiscrete_sum`).
* `discreteMeasure_eq_discreteMeasure_id`: regrouping along the fibres of `x`, every
  `discreteMeasure p x` is of the form `discreteMeasure w id`; hence it is discrete
  (`isDiscrete_discreteMeasure`).

## Implementation notes

`Measure.IsDiscrete` neither implies `SFinite μ` nor `MeasurableSingletonClass`. Results that need
these properties assume them separately, typically as
`[SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]`. The condition
`MeasurableSingletonClass (NullMeasurableSpace α μ)` holds if `MeasurableSingletonClass α` does
(`NullMeasurableSet.instMeasurableSingletonClass`). It means that every point of positive mass is a
measurable set (`NullMeasurableSet.measurableSet_of_measure_singleton_ne_zero`).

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
  simp [discreteMeasure_def, sum_apply₀ _ hs]

lemma discreteMeasure_apply [Countable ι] (p : ι → ℝ≥0∞) (x : ι → α) (s : Set α) :
    discreteMeasure p x s = ∑' i, p i * dirac (x i) s := by
  simp [discreteMeasure_def, sum_apply_of_countable]

lemma dirac_absolutelyContinuous_discreteMeasure {p : ι → ℝ≥0∞} (x : ι → α) {i : ι}
    (hi : p i ≠ 0) : dirac (x i) ≪ discreteMeasure p x :=
  absolutelyContinuous_sum_right i (absolutelyContinuous_smul hi)

lemma measurableSet_singleton_of_discreteMeasure₀ {p : ι → ℝ≥0∞} {x : ι → α} {i : ι}
    (hs : NullMeasurableSet {x i} (discreteMeasure p x)) (hi : p i ≠ 0) :
    MeasurableSet {x i} := by
  have h := hs.mono_ac (dirac_absolutelyContinuous_discreteMeasure x hi)
  exact h.measurableSet_of_measure_singleton_ne_zero (by simp)

/-- If points are null measurable for `discreteMeasure p x`, then every point `x i` with positive
weight is measurable. -/
lemma measurableSet_singleton_of_discreteMeasure {p : ι → ℝ≥0∞} (x : ι → α)
    [MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure p x))] {i : ι}
    (hi : p i ≠ 0) : MeasurableSet {x i} :=
  measurableSet_singleton_of_discreteMeasure₀ (nullMeasurableSet_singleton _) hi

@[simp]
lemma discreteMeasure_zero (x : ι → α) : discreteMeasure 0 x = 0 := by
  simp [discreteMeasure_def]

@[simp]
lemma discreteMeasure_single [DecidableEq ι] (i : ι) (c : ℝ≥0∞) (x : ι → α) :
    discreteMeasure (Pi.single i c) x = c • dirac (x i) := by
  ext s hs
  simp [discreteMeasure_def, hs, Pi.single_apply, apply_ite, ite_apply]

lemma dirac_eq_discreteMeasure (a : α) :
    dirac a = discreteMeasure (fun _ : Unit ↦ 1) fun _ ↦ a := by
  simp [discreteMeasure_def]

lemma discreteMeasure_smul {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R)
    (p : ι → ℝ≥0∞) (x : ι → α) : discreteMeasure (c • p) x = c • discreteMeasure p x := by
  ext s hs
  simp [discreteMeasure_def, hs, ENNReal.tsum_const_smul]

lemma discreteMeasure_add (p q : ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure (p + q) x = discreteMeasure p x + discreteMeasure q x := by
  ext s hs
  simp [discreteMeasure_apply₀ hs.nullMeasurableSet, add_mul, tsum_add]

lemma discreteMeasure_tsum (p : ι' → ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure (fun i ↦ ∑' j, p j i) x = sum fun j ↦ discreteMeasure (p j) x := by
  ext s hs
  simp [discreteMeasure_def, hs, ← ENNReal.tsum_mul_right, tsum_comm (ι := ι)]

/-- A sum of discrete measures, over any index type, is a discrete measure. -/
lemma sum_discreteMeasure (p : ι' → ι → ℝ≥0∞) (x : ι' → ι → α) :
    (sum fun j ↦ discreteMeasure (p j) (x j)) =
      discreteMeasure (fun k : ι' × ι ↦ p k.1 k.2) fun k ↦ x k.1 k.2 := by
  simp [discreteMeasure_def, sum_sum]

/-- Regrouping along the fibres of `x`: every `discreteMeasure p x` is of the form
`discreteMeasure w id`. -/
lemma discreteMeasure_eq_discreteMeasure_id (p : ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure p x = discreteMeasure (fun a ↦ ∑' i : x ⁻¹' {a}, p i) id := by
  ext s hs
  simp only [discreteMeasure_apply₀ hs.nullMeasurableSet, ← ENNReal.tsum_mul_right, id_eq]
  rw [← tsum_fiberwise]
  exact tsum_congr fun a ↦ tsum_congr fun i ↦ by rw [i.property]

/-- A measure is discrete if it is a sum of weighted Dirac measures. -/
protected class IsDiscrete (μ : Measure α) : Prop where
  exists_eq_discreteMeasure : ∃ p : α → ℝ≥0∞, μ = discreteMeasure p id

section Instances

instance isDiscrete_discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) :
    (discreteMeasure p x).IsDiscrete :=
  ⟨⟨_, discreteMeasure_eq_discreteMeasure_id p x⟩⟩

lemma IsDiscrete.exists_eq (μ : Measure α) [μ.IsDiscrete] :
    ∃ p : α → ℝ≥0∞, μ = discreteMeasure p id :=
  IsDiscrete.exists_eq_discreteMeasure

instance isDiscrete_dirac (a : α) : (dirac a).IsDiscrete := by
  rw [dirac_eq_discreteMeasure]
  infer_instance

instance isDiscrete_zero : (0 : Measure α).IsDiscrete := by
  rw [← discreteMeasure_zero (id : α → α)]
  infer_instance

instance isDiscrete_smul {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    (μ : Measure α) [μ.IsDiscrete] (c : R) : (c • μ).IsDiscrete := by
  obtain ⟨p, rfl⟩ := IsDiscrete.exists_eq μ
  rw [← discreteMeasure_smul]
  infer_instance

/-- A sum of discrete measures, over any index type, is discrete. -/
instance isDiscrete_sum (μ : ι → Measure α) [∀ i, (μ i).IsDiscrete] : (sum μ).IsDiscrete := by
  choose p hp using fun i ↦ IsDiscrete.exists_eq (μ i)
  rw [show μ = fun i ↦ discreteMeasure (p i) id from funext hp, sum_discreteMeasure]
  infer_instance

instance isDiscrete_add (μ ν : Measure α) [μ.IsDiscrete] [ν.IsDiscrete] : (μ + ν).IsDiscrete := by
  obtain ⟨p, rfl⟩ := IsDiscrete.exists_eq μ
  obtain ⟨q, rfl⟩ := IsDiscrete.exists_eq ν
  rw [← discreteMeasure_add]
  infer_instance

instance isDiscrete_of_countable [Countable α] (μ : Measure α) : μ.IsDiscrete := by
  obtain ⟨s, hs⟩ := μ.exists_sum_smul_dirac
  exact ⟨⟨_, hs.trans (discreteMeasure_eq_discreteMeasure_id _ _)⟩⟩

end Instances

end Measure

end MeasureTheory
