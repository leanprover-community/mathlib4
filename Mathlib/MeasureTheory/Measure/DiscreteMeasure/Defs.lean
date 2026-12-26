/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.Count

/-!
# Discrete measures

A discrete measure is a sum of weighted Dirac measures. This file contains the definitions and
their closure properties.

## Main definitions

* `Measure.discrete p x`: the discrete measure $\sum_i p_i \delta_{x_i}$, giving weight
  `p i` to `x i` (if `x` is injective).
* `Measure.IsDiscrete μ`: predicate for a measure to be discrete.

## Main statements

* `Measure.discrete` and `Measure.IsDiscrete` are closed under `•` (`discrete_smul`,
  `isDiscrete_smul`), `+` (`discrete_add`, `isDiscrete_add`), `sum` and `tsum` (`discrete_tsum`,
  `sum_discrete`, `isDiscrete_sum`) and finite sums (`isDiscrete_finsetSum`).
* `isDiscrete_dirac`, `isDiscrete_count`, `isDiscrete_of_countable`: Dirac measures, the counting
  measure and all measures on countable spaces are discrete.
* `discrete_eq_discrete_id`: regrouping along the fibres of `x`, every `discrete p x` is of the
  form `discrete w id`; hence it is discrete (`isDiscrete_discrete`).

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
noncomputable def discrete (p : ι → ℝ≥0∞) (x : ι → α) : Measure α :=
  sum fun i ↦ p i • dirac (x i)

lemma discrete_def (p : ι → ℝ≥0∞) (x : ι → α) :
    discrete p x = sum fun i ↦ p i • dirac (x i) := rfl

lemma discrete_apply₀ {p : ι → ℝ≥0∞} {x : ι → α} {s : Set α}
    (hs : NullMeasurableSet s (discrete p x)) :
    discrete p x s = ∑' i, p i * dirac (x i) s := by
  simp [discrete_def, sum_apply₀ _ hs]

lemma discrete_apply [Countable ι] (p : ι → ℝ≥0∞) (x : ι → α) (s : Set α) :
    discrete p x s = ∑' i, p i * dirac (x i) s := by
  simp [discrete_def, sum_apply_of_countable]

lemma dirac_absolutelyContinuous_discrete {p : ι → ℝ≥0∞} (x : ι → α) {i : ι}
    (hi : p i ≠ 0) : dirac (x i) ≪ discrete p x :=
  absolutelyContinuous_sum_right i (absolutelyContinuous_smul hi)

/-- If a point `x i` with positive weight is null measurable for `discrete p x`, then it is
measurable. -/
lemma measurableSet_singleton_of_discrete₀ {p : ι → ℝ≥0∞} {x : ι → α} {i : ι}
    (hs : NullMeasurableSet {x i} (discrete p x)) (hi : p i ≠ 0) :
    MeasurableSet {x i} := by
  have h := hs.mono_ac (dirac_absolutelyContinuous_discrete x hi)
  exact h.measurableSet_of_measure_singleton_ne_zero (by simp)

/-- If points are null measurable for `discrete p x`, then every point `x i` with positive weight
is measurable. -/
lemma measurableSet_singleton_of_discrete {p : ι → ℝ≥0∞} (x : ι → α)
    [MeasurableSingletonClass (NullMeasurableSpace α (discrete p x))] {i : ι} (hi : p i ≠ 0) :
    MeasurableSet {x i} :=
  measurableSet_singleton_of_discrete₀ (nullMeasurableSet_singleton _) hi

@[simp]
lemma discrete_zero (x : ι → α) : discrete 0 x = 0 := by
  simp [discrete_def]

@[simp]
lemma discrete_single [DecidableEq ι] (i : ι) (c : ℝ≥0∞) (x : ι → α) :
    discrete (Pi.single i c) x = c • dirac (x i) := by
  ext s hs
  simp [discrete_def, hs, Pi.single_apply, apply_ite, ite_apply]

lemma dirac_eq_discrete (a : α) :
    dirac a = discrete (fun _ : Unit ↦ 1) fun _ ↦ a := by
  simp [discrete_def]

lemma discrete_smul {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R)
    (p : ι → ℝ≥0∞) (x : ι → α) : discrete (c • p) x = c • discrete p x := by
  ext s hs
  simp [discrete_def, hs, ENNReal.tsum_const_smul]

lemma discrete_add (p q : ι → ℝ≥0∞) (x : ι → α) :
    discrete (p + q) x = discrete p x + discrete q x := by
  ext s hs
  simp [discrete_apply₀ hs.nullMeasurableSet, add_mul, tsum_add]

lemma discrete_tsum (p : ι' → ι → ℝ≥0∞) (x : ι → α) :
    discrete (fun i ↦ ∑' j, p j i) x = sum fun j ↦ discrete (p j) x := by
  ext s hs
  simp [discrete_def, hs, ← ENNReal.tsum_mul_right, tsum_comm (ι := ι)]

/-- A sum of discrete measures, over any index type, is a discrete measure. -/
lemma sum_discrete (p : ι' → ι → ℝ≥0∞) (x : ι' → ι → α) :
    (sum fun j ↦ discrete (p j) (x j)) =
      discrete (fun k : ι' × ι ↦ p k.1 k.2) fun k ↦ x k.1 k.2 := by
  simp [discrete_def, sum_sum]

/-- Regrouping along the fibres of `x`: every `discrete p x` is of the form
`discrete w id`. -/
lemma discrete_eq_discrete_id (p : ι → ℝ≥0∞) (x : ι → α) :
    discrete p x = discrete (fun a ↦ ∑' i : x ⁻¹' {a}, p i) id := by
  ext s hs
  simp only [discrete_apply₀ hs.nullMeasurableSet, ← ENNReal.tsum_mul_right, id_eq]
  rw [← tsum_fiberwise]
  exact tsum_congr fun a ↦ tsum_congr fun i ↦ by rw [i.property]

/-- A measure is discrete if it is a sum of weighted Dirac measures. -/
protected class IsDiscrete (μ : Measure α) : Prop where
  exists_eq_discrete : ∃ p : α → ℝ≥0∞, μ = discrete p id

lemma exists_eq_discrete (μ : Measure α) [μ.IsDiscrete] :
    ∃ p : α → ℝ≥0∞, μ = discrete p id :=
  IsDiscrete.exists_eq_discrete

section Instances

/-! ### Examples -/

instance isDiscrete_discrete (p : ι → ℝ≥0∞) (x : ι → α) :
    (discrete p x).IsDiscrete :=
  ⟨⟨_, discrete_eq_discrete_id p x⟩⟩

instance isDiscrete_zero : (0 : Measure α).IsDiscrete := by
  rw [← discrete_zero (id : α → α)]
  infer_instance

instance isDiscrete_dirac (a : α) : (dirac a).IsDiscrete := by
  rw [dirac_eq_discrete]
  infer_instance

instance isDiscrete_count : (count : Measure α).IsDiscrete :=
  ⟨⟨1, by simp [count, discrete_def]⟩⟩

instance isDiscrete_of_countable [Countable α] (μ : Measure α) : μ.IsDiscrete := by
  obtain ⟨s, hs⟩ := μ.exists_sum_smul_dirac
  exact ⟨⟨_, hs.trans (discrete_eq_discrete_id _ _)⟩⟩

/-! ### Closure properties -/

instance isDiscrete_smul {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    (μ : Measure α) [μ.IsDiscrete] (c : R) : (c • μ).IsDiscrete := by
  obtain ⟨p, rfl⟩ := μ.exists_eq_discrete
  rw [← discrete_smul]
  infer_instance

instance isDiscrete_add (μ ν : Measure α) [μ.IsDiscrete] [ν.IsDiscrete] : (μ + ν).IsDiscrete := by
  obtain ⟨p, rfl⟩ := μ.exists_eq_discrete
  obtain ⟨q, rfl⟩ := ν.exists_eq_discrete
  rw [← discrete_add]
  infer_instance

/-- A sum of discrete measures, over any index type, is discrete. -/
instance isDiscrete_sum (μ : ι → Measure α) [∀ i, (μ i).IsDiscrete] : (sum μ).IsDiscrete := by
  choose p hp using fun i ↦ (μ i).exists_eq_discrete
  rw [show μ = fun i ↦ discrete (p i) id from funext hp, sum_discrete]
  infer_instance

/-- A finite sum of discrete measures is discrete. -/
instance isDiscrete_finsetSum (s : Finset ι) (μ : ι → Measure α) [∀ i, (μ i).IsDiscrete] :
    (∑ i ∈ s, μ i).IsDiscrete := by
  rw [← sum_coe_finset]
  infer_instance

end Instances

end Measure

end MeasureTheory
