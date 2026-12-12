/-
Copyright (c) 2024 Josha Dekker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josha Dekker, Etienne Marion
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Geometric distributions

We define the geometric distributions over natural numbers. For `0 < p ≤ 1`, `geometricMeasure p`
is the measure which to `{n}` associates `(1 - p) ^ n * p`.

As the parameter `p` needs to lie between `0` and `1`, we define `geometricMeasure p` with
`p : unitInterval`.

Imagine a certain experiment which has success probability `p`. If you repeat this experiment
infinitely many times and independently, the number of failures before the first success
follows a geometric distribution with parameter `p`.

## Main definition

* `geometricMeasure p`: a geometric measure on `ℕ`,
  parametrized by its success probability `p`.

## Implementation notes

To avoid having to carry around a hypothesis `p ≠ 0`, we define
`geometricMeasure 0 := Measure.dirac 0`. That way `IsProbabilityMeasure (geometricMeasure p)`
can be automatically inferred.

## Tags

geometric distribution
-/

@[expose] public section

open scoped ENNReal NNReal

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {p : unitInterval}

/-- The geometric measure with success probability `p` as a measure over `ℕ`. -/
noncomputable def geometricMeasure (p : unitInterval) : Measure ℕ := if p ≠ 0
  then
    Measure.sum (fun n ↦ ENNReal.ofReal ((1 - p) ^ n * p) • .dirac n)
  else
    .dirac 0

lemma geometricMeasure_eq (hp : p ≠ 0) :
    geometricMeasure p =
      Measure.sum (fun n ↦ ENNReal.ofReal ((1 - p) ^ n * p) • .dirac n) :=
  ite_eq_left hp

/-- The `positivity` tactic does not work for this goal. Use this lemma to rewrite
`(ENNReal.ofReal ((1 - p) ^ n * p)).toReal = (1 - p) ^ n * p`. -/
lemma geometricMeasure_nonneg (p : unitInterval) n :
    0 ≤ (1 - p : ℝ) ^ n * p := mul_nonneg (pow_nonneg (by grind) n) p.property.1

lemma geometricMeasure_pos (h1 : p ≠ 0) (h2 : p ≠ 1) n :
    0 < (1 - p : ℝ) ^ n * p := mul_pos (pow_pos (by grind) n) (by grind)

lemma geometricMeasure_singleton (hp : p ≠ 0) n :
    geometricMeasure p {n} = ENNReal.ofReal ((1 - p) ^ n * p) := by
  rw [geometricMeasure_eq hp, Measure.sum_smul_dirac_singleton]

lemma geometricMeasure_real_singleton (hp : p ≠ 0) n :
    (geometricMeasure p).real {n} = (1 - p) ^ n * p := by
  rw [measureReal_def, geometricMeasure_singleton hp,
    ENNReal.toReal_ofReal (geometricMeasure_nonneg p n)]

lemma geometricMeasure_real_singleton_pos (h1 : p ≠ 0) (h2 : p ≠ 1) n :
    0 < (geometricMeasure p).real {n} := by
  rw [geometricMeasure_real_singleton h1]
  exact geometricMeasure_pos h1 h2 n

lemma hasSum_one_geometricMeasure (hp : p ≠ 0) :
    HasSum (fun n ↦ (1 - p : ℝ) ^ n * p) 1 := by
  convert (hasSum_geometric_of_lt_one (r := 1 - p) (by grind) (by grind)).mul_right (p : ℝ)
  grind

instance isProbabilityMeasure_geometricMeasure :
    IsProbabilityMeasure (geometricMeasure p) := by
  rw [geometricMeasure]
  split_ifs with h
  · exact (hasSum_one_geometricMeasure h).isProbabilityMeasure_sum_dirac
      (geometricMeasure_nonneg p)
  · infer_instance

/-- Head mass of the geometric distribution: `Iio m` has probability `1 - (1 - p) ^ m`. -/
lemma geometricMeasure_Iio (hp : p ≠ 0) (m : ℕ) :
    geometricMeasure p (Iio m) = ENNReal.ofReal (1 - (1 - p) ^ m) := by
  have hset : (Iio m : Set ℕ) = ⋃ k ∈ Finset.range m, {k} := by
    ext n
    simp
  rw [hset,
    measure_biUnion_finset (fun i _ j _ hij ↦ disjoint_singleton.mpr hij) fun _ _ ↦ .of_discrete,
    Finset.sum_congr rfl fun n _ ↦ geometricMeasure_singleton hp n,
    ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ geometricMeasure_nonneg p n, ← Finset.sum_mul]
  congr 1
  linear_combination (-1 : ℝ) * geom_sum_mul (1 - (p : ℝ)) m

/-- Tail mass of the geometric distribution: `Ici m` has probability `(1 - p) ^ m`. -/
lemma geometricMeasure_Ici (hp : p ≠ 0) (m : ℕ) :
    geometricMeasure p (Ici m) = ENNReal.ofReal ((1 - p) ^ m) := by
  have hle : (1 - p : ℝ) ^ m ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self _ p.2.1)
  rw [← compl_Iio, measure_compl .of_discrete (measure_ne_top _ _), measure_univ,
    geometricMeasure_Iio hp, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hle)]
  congr 1
  ring

section Integral

variable {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}

lemma integrable_geometricMeasure_iff (hp : p ≠ 0) :
    Integrable f (geometricMeasure p) ↔ Summable (fun n ↦ (1 - p : ℝ) ^ n * p * ‖f n‖) := by
  rw [geometricMeasure_eq hp, integrable_sum_dirac_iff (by simp)]
  congrm Summable (fun n ↦ ?_ * _)
  rw [ENNReal.toReal_ofReal (geometricMeasure_nonneg p n)]

variable [NormedSpace ℝ E]

lemma hasSum_integral_geometricMeasure [CompleteSpace E]
    (hp : p ≠ 0) (hf : Integrable f (geometricMeasure p)) :
    HasSum (fun n ↦ ((1 - p : ℝ) ^ n * p) • f n) (∫ n, f n ∂geometricMeasure p) := by
  have : (fun n ↦ ((1 - p : ℝ) ^ n * p) • f n) =
      fun n ↦ (ENNReal.ofReal ((1 - p) ^ n * p)).toReal • f n := by
    ext n; rw [ENNReal.toReal_ofReal (geometricMeasure_nonneg p n)]
  rw [this, geometricMeasure_eq hp]
  apply hasSum_integral_sum_dirac (by simp)
  convert! (integrable_geometricMeasure_iff hp).1 hf with n
  rw [ENNReal.toReal_ofReal (geometricMeasure_nonneg p n)]

/--
If a function is integrable with respect to `geometricMeasure p`, then its integral
against this measure is given by its sum weighted by `(1 - p) ^ n * p`.

See `integral_geometricMeasure` for a version where the codomain is finite-dimensional
and does not require the integrability hypothesis.
-/
lemma integral_geometricMeasure' [CompleteSpace E] (hp : p ≠ 0)
    (hf : Integrable f (geometricMeasure p)) :
    ∫ n, f n ∂geometricMeasure p = ∑' n : ℕ, ((1 - p : ℝ) ^ n * p) • f n :=
  (hasSum_integral_geometricMeasure hp hf).tsum_eq.symm

/--
The integral of a function taking values in a finite-dimensional space
against `geometricMeasure p` is given by its sum weighted by `(1 - p) ^ n * p`. This version
does not require integrability, as the integral exists if and only if the sum exists, and otherwise
they are both defined to be zero.

See `integral_geometricMeasure'` with a general codomain which assumes integrability.
-/
lemma integral_geometricMeasure [FiniteDimensional ℝ E] (hp : p ≠ 0) (f : ℕ → E) :
    ∫ n, f n ∂geometricMeasure p = ∑' n : ℕ, ((1 - p : ℝ) ^ n * p) • f n := by
  rw [geometricMeasure_eq hp, integral_sum_dirac (by simp)]
  congr with n
  rw [ENNReal.toReal_ofReal (geometricMeasure_nonneg p n)]

end Integral

end ProbabilityTheory
