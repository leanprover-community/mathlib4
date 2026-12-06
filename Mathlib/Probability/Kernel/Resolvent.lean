/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Resolvent kernel

Given a kernel `κ : Kernel E E` and `q : ℝ≥0∞` we define the (unnormalized) resolvent
kernel by the formula:

`κ.resolvent q = ∑ n : ℕ, qⁿ • κⁿ`

It has several uses in the study of Markov chains and Markov kernels, for example:

* When `Kernel E E` is embedded into a space of linear operators on functions `E → α`, via
  `κ f x := ∫ y, f y ∂ κ x` the resolvent of `κ` is mapped to the resolvent in the
  operator theoretic sense (up to a change of parameter and rescaling).

* For `0 < q < 1`, `(1 - q) • κ.resolvent q` is the transition kernel of a Markov chain with
  transition kernel `κ` if instead its steps were sampled at a geometrically distributed time.

* When `q = 1` and `A : Set E`, `κ.resolvent q x A` is the expected occupation time of `A`
  for a Markov chain starting at `x` with transition kernel `κ`.

* For `q ≠ 0`, `κ` is `φ`-irreducible iff `φ ≪ κ.resolvent q x` for every `x`.

## Main definitions

* `ProbabilityTheory.Kernel.resolvent`: for a kernel `κ : Kernel E E` and `q : ℝ≥0∞`,
  the kernel `κ.resolvent q = ∑ n, qⁿ • κⁿ`.

## Implementation Details

Many textbooks on Markov chain theory (including the reference) define the resolvent
kernel by the normalized formula:

`(1 - q) • ∑ n, qⁿ • κⁿ`, for `0 < q < 1`,

but we use the unnormalized formula since it is more general (making sense for `q ≥ 1`) and many
uses do not require normalization, while when `q ∈ (0,1)` it is easy to normalize when necessary.

## References

* [Meyn, S.P. and Tweedie, R.L., *Markov Chains and Stochastic Stability*][meyntweedie1993]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {E : Type*} [MeasurableSpace E]

/-- `resolvent κ q` is the kernel defined by `∑ n, qⁿ • κⁿ`. -/
noncomputable def resolvent (κ : Kernel E E) (q : ℝ≥0∞) : Kernel E E :=
  Kernel.sum (fun n : ℕ ↦ q ^ n • κ ^ n)

variable (κ : Kernel E E) (q : ℝ≥0∞)

lemma resolvent_def :
    resolvent κ q = Kernel.sum (fun n : ℕ ↦ q ^ n • κ ^ n) := rfl

lemma resolvent_apply (x : E) :
    κ.resolvent q x = Measure.sum (fun n : ℕ ↦ q ^ n • (κ ^ n) x) := rfl

lemma resolvent_apply' (x : E) (s : Set E) :
    κ.resolvent q x s = ∑' n : ℕ, q ^ n * (κ ^ n) x s := by
  simp [resolvent_apply, Measure.sum_apply_of_countable]

@[simp]
lemma resolvent_apply_univ [IsMarkovKernel κ] (x : E) :
    κ.resolvent q x .univ = (1 - q)⁻¹ := by
  simp [resolvent_apply' _ _ _ .univ]

lemma lintegral_resolvent (x : E) (f : E → ℝ≥0∞) :
    ∫⁻ y, f y ∂κ.resolvent q x = ∑' n : ℕ, q ^ n * ∫⁻ y, f y ∂(κ ^ n) x := by
  simp [resolvent_apply]

@[simp]
lemma resolvent_zero : κ.resolvent 0 = Kernel.id := by
  ext x s hs
  simp [resolvent_apply' _ _ _ s, zero_pow_eq, one_eq_id]

@[simp]
lemma resolvent_id : (Kernel.id : Kernel E E).resolvent q = (1 - q)⁻¹ • Kernel.id := by
  simp [resolvent_def, ← one_eq_id, sum_smul, ENNReal.tsum_geometric]

lemma resolvent_mono {q r : ℝ≥0∞} (hqr : q ≤ r) : κ.resolvent q ≤ κ.resolvent r := by
  intro x
  refine Measure.le_iff'.mpr fun s ↦ ?_
  simp only [resolvent_apply' _ _ _ s]
  refine tsum_le_tsum fun n ↦ ?_
  gcongr

end ProbabilityTheory.Kernel
