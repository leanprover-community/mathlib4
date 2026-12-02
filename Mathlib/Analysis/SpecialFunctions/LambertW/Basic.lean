/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib.Analysis.SpecialFunctions.LambertW.Bijectivity

/-!
# The complex Lambert W function

This file defines the branches of the standard Lambert W function, i.e. the multivalued inverse of
`w ↦ w * exp w`, and proves `W_ k` is a bijection from `domain k` onto `range k`.

If `w = W_ k z`, then `z = w * cexp w`. We follow standard usage and say that `z` is in the z-plane
and `w` is in the w-plane.

The boundary of the range of the Lambert W function is described by
`{ w | w.arg + w.im = (2 * k ± 1) * π }`,
with the special case that, when `k = ±1`, the part of the negative real axis `(-∞, -1]`
is also part of the boundary.
So we define the range using a corrected version of
`{ w | w.arg + w.im ∈ Ioc ((2 * k - 1) * π) ((2 * k + 1) * π) }`.

## Main definitions

* `Complex.LambertW.domain k`: the domain of the `k`-th branch in the z-plane.
* `Complex.LambertW.range k`: the range of the `k`-th branch in the w-plane.
* `Complex.LambertW.index hw`: the unique index of the branch containing `w ≠ -1`.
* `Complex.lambertW k`: the `k`-th branch `W_ k` of the Lambert W function.

## Main results

* `Complex.LambertW.existsUnique_mem_range_mul_exp_eq`: every point in the domain of a branch has a
  unique preimage in its range.
* `Complex.LambertW.bijOn_mul_exp_range_domain`:
  `w ↦ w * cexp w` is a bijection from `range k` to `domain k`.
* `Complex.lambertW_mul_exp_of_mem_range`:
  `W_ k (w * cexp w) = w` for `w ∈ range k`.
* `Complex.lambertW_mul_exp_lambertW_of_mem_domain`:
  `W_ k z * cexp (W_ k z) = z` for `z ∈ domain k`.
* `Complex.eq_mul_exp_iff_exists_eq_lambertW`: `z = w * cexp w` if and only if `w = W_ k z` for
  some branch `k` with `z ∈ domain k`.
* `Complex.eq_index_of_mem_lambertW`: the branch index in the previous statement is
  unique whenever `w ≠ -1`.

## Notation

The following notation is localized in `ComplexLambertW`:

* `W_ k` is `Complex.lambertW k`.
* `W₀` is the principal branch `W_ 0`.
* `W₋₁` is `W_ (-1)`.

Use `open scoped ComplexLambertW` to use these.

## Implementation notes

To describe the range of the Lambert W function, `Set.Ioc` is not sufficient, since `w.arg + w.im`
takes the value `π` on the entire negative real axis. Therefore, we use a special-case definition
for the range.

To prove the bijectivity of `w ↦ w * exp w`, we first handle seven basic cases and then
combine them to obtain the cases `k = 0`, `k = -1`, and `k ≠ 0, -1`,
from which the general result follows.

The seven basic cases are:
* `w = 0` ↔ `z = 0`, the trivial case
* `w ∈ [-1, 0)` ↔ `z ∈ [-1 / e, 0)`, `W₀` on ℝ
* `w.arg + w.im = π ∧ w.im > 0`, where `z ∈ (-∞, -1 / e)`, the upper boundary of range of `W₀`
* `w ∈ (-∞, -1]` ↔ `z ∈ [-1 / e, 0)`, `W₋₁` on ℝ
* `w.arg + w.im = -π`, where `z ∈ (-∞, -1 / e)`, the lower boundary of range of `W₀`
* `w.arg + w.im = (2 * k + 1) * π ∧ k ≠ 0, -1` ↔ `z ∈ (-∞, 0)`, with `w` on the
  boundary of the range
* `w.arg + w.im ∈ Ioo ((2 * k - 1) * π) ((2 * k + 1) * π) ∧ w ≠ 0 ∧ k ≠ 0, -1` ↔
  `z ∈ Complex.slitPlane`, with `w` in the interior of range

For the last two cases, to prove the existence and uniqueness of `w`, we solve the polar equations.
We have `w * exp w = z` ↔ `w + log w = log z + k * (2 * π) * I`.
Let `w = ρ * exp (ϕ * I)`. Taking real and imaginary parts gives
`ρ * exp (ρ * cos ϕ) = ‖z‖` and `ϕ + ρ * sin ϕ = z.arg + k * (2 * π)`.
We therefore define the two auxiliary functions `solutionNormWAux` and `solutionNormZAux`
and prove that `solutionNormZAux` is strictly antitone with the limits needed for
the intermediate value theorem.

## References

* [R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
  function*][corless1996]
* <https://en.wikipedia.org/wiki/Lambert_W_function>
* <https://dlmf.nist.gov/4.13>

## TODO

+ Define the Lambert W function over ℝ
+ Prove some identities and some special values
+ Prove continuity, differentiability, analyticity
+ Prove asymptotic expansion and series expansion
+ Prove tree counting and combinatorics
+ Prove indefinite integral formulas

## Tags

Lambert W, inverse function, bijective
-/

public noncomputable section

namespace Complex

open Real Set Filter Topology LambertW

open scoped ComplexConjugate

variable {k : ℤ} {z w : ℂ}

/-- The index of the Lambert W branch containing `w`, i.e. the unique integer `k` s.t.
`w` lies in `Complex.LambertW.range k`.

The exceptional point `w = -1` is excluded because it lies in both `range 0` and
`range (-1)`, so the index would not be unique there. -/
def LambertW.index (hw : w ≠ -1) : ℤ :=
  existsUnique_mem_range_of_ne_neg_one hw |>.choose

@[simp]
theorem LambertW.mem_range_index (hw : w ≠ -1) : w ∈ range (index hw) :=
  existsUnique_mem_range_of_ne_neg_one hw |>.choose_spec.left

theorem LambertW.index_eq_iff (hw : w ≠ -1) : index hw = k ↔ w ∈ range k :=
  existsUnique_mem_range_of_ne_neg_one hw |>.choose_eq_iff

/-- The `k`-th branch `W_ k` of the standard Lambert W function, i.e. the inverse
of `w => w * exp w` on `Complex.LambertW.range k`.

For `k = 0`, the principal branch `W₀` is a total function on `ℂ`.
For `k ≠ 0`, `W_ k 0` is the junk value from `Function.invFunOn`.

The branch cut of `W₀` is `(-∞, -1 / e]`, while the branch cut for other branches is `(-∞, 0]`.
The boundary choice for the range of `W_ k` follows the standard
choice given by the rule of *counter-clockwise continuity*.
-/
@[pp_nodot, expose, wikidata Q429331, dlmf 4.13]
def lambertW (k : ℤ) : ℂ -> ℂ :=
  Function.invFunOn (fun w => w * cexp w) (LambertW.range k)

@[inherit_doc] scoped[ComplexLambertW] notation "W_ " => Complex.lambertW
recommended_spelling "lambertW" for "W_" in [lambertW, ComplexLambertW.«termW_»]

open scoped ComplexLambertW

/-- The principal branch `W₀` of the Lambert W function. -/
scoped[ComplexLambertW] notation "W₀" => W_ 0
recommended_spelling "lambertW_zero" for "W₀" in [ComplexLambertW.«termW₀»]

/-- Notation for the branch `W₋₁` of the Lambert W function. -/
scoped[ComplexLambertW] notation "W₋₁" => W_ (-1)
recommended_spelling "lambertW_neg_one" for "W₋₁" in [ComplexLambertW.«termW₋₁»]

theorem invOn_lambertW_mul_exp_range_domain :
    InvOn (W_ k) (fun w => w * cexp w) (LambertW.range k) (domain k) :=
  bijOn_mul_exp_range_domain.invOn_invFunOn

theorem invOn_mul_exp_lambertW_domain_range :
    InvOn (fun w => w * cexp w) (W_ k) (domain k) (LambertW.range k) :=
  invOn_lambertW_mul_exp_range_domain.symm

theorem bijOn_lambertW_domain_range :
    BijOn (W_ k) (domain k) (LambertW.range k) :=
  bijOn_mul_exp_range_domain.symm invOn_mul_exp_lambertW_domain_range

theorem lambertW_mem_range_of_mem_domain (hz : z ∈ domain k) : W_ k z ∈ range k :=
  bijOn_lambertW_domain_range.mapsTo hz

/-- `W_ k` is a left inverse of `w => w * exp w` on its range. -/
theorem lambertW_mul_exp_of_mem_range (hw : w ∈ range k) : W_ k (w * exp w) = w :=
  invOn_lambertW_mul_exp_range_domain.left hw

/-- `W_ k` is a right inverse of `w => w * exp w` on its domain. -/
theorem lambertW_mul_exp_lambertW_of_mem_domain (hz : z ∈ domain k) :
    W_ k z * cexp (W_ k z) = z :=
  invOn_mul_exp_lambertW_domain_range.left hz

/-- If `w ∈ range k` and `z = w * cexp w`, then `w = W_ k z`. In other words, on
`range k`, `W_ k z` is the unique inverse of `w ↦ w * cexp w`. -/
theorem eq_lambertW_of_eq_mul_exp (hw : w ∈ range k) (hz : z = w * cexp w) :
    w = W_ k z := by
  rw [hz, lambertW_mul_exp_of_mem_range hw]

@[simp]
theorem lambertW_zero_mul_exp_lambertW_zero : W₀ z * cexp (W₀ z) = z :=
  lambertW_mul_exp_lambertW_of_mem_domain trivial

theorem exists_eq_lambertW_of_eq_mul_exp (hw : z = w * cexp w) :
    ∃ k : ℤ, w = W_ k z ∧ z ∈ domain k := by
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ : w ∈ ⋃ k, LambertW.range k := eq_univ_iff_forall.mp iUnion_range w
  refine ⟨k, hw ▸ lambertW_mul_exp_of_mem_range hk |>.symm, ?_⟩
  by_cases hz : z = 0
  · simp_all
  by_cases hk : k = 0
  · simp [hk]
  · simpa [domain_of_ne_zero hk]

/-- For the equation `z = w * exp w`, holds if and only if
`w = W_ k z` for some `k` with `z ∈ domain k`. -/
theorem eq_mul_exp_iff_exists_eq_lambertW :
    z = w * cexp w ↔ ∃ k : ℤ, w = W_ k z ∧ z ∈ domain k := by
  refine ⟨exists_eq_lambertW_of_eq_mul_exp, fun ⟨k, hk, hz⟩ => ?_⟩
  rw [hk, lambertW_mul_exp_lambertW_of_mem_domain hz]

/-- If `z = w * cexp w` and `hw : w ≠ -1`, then `w` is the value of the Lambert W branch
indexed by `index hw` at `z`, and `z` lies in the domain of that branch. -/
theorem eq_lambertW_index_of_eq_mul_exp (hw : z = w * cexp w) (hw' : w ≠ -1) :
    w = W_ (index hw') z ∧ z ∈ domain (index hw') := by
  have hw'' : w ∈ range (index hw') := mem_range_index hw'
  constructor
  · rw [hw, lambertW_mul_exp_of_mem_range hw'']
  · by_cases hk₀ : index hw' = 0
    · simp [hk₀]
    · grind [mem_domain_of_ne_zero, ne_zero_of_mem_range, exp_ne_zero]

/-- If `hw : w ≠ -1`, `w = W_ k z`, and `z ∈ domain k`, then the branch index `k` equals
`index hw`. In other words, the branch index is uniquely determined by `w`. -/
theorem eq_index_of_mem_lambertW (hw : w ≠ -1) (hw' : w = W_ k z) (hz : z ∈ domain k) :
    k = index hw := by
  apply index_eq_iff hw |>.mpr ?_ |>.symm
  simpa only [hw'] using lambertW_mem_range_of_mem_domain hz

/-- The principal branch `W₀` takes the value `-1` at the branch point `-(cexp 1)⁻¹ = -1 / e`. -/
theorem lambertW_zero_neg_exp_one_inv : W₀ (-(cexp 1)⁻¹) = -1 := by
  rw [← neg_one_mul, ← exp_neg, lambertW_mul_exp_of_mem_range neg_one_mem_range_zero]

/-- The branch `W₋₁` takes the value `-1` at the branch point `-(cexp 1)⁻¹ = -1 / e`. -/
theorem lambertW_neg_one_neg_exp_one_inv : W₋₁ (-(cexp 1)⁻¹) = -1 := by
  rw [← neg_one_mul (cexp 1)⁻¹, ← exp_neg, lambertW_mul_exp_of_mem_range neg_one_mem_range_neg_one]

end Complex
