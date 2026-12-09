/-
Copyright (c) 2026 Campbell Bradley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Campbell Bradley
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation

import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Supporting Hyperplane Theorem

This file formalizes the supporting hyperplane theorem.

The supporting hyperplane theorem states that, for a convex set `s ⊆ ℝⁿ` and
a point `x` in the boundary of `s`, there exists a **supporting hyperplane** of `s`:
a hyperplane passing through `x` such that `s` lies in one of the two closed half-spaces it bounds.

## Main results

- `Convex.exists_supporting_hyperplane`: the supporting hyperplane theorem,
  generalized to finite-dimensional real normed spaces.

## Implementation notes

We represent a hyperplane as a set `{z | f z = c}` for a continuous nonzero linear functional `f`
and a real number `c`. The two closed half-spaces it bounds are the sets `{z | f z ≤ c}`
and `{z | f z ≥ c}`. In `Convex.exists_supporting_hyperplane`, the supporting hyperplane is
`{z | f z = f x}`, and `s` lies in the half-space `{z | f z ≤ f x}`.

We have generalized the supporting hyperplane theorem to finite-dimensional real normed vector
spaces. The requirement that the space be finite-dimensional is necessary for the case in which
`s` has an empty interior.

## References

* <https://en.wikipedia.org/wiki/Supporting_hyperplane>

## Tags

convex set, supporting hyperplane, separation
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E} {x : E}

/-- Given a convex set `s` in `E` with an empty interior and a point `x ∈ closure s`, there exists
a continuous nonzero linear functional `f` such that `f x = f y` for all `y ∈ s`. -/
theorem Convex.exists_hyperplane_containing_of_interior_eq_empty
    [Nontrivial E] (hconv : Convex ℝ s) (hi : interior s = ∅) (hx : x ∈ closure s) :
    ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∀ y ∈ s, f x = f y := by
  obtain ⟨f, hf, hs⟩ := hconv.exists_vectorSpan_le_ker_of_interior_eq_empty hi
  let g := f.toContinuousLinearMap
  have hg := LinearMap.toContinuousLinearMap.map_ne_zero_iff.mpr hf
  refine ⟨g, hg, fun y hy ↦ ?_⟩
  have hsub : s ⊆ {z : E | g z = g y} := by
    intro z hz
    have := hs (vsub_mem_vectorSpan ℝ hz hy)
    rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
  have hclosed : IsClosed {z : E | g z = g y} :=
    isClosed_eq g.continuous continuous_const
  exact hclosed.closure_subset_iff.mpr hsub hx

/-- **Supporting hyperplane theorem**: Given a convex set `s` and a point `x ∈ frontier s`,
there exists a continuous nonzero linear functional `f` such that `f y ≤ f x` for all `y ∈ s`. -/
theorem Convex.exists_supporting_hyperplane (hconv : Convex ℝ s) (hx : x ∈ frontier s) :
    ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∀ y ∈ s, f y ≤ f x := by
  obtain he | hne := (interior s).eq_empty_or_nonempty
  · obtain _ | _ := subsingleton_or_nontrivial E
    · simp at hx
    · obtain ⟨f, hf, hs⟩ := hconv.exists_hyperplane_containing_of_interior_eq_empty he hx.1
      exact ⟨f, hf, fun y hy ↦ (hs y hy).ge⟩
  · exact geometric_hahn_banach_of_nonempty_interior_point hconv hx.2 hne
