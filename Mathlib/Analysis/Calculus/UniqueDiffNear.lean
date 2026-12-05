/-
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Unique differentiability near a point

In this file we define a predicate `UniqueDiffNear 𝕜 s x`
saying that differential within `s` is unique at `x` and at all points `y ∈ s` near `x`.
This assumption implies uniqueness of higher order derivatives within `s` at `x`.

Many lemmas about iterated derivatives within a set at a point
that are usually stated under the assumptions `UniqueDiffOn 𝕜 s` and `x ∈ s`
hold under the weaker assumption `UniqueDiffNear 𝕜 s x`.
The main tool to prove such lemmas is `UniqueDiffNear.exists_isOpen_uniqueDiffOn`
that reduces them to the case of a set with unique differentiability property.

In dimension one, if `s` fails this predicate at `x`,
then all iterated derivatives of order at least two of any function vanish,
see `iteratedDerivWithin_eq_zero_of_not_uniqueDiffNear`.
-/

public section

open Filter Function Set
open scoped Topology

variable {𝕜 E : Type*} [Semiring 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {s t : Set E} {x y : E}

variable (𝕜) in
/-- This predicate says that differential within `s` is unique at `x`
and at all points `y ∈ s` near `x`.

This assumption implies uniqueness of higher order derivatives within `s` at `x`. -/
@[mk_iff uniqueDiffNear_iff_eventually_insert]
structure UniqueDiffNear (s : Set E) (x : E) : Prop where of_eventually_insert ::
  eventually_insert : ∀ᶠ y in 𝓝[insert x s] x, UniqueDiffWithinAt 𝕜 s y

theorem uniqueDiffNear_iff_uniqueDiffWithinAt_and_eventually :
    UniqueDiffNear 𝕜 s x ↔
      UniqueDiffWithinAt 𝕜 s x ∧ ∀ᶠ y in 𝓝[s] x, UniqueDiffWithinAt 𝕜 s y := by
  simp [uniqueDiffNear_iff_eventually_insert]

theorem UniqueDiffNear.uniqueDiffWithinAt (h : UniqueDiffNear 𝕜 s x) :
    UniqueDiffWithinAt 𝕜 s x :=
  (uniqueDiffNear_iff_uniqueDiffWithinAt_and_eventually.mp h).1

theorem UniqueDiffNear.eventually_uniqueDiffWithinAt (h : UniqueDiffNear 𝕜 s x) :
    ∀ᶠ y in 𝓝[s] x, UniqueDiffWithinAt 𝕜 s y :=
  (uniqueDiffNear_iff_uniqueDiffWithinAt_and_eventually.mp h).2

theorem UniqueDiffNear.of_uniqueDiffWithinAt_of_eventually (h₁ : UniqueDiffWithinAt 𝕜 s x)
    (h₂ : ∀ᶠ y in 𝓝[s] x, UniqueDiffWithinAt 𝕜 s y) : UniqueDiffNear 𝕜 s x :=
  uniqueDiffNear_iff_uniqueDiffWithinAt_and_eventually.mpr ⟨h₁, h₂⟩

theorem UniqueDiffOn.uniqueDiffNear (h : UniqueDiffOn 𝕜 s) (hx : x ∈ s) :
    UniqueDiffNear 𝕜 s x :=
  .of_uniqueDiffWithinAt_of_eventually (h _ hx) <| eventually_mem_nhdsWithin.mono h

/-- If `s` has the unique differentiability property near `x` over a semiring `𝕜`,
then it has the same property over a larger semiring `𝕜'`. -/
theorem UniqueDiffNear.mono_field {𝕜' : Type*} [Semiring 𝕜'] [SMul 𝕜 𝕜'] [Module 𝕜' E]
    [IsScalarTower 𝕜 𝕜' E] (h : UniqueDiffNear 𝕜 s x) : UniqueDiffNear 𝕜' s x :=
  ⟨h.eventually_insert.mono fun _ hy ↦ hy.mono_field⟩

theorem eventually_insert_uniqueDiffNear :
    (∀ᶠ y in 𝓝[insert x s] x, UniqueDiffNear 𝕜 s y) ↔ UniqueDiffNear 𝕜 s x := by
  simp [uniqueDiffNear_iff_eventually_insert]

alias ⟨_, UniqueDiffNear.eventually_insert'⟩ := eventually_insert_uniqueDiffNear

theorem UniqueDiffNear.eventually (h : UniqueDiffNear 𝕜 s x) :
    ∀ᶠ y in 𝓝[s] x, UniqueDiffNear 𝕜 s y :=
  h.eventually_insert'.filter_mono <| by gcongr; apply subset_insert

protected theorem UniqueDiffNear.insert (h : UniqueDiffNear 𝕜 s x) :
    UniqueDiffNear 𝕜 (insert x s) x where
  eventually_insert := by
    rw [insert_idem]
    exact h.eventually_insert.mono fun y hy ↦ hy.mono (subset_insert _ _)

variable [ContinuousAdd E]

theorem UniqueDiffNear.exists_uniqueDiffOn_subset (h : UniqueDiffNear 𝕜 s x) (ht : t ∈ 𝓝[s] x) :
    ∃ u ∈ 𝓝[s] x, UniqueDiffOn 𝕜 (insert x u) ∧ u ⊆ t := by
  rcases mem_nhdsWithin.mp (inter_mem h.eventually_uniqueDiffWithinAt ht) with ⟨U, hUo, hxU, hU⟩
  rw [subset_inter_iff] at hU
  refine ⟨U ∩ s, mem_nhdsWithin.mpr ⟨U, hUo, hxU, Subset.rfl⟩, ?_, hU.2⟩
  rintro y (rfl | hy)
  · refine (h.uniqueDiffWithinAt.inter (hUo.mem_nhds hxU)).mono ?_
    grind
  · refine ((hU.1 hy).inter (hUo.mem_nhds hy.1)).mono ?_
    grind

/-- If `s` has the unique differentiability property near `x`,
then there exists an open set `U ∋ x` such that `insert x s ∩ U`
has the unique differentiability property at all its points.

This lemma can be used to deduce results about `UniqueDiffNear`
from the corresponding results about `UniqueDiffOn`. -/
theorem UniqueDiffNear.exists_isOpen_uniqueDiffOn (h : UniqueDiffNear 𝕜 s x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ UniqueDiffOn 𝕜 (insert x s ∩ U) := by
  rcases mem_nhdsWithin.mp h.eventually_insert with ⟨U, hUo, hxU, hU⟩
  refine ⟨U, hUo, hxU, fun y hy ↦ ?_⟩
  refine ((hU ⟨hy.2, hy.1⟩).inter (hUo.mem_nhds hy.2)).mono ?_
  gcongr
  apply subset_insert

/-- If `s` has the unique differentiability property near `x`,
then there exists a set `t ⊆ insert x s` such that `x ∈ t`, `t` coincides with `s`
in a punctured neighborhood of `x`, and `t` has the unique differentiability property
at all its points.

This lemma can be used to deduce results about `UniqueDiffNear`
from the corresponding results about `UniqueDiffOn`. -/
theorem UniqueDiffNear.exists_eventuallyEq_uniqueDiffOn (h : UniqueDiffNear 𝕜 s x) :
    ∃ t ⊆ insert x s, x ∈ t ∧ t =ᶠ[𝓝[≠] x] s ∧ UniqueDiffOn 𝕜 t := by
  rcases h.exists_isOpen_uniqueDiffOn with ⟨U, hUo, hxU, hU⟩
  refine ⟨insert x s ∩ U, inter_subset_left, ⟨mem_insert _ _, hxU⟩, ?_, hU⟩
  filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hxU), self_mem_nhdsWithin] with y hyU hyx
  simp_all [mem_compl_singleton_iff.mp hyx]

section DivisionSemiring

variable {𝕜 E : Type*} [DivisionSemiring 𝕜] [TopologicalSpace 𝕜] [(𝓝[≠] (0 : 𝕜)).NeBot]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] {s : Set E} {x : E}

@[simp]
protected theorem UniqueDiffNear.univ : UniqueDiffNear 𝕜 univ x := by
  simp [uniqueDiffNear_iff_eventually_insert]

theorem IsOpen.uniqueDiffNear [ContinuousAdd E] (hs : IsOpen s) (hx : x ∈ s) :
    UniqueDiffNear 𝕜 s x :=
  hs.uniqueDiffOn.uniqueDiffNear hx

end DivisionSemiring
