/-
Copyright (c) 2025 Christopher Hoskin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Hoskin, Jireh Loreaux
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.IsCompatibleDual

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.Dual

/-!

# Bipolar Theorem

## Main statements

- `LinearMap.flip_polar_polar_of_range_flip`: The Bipolar Theorem: if the continuous linear
  functionals on `E` are exactly the maps `(B · y)`, then the bipolar of a nonempty set coincides
  with its closed absolutely convex hull.
- `LinearMap.IsCompatibleDual.flip_polar_polar`, `LinearMap.IsWeak.flip_polar_polar`,
  `StrongDual.topDualPairing_polar_polar`: special cases.

## References

* [Conway, *A course in functional analysis*][conway1990]

## Tags

bipolar, locally convex space
-/

public section

variable {𝕜 E F : Type*}

lemma Balanced.ofReal_norm_mem_iff [RCLike 𝕜] {s : Set 𝕜} (hs : Balanced 𝕜 s) {z : 𝕜} :
    (‖z‖ : 𝕜) ∈ s ↔ z ∈ s := by
  simpa using hs.smul_mem_iff (x := (1 : 𝕜)) (a := (‖z‖ : 𝕜)) (b := z) (by simp)

lemma Balanced.preimage_ofReal_norm [RCLike 𝕜] {s : Set 𝕜} (hs : Balanced 𝕜 s) :
    (fun z : 𝕜 ↦ (‖z‖ : 𝕜)) ⁻¹' s = s :=
  Set.ext fun _ ↦ hs.ofReal_norm_mem_iff

lemma Balanced.forall_ofReal_norm [RCLike 𝕜] {s : Set 𝕜} (hs : Balanced 𝕜 s)
    {P : 𝕜 → Prop} (h : ∀ z ∈ s, P z) : ∀ z ∈ s, P ‖z‖ :=
  fun _ hz ↦ h _ (hs.ofReal_norm_mem_iff.mpr hz)

namespace LinearMap

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [AddCommMonoid E] [AddCommMonoid F]
variable [Module 𝕜 E] [Module 𝕜 F]

/-- When `B` is left-separating, the closure of `∅` for `B.polar_gc` is `{0}`, whereas its closed
absolutely convex hull is `∅`. -/
lemma closureOperator_polar_gc_empty_of_separatingLeft (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (h : B.SeparatingLeft) : B.polar_gc.closureOperator (∅ : Set E) = {0} := by
  simp [B.flip.polar_univ (flip_separatingRight.mpr h)]

end NontriviallyNormedField

section RCLike

open scoped ComplexOrder

variable [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
variable (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)

section LocallyConvex

variable [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

/-- The **Bipolar Theorem**: let `E` be a locally convex space over `𝕜` and
`B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` a bilinear form such that the continuous linear functionals on `E` are
exactly the maps `(B · y)` for `y : F`. Then the bipolar of a nonempty set `s : Set E` is its
closed absolutely convex hull.

[Conway, *A course in functional analysis*, Chapter V. 1.8][conway1990] -/
theorem flip_polar_polar_of_range_flip (hB : range B.flip = range (topDualPairing 𝕜 E))
    {s : Set E} (hs : s.Nonempty) : B.flip.polar (B.polar s) = closedAbsConvexHull 𝕜 s := by
  have := hs.to_subtype
  refine subset_antisymm (fun x hx ↦ ?_) <| closedAbsConvexHull_min (subset_bipolar B s)
    (absConvex_polar _) <| LinearMap.isClosed_polar (fun y ↦ ?_) _
  · by_contra hx'
    obtain ⟨f, u, hfu, hux⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      (convex_RCLike_iff_convex_real.mp absConvex_convexClosedHull.2)
      isClosed_closedAbsConvexHull hx'
    have hu : 0 < u := by
      simpa using hfu 0 (absConvexHull_subset_closedAbsConvexHull zero_mem_absConvexHull)
    obtain ⟨y, hy⟩ : topDualPairing 𝕜 E f ∈ range B.flip := hB ▸ mem_range_self _ f
    have key (a : E) : ‖B a ((u : 𝕜)⁻¹ • y)‖ ≤ 1 ↔ ‖f a‖ ≤ u := by
      simpa [abs_of_pos hu, inv_mul_le_one₀ hu] using congr(‖(u : 𝕜)⁻¹ * $hy a‖ ≤ 1)
    have hfu' := (absConvex_convexClosedHull.1.image (f : E →ₗ[𝕜] 𝕜)).forall_ofReal_norm
      (P := (RCLike.re · < u)) (by simpa using hfu)
    have := hx _ fun a ha ↦ (key a).mpr <| by
      simpa using (hfu' _ ⟨a, subset_closedAbsConvexHull ha, rfl⟩).le
    rw [flip_apply, key] at this
    exact (hux.trans_le (RCLike.re_le_norm _)).not_ge this
  · obtain ⟨f, hf⟩ : B.flip y ∈ range (topDualPairing 𝕜 E) := hB ▸ mem_range_self _ y
    exact hf ▸ f.continuous

/-- The **Bipolar Theorem** for a compatible dual pair. -/
theorem IsCompatibleDual.flip_polar_polar [hB : B.IsCompatibleDual] {s : Set E}
    (hs : s.Nonempty) : B.flip.polar (B.polar s) = closedAbsConvexHull 𝕜 s :=
  flip_polar_polar_of_range_flip B hB.range_flip hs

end LocallyConvex

/-- The **Bipolar Theorem** for the weak topology induced by `B`. -/
theorem IsWeak.flip_polar_polar [TopologicalSpace E] [B.IsWeak] {s : Set E} (hs : s.Nonempty) :
    B.flip.polar (B.polar s) = closedAbsConvexHull 𝕜 s := by
  let : Module ℝ E := RestrictScalars.module ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have := IsWeak.isTopologicalAddGroup B
  have := IsWeak.continuousSMul B
  have := IsWeak.locallyConvexSpace B
  exact flip_polar_polar_of_range_flip B (IsWeak.range_flip B) hs

/-- This fails for `s = ∅`, see `LinearMap.closureOperator_polar_gc_empty_of_separatingLeft`. -/
lemma IsWeak.closureOperator_polar_gc [TopologicalSpace E] [B.IsWeak] {s : Set E}
    (hs : s.Nonempty) : B.polar_gc.closureOperator s = closedAbsConvexHull 𝕜 s := by
  simpa using IsWeak.flip_polar_polar B hs

end RCLike

end LinearMap

namespace StrongDual

open scoped ComplexOrder

variable (𝕜) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

/-- The **Bipolar Theorem** for the strong dual. -/
theorem topDualPairing_polar_polar {s : Set E} (hs : s.Nonempty) :
    (topDualPairing 𝕜 E).polar (polar 𝕜 s) = closedAbsConvexHull 𝕜 s :=
  LinearMap.IsCompatibleDual.flip_polar_polar (topDualPairing 𝕜 E).flip hs

end StrongDual
