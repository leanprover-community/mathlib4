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

open scoped ComplexConjugate in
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
  swap
  · obtain ⟨f, hf⟩ : B.flip y ∈ range (topDualPairing 𝕜 E) := hB ▸ mem_range_self _ y
    rw [← hf]
    exact f.continuous
  by_contra hx'
  obtain ⟨f, u, hfu, hux⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    (convex_RCLike_iff_convex_real.mp absConvex_convexClosedHull.2) isClosed_closedAbsConvexHull hx'
  have hu : 0 < u := by
    simpa using hfu 0 (absConvexHull_subset_closedAbsConvexHull zero_mem_absConvexHull)
  have hfu' (a : E) (ha : a ∈ closedAbsConvexHull 𝕜 s) : ‖f a‖ < u := by
    have hc : ‖(conj (f a) / ‖f a‖ : 𝕜)‖ ≤ 1 := by
      rw [norm_div, RCLike.norm_conj, norm_algebraMap', norm_norm]
      exact div_self_le_one _
    have := hfu _ (balanced_iff_smul_mem.mp absConvex_convexClosedHull.1 hc ha)
    rwa [map_smul, smul_eq_mul, mul_comm, ← mul_div_assoc, RCLike.mul_conj, sq,
      mul_self_div_self, RCLike.ofReal_re] at this
  obtain ⟨y, hy⟩ : topDualPairing 𝕜 E f ∈ range B.flip := hB ▸ mem_range_self _ f
  have key (a : E) : ‖B a ((u : 𝕜)⁻¹ • y)‖ = u⁻¹ * ‖f a‖ := by
    rw [map_smul, smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu]
    simpa using congr(u⁻¹ * ‖$hy a‖)
  have hy_mem : (u : 𝕜)⁻¹ • y ∈ B.polar s := fun a ha ↦ by
    rw [key, inv_mul_le_one₀ hu]
    exact (hfu' a (subset_closedAbsConvexHull ha)).le
  have := hx _ hy_mem
  rw [flip_apply, key, inv_mul_le_one₀ hu] at this
  exact (hux.trans_le (RCLike.re_le_norm _)).not_ge this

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
