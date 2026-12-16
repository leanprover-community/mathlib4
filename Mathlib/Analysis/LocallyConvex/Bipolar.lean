/-
Copyright (c) 2025 Christopher Hoskin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Hoskin, Jireh Loreaux
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Normed.Module.Dual

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Bipolar Theorem

## Main statements

- `LinearMap.flip_polar_polar`: The Bipolar Theorem: let `E` be a locally convex space over `𝕜` and
  `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` a compatible dual system, i.e., the continuous linear functionals on `E`
  are exactly the maps `(B · y)` for `y : F`. Then the bipolar of a nonempty set `s : Set E`
  coincides with its closed absolutely convex hull.

## References

* {cite "conway1990"}[Conway, _A course in functional analysis_]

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

open IsCompatibleDual in
/-- The **Bipolar Theorem**: let `E` be a locally convex space over `𝕜` and
`B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` a compatible dual system, i.e., the continuous linear functionals on `E` are
exactly the maps `(B · y)` for `y : F`. Then the bipolar of a nonempty set `s : Set E` coincides
with closed absolutely convex hull.

{cite "conway1990"}[Conway, _A course in functional analysis_, Chapter V. 1.8] -/
theorem flip_polar_polar [B.IsCompatibleDual] {s : Set E}
    (hs : s.Nonempty) : B.flip.polar (B.polar s) = closedAbsConvexHull 𝕜 s := by
  have := hs.to_subtype
  /- The inclusion `closedAbsConvexHull 𝕜 s ⊆ B.flip.polar (B.polar s)` follows from minimality
  of the closed absolutely convex hull. Indeed, being a polar, the latter is absolutely convex;
  and since `(B, E, F)` forms a compatible dual system, `B.flip.polar _` is closed; finally,
  `s ⊆ B.flip.polar (B.polar s)`. -/
  refine subset_antisymm (fun x hx ↦ ?_) <| closedAbsConvexHull_min (subset_bipolar B s)
    (absConvex_polar _) (isClosed_polar B.flip _)
  /- We argue by contradiction: assume `x ∈ B.flip.polar (B.polar s)`, but
  `x ∉ closedAbsConvexHull 𝕜 s`. By the Hahn–Banach separation theorem, there is some
  `f : StrongDual 𝕜 E` and `u : ℝ` such that `re (f a) < u` for all `a ∈ closedAbsConvexHull 𝕜 s`
  and `u < f x`. In particular, `0 < u`. Since `(B, E, F)` is a compatible dual system, `f` is
  represented as `B · y` for some `y : F`. -/
  by_contra hx'
  obtain ⟨f, u, hfu, hux⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    (convex_RCLike_iff_convex_real.mp absConvex_convexClosedHull.2)
    isClosed_closedAbsConvexHull hx'
  have hu : 0 < u := by
    simpa using hfu 0 (absConvexHull_subset_closedAbsConvexHull zero_mem_absConvexHull)
  obtain ⟨y, rfl⟩ := toStrongDual_surjective B f
  /- To establish a contradiction, it suffices to show `‖B x y‖ ≤ u`. In turn, it suffices to show
  that `‖B x (u⁻¹ • y)‖ ≤ 1`. Since `x ∈ B.flip.polar (B.polar s)`, we must show
  `u⁻¹ • y ∈ B.polar s`, i.e., `‖B a y‖ ≤ u` for all `a ∈ s`, which follows from separation. -/
  have hu' : (u : 𝕜) ≠ 0 := by simpa using hu.ne'
  apply (hux.trans_le (RCLike.re_le_norm _)).not_ge
  calc
    ‖toStrongDual B y x‖ = ‖B x ((u : 𝕜) • (u : 𝕜)⁻¹ • y)‖ := by simp [(smul_inv_smul₀ hu' y)]
    _ = u * ‖B x ((u : 𝕜)⁻¹ • y)‖ := by simp [abs_of_pos hu]
    _ ≤ u := by
      have hyu' : ∀ a ∈ closedAbsConvexHull 𝕜 s, ‖B a y‖ < u := by
        simpa using (absConvex_convexClosedHull.1.image (toStrongDual B y : E →ₗ[𝕜] 𝕜))
          |>.forall_ofReal_norm (P := (RCLike.re · < u)) (by simpa using hfu)
      refine mul_le_of_le_one_right hu.le <| hx _ ?_
      refine (B.inv_smul_mem_polar_iff hu').mpr fun a ha ↦ ?_
      simpa [abs_of_pos hu] using (hyu' _ (subset_closedAbsConvexHull ha)).le

/-- This fails for `s = ∅`, see `LinearMap.closureOperator_polar_gc_empty_of_separatingLeft`. -/
lemma IsWeak.closureOperator_polar_gc [B.IsCompatibleDual] {s : Set E}
    (hs : s.Nonempty) : B.polar_gc.closureOperator s = closedAbsConvexHull 𝕜 s :=
  B.flip_polar_polar hs

end LocallyConvex

end RCLike

end LinearMap
