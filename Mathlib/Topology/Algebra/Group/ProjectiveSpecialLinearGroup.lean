/-
Copyright (c) 2026 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/

module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Projectivization

/-!
# The action of the projective special linear group on projective space is continuous
-/

public section

open scoped LinearAlgebra.Projectivization

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
  [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]

instance : ContinuousSMul (Matrix.ProjectiveSpecialLinearGroup n 𝕜) (ℙ 𝕜 (n → 𝕜)) where
  continuous_smul := by
    have hq : IsOpenQuotientMap (Prod.map (β₁ := ℙ 𝕜 (n → 𝕜))
      (QuotientGroup.mk : Matrix.SpecialLinearGroup n 𝕜 → Matrix.ProjectiveSpecialLinearGroup n 𝕜)
      id) := QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
    rw [← hq.continuous_comp_iff]
    change Continuous fun p : Matrix.SpecialLinearGroup n 𝕜 × ℙ 𝕜 (n → 𝕜) ↦ p.1 • p.2
    fun_prop
