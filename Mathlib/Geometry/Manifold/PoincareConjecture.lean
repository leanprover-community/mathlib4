/-
Copyright (c) 2024 Junyan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junyan Xu
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Statement of the generalized Poincaré conjecture

{url}`https://en.wikipedia.org/wiki/Generalized_Poincar%C3%A9_conjecture`

The `proof_wanted` statements of the generalized Poincaré conjecture and related conjectures
now live in `Wanted/Geometry/Manifold/PoincareConjecture.lean`.

The mathlib notation `≃ₕ` stands for a homotopy equivalence, `≃ₜ` stands for a homeomorphism,
and `≃ₘ⟮𝓡 n, 𝓡 n⟯` stands for a diffeomorphism, where `𝓡 n` is the `n`-dimensional Euclidean
space viewed as a model space.

## References

* {cite "wangXu2017"}[G. Wang, Z. Xu, _The triviality of the 61-stem in the stable homotopy groups
  of spheres_]
-/

@[expose] public section

open scoped Manifold ContDiff
open Metric (sphere)

local macro:max "ℝ" noWs n:superscript(term) : term => `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))
local macro:max "𝕊" noWs n:superscript(term) : term =>
  `(sphere (0 : EuclideanSpace ℝ (Fin ($(⟨n.raw[0]⟩) + 1))) 1)

variable (M : Type*) [TopologicalSpace M]

open scoped ContinuousMap

/-- The smooth Poincaré conjecture; true for n = 1, 2, 3, 5, 6, 12, 56, and 61,
open for n = 4, and it is conjectured that there are no other n > 4 for which it is true
({cite "wangXu2017"}[Wang–Xu 2017], Conjecture 1.17). -/
@[nolint unusedArguments]
def ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere [T2Space M] (n : ℕ) : Prop :=
  ∀ (_ : ChartedSpace ℝⁿ M) (_ : IsManifold (𝓡 n) ∞ M),
    M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)
