/-
Copyright (c) 2026 Kadir Sekha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kadir Sekha
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Independence
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Connected.PathConnected

/-!
# Path-connectedness of projective space

We show that the projectivization of a nontrivial topological vector space over a path-connected
topological division ring (for example `ℝ`, `ℂ` or `ℍ`) is path-connected.

## Main results

* `Submodule.isPathConnected_projectivization`: the projectivization of a nonzero subspace `W` is
  path-connected.
* `Projectivization.instPathConnectedSpace`: `ℙ K V` is path-connected when `V` is nontrivial.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The line through representatives of two distinct points of `ℙ K V` avoids `0`. -/
theorem smul_sub_add_ne_zero {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : mk K u hu ≠ mk K v hv) (t : K) : t • (v - u) + u ≠ 0 := by
  have hli := (independent_mk_iff_LinearIndependent hu hv).1 ((independent_pair_iff_ne _ _).2 huv)
  intro h
  have h' : (1 - t) • u + t • v = 0 := by
    rw [← h, sub_smul, one_smul, smul_sub]
    abel
  obtain ⟨h₁, rfl⟩ := LinearIndependent.pair_iff.1 hli _ _ h'
  simp at h₁

end Projectivization

open Projectivization

variable {K V : Type*} [DivisionRing K] [TopologicalSpace K] [PathConnectedSpace K]
  [AddCommGroup V] [Module K V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul K V]

/-- The projectivization of a nonzero subspace is path-connected. -/
theorem Submodule.isPathConnected_projectivization {W : Submodule K V} (hW : W ≠ ⊥) :
    IsPathConnected (W.projectivization : Set (ℙ K V)) := by
  obtain ⟨v₀, hv₀W, hv₀⟩ := W.exists_mem_ne_zero_of_ne_bot hW
  rw [isPathConnected_iff]
  refine ⟨⟨Projectivization.mk K v₀ hv₀, hv₀W⟩, fun p hp q hq ↦ ?_⟩
  induction p using ind with | h u hu =>
  induction q using ind with | h v hv =>
  obtain huv | huv := eq_or_ne (Projectivization.mk K u hu) (Projectivization.mk K v hv)
  · exact huv ▸ JoinedIn.refl hp
  have huW : u ∈ W := hp
  have hvW : v ∈ W := hq
  let γ : Path (0 : K) 1 := PathConnectedSpace.somePath 0 1
  let δ : Path (Projectivization.mk K u hu) (Projectivization.mk K v hv) :=
    { toFun t := Projectivization.mk K _ (smul_sub_add_ne_zero hu hv huv (γ t))
      continuous_toFun := continuous_mk (by fun_prop) _
      source' := by simp
      target' := by simp }
  exact ⟨δ, fun t ↦ W.add_mem (W.smul_mem _ (W.sub_mem hvW huW)) huW⟩

namespace Projectivization

variable (K V) in
/-- Projective space of a nontrivial topological vector space over a path-connected topological
division ring is path-connected. -/
instance instPathConnectedSpace [Nontrivial V] : PathConnectedSpace (ℙ K V) := by
  rw [pathConnectedSpace_iff_univ]
  convert (⊤ : Submodule K V).isPathConnected_projectivization top_ne_bot
  ext x
  exact iff_of_true trivial
    (((⊤ : Submodule K V).mem_projectivization_iff_submodule_le x).2 le_top)

end Projectivization
