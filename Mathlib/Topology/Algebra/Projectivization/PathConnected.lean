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
# Path-connectedness of real projective space

Let `V` be a real topological vector space. Two distinct points `[u] ≠ [v]` of `ℙ ℝ V` are
joined by the path `t ↦ [(1 - t) • u + t • v]`: since `u` and `v` are linearly independent,
the segment between them never passes through `0`.

## Main results

* `Submodule.isPathConnected_projectivization`: the projectivization of a nonzero real
  subspace `W` is path-connected.
* `Projectivization.instPathConnectedSpace`: `ℙ ℝ V` is path-connected when `V` is nontrivial.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The real segment between representatives of two distinct points of `ℙ ℝ V` avoids `0`. -/
theorem sub_smul_add_smul_ne_zero {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : mk ℝ u hu ≠ mk ℝ v hv) (t : ℝ) : (1 - t) • u + t • v ≠ 0 := by
  have hli := (independent_mk_iff_LinearIndependent hu hv).1 ((independent_pair_iff_ne _ _).2 huv)
  intro h
  have := LinearIndependent.pair_iff.1 hli _ _ h
  linarith [this.1, this.2]

end Projectivization

open Projectivization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]

/-- The projectivization of a nonzero real subspace is path-connected. -/
theorem Submodule.isPathConnected_projectivization {W : Submodule ℝ V} (hW : W ≠ ⊥) :
    IsPathConnected (W.projectivization : Set (ℙ ℝ V)) := by
  obtain ⟨v₀, hv₀W, hv₀⟩ := W.exists_mem_ne_zero_of_ne_bot hW
  rw [isPathConnected_iff]
  refine ⟨⟨Projectivization.mk ℝ v₀ hv₀, hv₀W⟩, fun p hp q hq ↦ ?_⟩
  induction p using ind with | h u hu =>
  induction q using ind with | h v hv =>
  obtain huv | huv := eq_or_ne (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv)
  · exact huv ▸ JoinedIn.refl hp
  have huW : u ∈ W := hp
  have hvW : v ∈ W := hq
  let γ : Path (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) :=
    { toFun t := Projectivization.mk ℝ _ (sub_smul_add_smul_ne_zero hu hv huv t)
      continuous_toFun := continuous_mk (by fun_prop) _
      source' := by simp
      target' := by simp }
  exact ⟨γ, fun t ↦ W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hvW)⟩

namespace Projectivization

/-- Real projective space of a nontrivial real topological vector space is path-connected. -/
instance instPathConnectedSpace [Nontrivial V] : PathConnectedSpace (ℙ ℝ V) := by
  rw [pathConnectedSpace_iff_univ]
  convert (⊤ : Submodule ℝ V).isPathConnected_projectivization top_ne_bot
  ext x
  exact iff_of_true trivial
    (((⊤ : Submodule ℝ V).mem_projectivization_iff_submodule_le x).2 le_top)

end Projectivization
