/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Independence
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Connected.PathConnected

/-!
# The quotient topology on projective space

`ℙ K V` is the quotient of the nonzero vectors `{v : V // v ≠ 0}` by the action of `Kˣ`.
When `V` carries a topology we give `ℙ K V` the quotient topology, and we show that the
quotient map `Projectivization.mk'` is an open quotient map as soon as scalar multiplication
by units of `K` is continuous on `V`.

## Main results

* `Projectivization.instTopologicalSpace`: the quotient topology on `ℙ K V`.
* `Projectivization.isQuotientMap_mk'`, `Projectivization.continuous_mk'`:
  `mk' K : {v : V // v ≠ 0} → ℙ K V` is a quotient map, in particular continuous.
* `Projectivization.isOpenQuotientMap_mk'`: `mk' K` is an open quotient map when `Kˣ` acts
  continuously on `V`.
* `Projectivization.continuous_iff`: a map out of `ℙ K V` is continuous iff its composite with
  `mk' K` is.
* `Projectivization.continuous_mk`, `Projectivization.continuous_map`: `Projectivization.mk`
  and `Projectivization.map` are continuous.
* `Projectivization.Subspace.isPathConnected`: over a path-connected `K`, a nonempty projective
  subspace is path-connected.
* `Projectivization.instPathConnectedSpace`: over a path-connected `K`, `ℙ K V` is path-connected
  when `V` is nontrivial.
-/

@[expose] public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

variable [TopologicalSpace V]

/-- The quotient topology on `ℙ K V`, coinduced by `Projectivization.mk'`. -/
instance instTopologicalSpace : TopologicalSpace (ℙ K V) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid K V)))

theorem isQuotientMap_mk' : IsQuotientMap (mk' K : {v : V // v ≠ 0} → ℙ K V) :=
  isQuotientMap_quotient_mk'

@[fun_prop]
theorem continuous_mk' : Continuous (mk' K : {v : V // v ≠ 0} → ℙ K V) :=
  continuous_quotient_mk'

variable {X : Type*} [TopologicalSpace X]

theorem continuous_iff {f : ℙ K V → X} : Continuous f ↔ Continuous (f ∘ mk' K) :=
  isQuotientMap_mk'.continuous_iff

/-- `Projectivization.mk` is continuous in the vector, as long as the vector stays nonzero. -/
@[fun_prop]
theorem continuous_mk {f : X → V} (hf : Continuous f) (hf₀ : ∀ x, f x ≠ 0) :
    Continuous fun x ↦ mk K (f x) (hf₀ x) :=
  continuous_mk'.comp (hf.subtype_mk hf₀)

section Map

variable {L W : Type*} [DivisionRing L] [AddCommGroup W] [Module L W] [TopologicalSpace W]

/-- An injective continuous semilinear map induces a continuous map on projective spaces. -/
@[fun_prop]
theorem continuous_map {σ : K →+* L} {f : V →ₛₗ[σ] W} (hf : Function.Injective f)
    (hfc : Continuous f) : Continuous (map f hf) :=
  continuous_iff.2 <| continuous_mk (hfc.comp continuous_subtypeVal) _

end Map

section PathConnected

omit [TopologicalSpace V] in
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

variable [TopologicalSpace K] [PathConnectedSpace K] [ContinuousAdd V] [ContinuousSMul K V]

/-- A nonempty projective subspace is path-connected. -/
theorem Subspace.isPathConnected {s : Subspace K V} (hs : s ≠ ⊥) :
    IsPathConnected (s : Set (ℙ K V)) := by
  rw [isPathConnected_iff]
  refine ⟨Set.ne_empty_iff_nonempty.1 fun h ↦ hs (SetLike.coe_injective h), fun p hp q hq ↦ ?_⟩
  induction p using ind with | h u hu =>
  induction q using ind with | h v hv =>
  obtain huv | huv := eq_or_ne (Projectivization.mk K u hu) (Projectivization.mk K v hv)
  · exact huv ▸ JoinedIn.refl hp
  have hu' : u ∈ s.submodule := (s.mem_submodule_iff hu).2 hp
  have hv' : v ∈ s.submodule := (s.mem_submodule_iff hv).2 hq
  let γ : Path (0 : K) 1 := PathConnectedSpace.somePath 0 1
  let δ : Path (Projectivization.mk K u hu) (Projectivization.mk K v hv) :=
    { toFun t := Projectivization.mk K _ (smul_sub_add_ne_zero hu hv huv (γ t))
      continuous_toFun := continuous_mk (by fun_prop) _
      source' := by simp
      target' := by simp }
  exact ⟨δ, fun t ↦ (s.mem_submodule_iff _).1 <|
    add_mem (Submodule.smul_mem _ _ (sub_mem hv' hu')) hu'⟩

variable (K V) in
/-- Projective space of a nontrivial topological vector space over a path-connected topological
division ring is path-connected. -/
instance instPathConnectedSpace [Nontrivial V] : PathConnectedSpace (ℙ K V) := by
  rw [pathConnectedSpace_iff_univ]
  exact Subspace.isPathConnected (s := (⊤ : Subspace K V)) fun h ↦
    Set.univ_nonempty.ne_empty (congrArg SetLike.coe h)

end PathConnected

variable [ContinuousConstSMul Kˣ V]

theorem isOpenMap_mk' : IsOpenMap (mk' K : {v : V // v ≠ 0} → ℙ K V) := fun U hU ↦ by
  rw [← isQuotientMap_mk'.isOpen_preimage, preimage_image_mk']
  exact isOpen_iUnion fun a ↦ isOpenMap_smul a U hU

theorem isOpenQuotientMap_mk' : IsOpenQuotientMap (mk' K : {v : V // v ≠ 0} → ℙ K V) :=
  ⟨Quotient.mk''_surjective, continuous_mk', isOpenMap_mk'⟩

end Projectivization
