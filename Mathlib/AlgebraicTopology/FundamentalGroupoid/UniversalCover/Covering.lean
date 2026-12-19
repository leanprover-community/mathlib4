/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.UniversalCover.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting

/-!
# The universal cover is a simply connected covering space

Using the sheets constructed in
`Mathlib/AlgebraicTopology/FundamentalGroupoid/UniversalCover/Basic.lean`, we show that the
projection `UniversalCover.proj` is a covering map when `X` is locally path-connected and
semilocally simply connected, and that the universal cover is simply connected. Its projection
has image the path component of `x₀`; fibers outside this component are empty.

## Main statements

* `UniversalCover.isCoveringMap`: `UniversalCover.proj` is a covering map.
* `UniversalCover.instPathConnectedSpace`: the universal cover is path-connected (for any `X`).
* `UniversalCover.instSimplyConnectedSpace`: the universal cover is simply connected.
* `UniversalCover.existsUnique_continuousMap_lifts`: the universal lifting property.
-/

open scoped unitInterval
open Topology

variable {X : Type*} [TopologicalSpace X]

namespace UniversalCover

variable {x₀ x : X}

/-- The projection `UniversalCover x₀ → X` is a covering map when `X` is locally path-connected
and semilocally simply connected. -/
public theorem isCoveringMap [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    IsCoveringMap (proj (x₀ := x₀)) := by
  intro x
  obtain ⟨U, hU_open, hxU, hU_pc, hU_triv⟩ :=
    SemilocallySimplyConnectedSpace.exists_isPathHomotopyTrivial_neighborhood x
  cases isEmpty_or_nonempty (Path.Homotopic.Quotient x₀ x) with
  | inl h =>
    refine (IsEvenlyCovered.of_preimage_eq_empty Empty (hU_open.mem_nhds hxU)
      ?_).to_isEvenlyCovered_preimage
    apply Set.eq_empty_of_subset_empty
    simpa using preimage_subset_iUnion_sheet (x₀ := x₀) hU_pc hxU
  | inr h =>
    have : Nonempty (X → UniversalCover x₀) :=
      ⟨fun _ ↦ ofBasedPath x₀ (BasedPath.refl x₀)⟩
    have h_open_iff : ∀ q : Path.Homotopic.Quotient x₀ x, ∀ {W : Set X}, W ⊆ U →
        (IsOpen W ↔ IsOpen (proj (x₀ := x₀) ⁻¹' W ∩ sheet U hxU q)) := by
      intro q W hWU
      refine ⟨fun hW ↦ (hW.preimage (continuous_proj x₀)).inter (isOpen_sheet U hU_open hxU q),
        fun h ↦ ?_⟩
      have h := isOpenMap_proj x₀ _ h
      rwa [Set.image_preimage_inter,
        Set.inter_eq_left.mpr (hWU.trans (surjOn_proj_sheet hU_pc hxU q))] at h
    refine ((IsEvenlyCovered.of_trivialization (t :=
      IsOpen.trivializationDiscrete (f := proj (x₀ := x₀)) (sheet U hxU) U hU_open h_open_iff
        (injOn_proj_sheet hU_triv hxU) (surjOn_proj_sheet hU_pc hxU)
        (pairwise_disjoint_sheet hU_triv hxU)
        (preimage_subset_iUnion_sheet hU_pc hxU)) ?_).to_isEvenlyCovered_preimage)
    rw [IsOpen.trivializationDiscrete_baseSet]
    exact hxU

public instance (priority := 100) discreteTopology_fiber [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ x : X) :
    DiscreteTopology (proj (x₀ := x₀) ⁻¹' {x}) :=
  (isCoveringMap x₀ x).discreteTopology_fiber

/-- Every point of the universal cover is joined to the basepoint, along the family of initial
segments `t ↦ α|_[0, t]`. -/
theorem joined_ofBasedPath_refl (α : BasedPath x₀) :
    Joined (ofBasedPath x₀ (BasedPath.refl x₀)) (ofBasedPath x₀ α) :=
  ⟨{ toFun t := ofBasedPath x₀ (α.initialSegmentFamily t)
     continuous_toFun := by fun_prop
     source' := by simp
     target' := by simp }⟩

/-- The universal cover is path-connected, with no hypotheses on `X`. -/
public instance instPathConnectedSpace (x₀ : X) : PathConnectedSpace (UniversalCover x₀) := by
  refine ⟨⟨ofBasedPath x₀ (BasedPath.refl x₀)⟩, fun z₁ z₂ ↦ ?_⟩
  obtain ⟨α₁, rfl⟩ := surjective_ofBasedPath x₀ z₁
  obtain ⟨α₂, rfl⟩ := surjective_ofBasedPath x₀ z₂
  exact (joined_ofBasedPath_refl α₁).symm.trans (joined_ofBasedPath_refl α₂)

/-- The lift of a path `γ` out of `endpoint α` starting at `ofBasedPath α` ends at
`ofBasedPath (append α γ)`. -/
theorem liftPath_apply_one_eq_ofBasedPath_append [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] {α : BasedPath x₀} {y : X}
    (γ : Path (BasedPath.endpoint α) y) :
    (isCoveringMap x₀).liftPath γ.toContinuousMap (ofBasedPath x₀ α) (by simp) 1 =
      ofBasedPath x₀ (BasedPath.append α γ) := by
  -- The lift is `t ↦ ofBasedPath (append α γ|_[0, t])`.
  let Γ : C(I, UniversalCover x₀) :=
    ⟨fun t ↦ ofBasedPath x₀ (BasedPath.append α (γ.initialSegmentFamily t)),
      (continuous_ofBasedPath x₀).comp (BasedPath.continuous_append_initialSegmentFamily α γ)⟩
  have hΓ_lifts : proj (x₀ := x₀) ∘ Γ = γ := by
    ext t
    simp [Γ]
  have hΓ_zero : Γ 0 = ofBasedPath x₀ α := by
    have h0 : ((α.toPath.trans (γ.initialSegmentFamily 0)).cast rfl (by simp)).Homotopic
        α.toPath := by
      simpa only [Path.initialSegmentFamily_zero, Path.cast_trans _ _ rfl rfl,
        Path.cast_cast, Path.cast_rfl_rfl] using Path.Homotopic.trans_refl α.toPath
    exact ofBasedPath_eq_of_homotopic_toPath (by rw [BasedPath.endpoint_append]; simp) h0
  rw [← ((isCoveringMap x₀).eq_liftPath_iff' (γ := γ.toContinuousMap) (γ_0 := by simp)
    (Γ := Γ)).2 ⟨hΓ_lifts, hΓ_zero⟩]
  change ofBasedPath x₀ (α.append (γ.initialSegmentFamily 1)) = _
  rw [Path.initialSegmentFamily_one]
  rfl

/-- The universal cover is simply connected. -/
public instance instSimplyConnectedSpace [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    SimplyConnectedSpace (UniversalCover x₀) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, ?_⟩
  intro z p
  obtain ⟨α, rfl⟩ := surjective_ofBasedPath x₀ z
  let γ : Path (BasedPath.endpoint α) (BasedPath.endpoint α) :=
    p.map (continuous_proj x₀)
  have hγ0 : γ 0 = proj (ofBasedPath x₀ α) := γ.source
  have hp_eq_lift :
      p.toContinuousMap =
        (isCoveringMap x₀).liftPath γ.toContinuousMap (ofBasedPath x₀ α) hγ0 :=
    ((isCoveringMap x₀).eq_liftPath_iff' (γ := γ.toContinuousMap)
      (e := ofBasedPath x₀ α) (γ_0 := hγ0) (Γ := p.toContinuousMap)).2
      ⟨by ext t; rfl, p.source⟩
  have h_end : ofBasedPath x₀ (BasedPath.append α γ) = ofBasedPath x₀ α := by
    rw [← liftPath_apply_one_eq_ofBasedPath_append, ← hp_eq_lift]
    exact p.target
  have h_append_eq :
      Path.Homotopic.Quotient.mk (α.toPath.trans γ) = Path.Homotopic.Quotient.mk α.toPath := by
    have h_end' : ofBasedPath x₀ (BasedPath.ofPath (α.toPath.trans γ)) =
        ofBasedPath x₀ (BasedPath.ofPath α.toPath) := by
      rw [BasedPath.ofPath_toPath]
      exact h_end
    rw [ofBasedPath_ofPath, ofBasedPath_ofPath] at h_end'
    simpa using h_end'
  have hγ_null :
      (Path.Homotopic.Quotient.mk γ : Path.Homotopic.Quotient
          (BasedPath.endpoint α) (BasedPath.endpoint α)) =
        Path.Homotopic.Quotient.refl (BasedPath.endpoint α) := by
    have h := congrArg ((Path.Homotopic.Quotient.mk α.toPath).symm.trans ·) h_append_eq
    simpa only [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] using h
  rw [← Path.Homotopic.Quotient.eq]
  apply (isCoveringMap x₀).injective_path_homotopic_map
    (ofBasedPath x₀ α) (ofBasedPath x₀ α)
  change Path.Homotopic.Quotient.mk (p.map (continuous_proj x₀)) =
    Path.Homotopic.Quotient.mk ((Path.refl _).map (continuous_proj x₀))
  rw [Path.map_refl, Path.Homotopic.Quotient.mk_refl]
  exact hγ_null

/-- The universal property of the universal cover: a continuous map `f : A → X` from a simply
connected, locally path-connected space lifts uniquely to `UniversalCover x₀`, once the lift of
one point is specified. -/
public theorem existsUnique_continuousMap_lifts {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (f : C(A, X)) (a₀ : A) (e₀ : UniversalCover x₀) (he : proj e₀ = f a₀) :
    ∃! F : C(A, UniversalCover x₀), F a₀ = e₀ ∧ proj ∘ F = f :=
  (isCoveringMap x₀).existsUnique_continuousMap_lifts f a₀ e₀ he

end UniversalCover
