/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.InnerProductSpace.Abs
public import Mathlib.Analysis.InnerProductSpace.PartialIsometry
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Polar decomposition

This file defines the polar decomposition for a continuous linear map `T : E →L[ℂ] F`
between (potentially distinct) Hilbert spaces `E` and `F`.

## Main definitions

* `ContinuousLinearMap.polarₗᵢ`: the linear isometry
  `U : T.abs.range.topologicalClosure →ₗᵢ[ℂ] F` such that `T = U ∘ T.abs`.
* `ContinuousLinearMap.polar`: the partial isometry `U : E →L[ℂ] F` obtained by extending
  `ContinuousLinearMap.polarₗᵢ` by zero.

## Main statements

* `ContinuousLinearMap.polar_comp_abs`: the polar decomposition `T = T.polar ∘L T.abs`.
* `ContinuousLinearMap.polar_unique`: `T.polar` is the unique map `W` with `W ∘L T.abs = T`
  that vanishes on `T.ker`.
* `ContinuousLinearMap.adjoint_polar`: the polar of `T†` is the adjoint of the polar of `T`.
-/

public noncomputable section

namespace ContinuousLinearMap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

section Polar

omit [CompleteSpace E] [CompleteSpace F] in
private theorem apply_mem_topologicalClosure_range (T : E →L[ℂ] F) (x : E) :
    T x ∈ T.range.topologicalClosure :=
  T.range.le_topologicalClosure (LinearMap.mem_range_self _ x)

omit [CompleteSpace E] [CompleteSpace F] in
private theorem denseRange_codRestrict_topologicalClosure_range (T : E →L[ℂ] F) :
    DenseRange ((T : E →ₗ[ℂ] F).codRestrict _ T.apply_mem_topologicalClosure_range) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  exact (Submodule.topologicalClosure_coe _).le

/-- The polar `U` of a continuous linear map `T : E →L[ℂ] F`: the linear isometry from
`T.abs.range.topologicalClosure` (which equals `T.kerᗮ`) onto `T.range.topologicalClosure`
such that `T = U ∘ T.abs` mapping `|T| x` to `T x`. -/
def polarₗᵢ (T : E →L[ℂ] F) : T.abs.range.topologicalClosure →ₗᵢ[ℂ] F :=
  (T : E →ₗ[ℂ] F).extendOfIsometry T.abs.denseRange_codRestrict_topologicalClosure_range
    fun x ↦ (norm_abs_apply T x).symm

@[simp]
theorem polarₗᵢ_apply (T : E →L[ℂ] F) (x : E) :
    T.polarₗᵢ ⟨T.abs x, T.abs.range.le_topologicalClosure ⟨x, rfl⟩⟩ = T x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

theorem range_polarₗᵢ (T : E →L[ℂ] F) :
    T.polarₗᵢ.toLinearMap.range = T.range.topologicalClosure :=
  LinearMap.range_extendOfIsometry _ _ _

theorem polarₗᵢ_comp_adjoint (T : E →L[ℂ] F) :
    T.polarₗᵢ.toContinuousLinearMap ∘L T.polarₗᵢ.toContinuousLinearMap.adjoint =
      T.range.topologicalClosure.starProjection := by
  simp_rw [LinearIsometry.toContinuousLinearMap_comp_adjoint, range_polarₗᵢ]

/-- The polar `U : E →L[ℂ] F` of a continuous linear map `T : E →L[ℂ] F`: the partial isometry
such that `T = U ∘ T.abs`. It is `T.polarₗᵢ` on `T.abs.range.topologicalClosure` (which equals
`T.kerᗮ`) and zero on its orthogonal complement `T.ker`. -/
@[expose]
def polar (T : E →L[ℂ] F) : E →L[ℂ] F := T.polarₗᵢ.extendByZero

theorem polar_def (T : E →L[ℂ] F) : T.polar = T.polarₗᵢ.extendByZero := rfl

theorem isPartialIsometry_polar (T : E →L[ℂ] F) : T.polar.IsPartialIsometry :=
  T.polarₗᵢ.isPartialIsometry_extendByZero

@[simp]
theorem ker_polar (T : E →L[ℂ] F) : T.polar.ker = T.ker := by
  rw [polar_def, LinearIsometry.ker_extendByZero, ← orthogonal_ker_eq_topologicalClosure_range_abs,
    Submodule.orthogonal_orthogonal_eq_closure, T.isClosed_ker.submodule_topologicalClosure_eq]

theorem polar_apply_eq_zero_iff (T : E →L[ℂ] F) (x : E) : T.polar x = 0 ↔ T x = 0 :=
  SetLike.ext_iff.mp T.ker_polar x

theorem polar_apply_eq_zero_iff_abs_apply_eq_zero (T : E →L[ℂ] F) (x : E) :
    T.polar x = 0 ↔ T.abs x = 0 :=
  (T.polar_apply_eq_zero_iff x).trans (T.abs_apply_eq_zero_iff x).symm

theorem apply_eq_zero_tfae (T : E →L[ℂ] F) (x : E) :
    List.TFAE [T x = 0, T.polar x = 0, T.abs x = 0] := by
  tfae_have 1 ↔ 2 := (T.polar_apply_eq_zero_iff x).symm
  tfae_have 1 ↔ 3 := (T.abs_apply_eq_zero_iff x).symm
  tfae_finish

@[simp]
theorem range_polar (T : E →L[ℂ] F) : T.polar.range = T.range.topologicalClosure := by
  simp [polar_def, range_polarₗᵢ]

theorem polar_comp_adjoint_polar_eq_starProjection (T : E →L[ℂ] F) :
    T.polar ∘L T.polar.adjoint = T.range.topologicalClosure.starProjection := by
  rw [polar_def, LinearIsometry.extendByZero_comp_adjoint_extendByZero, polarₗᵢ_comp_adjoint]

theorem adjoint_polar_comp_polar_eq_starProjection (T : E →L[ℂ] F) :
    T.polar.adjoint ∘L T.polar = T.abs.range.topologicalClosure.starProjection :=
  T.polarₗᵢ.adjoint_extendByZero_comp_extendByZero

/-- *Polar decomposition*: every operator `T` can be factored as `T = U ∘L |T|`. -/
@[simp]
theorem polar_comp_abs (T : E →L[ℂ] F) : T.polar ∘L T.abs = T := by
  ext x
  exact (T.polarₗᵢ.extendByZero_apply_coe ⟨T.abs x, _⟩).trans (T.polarₗᵢ_apply x)

theorem adjoint_polar_comp_self_eq_abs (T : E →L[ℂ] F) : T.polar.adjoint ∘L T = T.abs := by
  nth_rw 2 [← T.polar_comp_abs]
  rw [← comp_assoc, adjoint_polar_comp_polar_eq_starProjection]
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr (T.abs.range.le_topologicalClosure ⟨x, rfl⟩)

/-- The polar decomposition is unique: the polar `U = T.polar` is the unique map such that
operator `T` can be factored as `T = U ∘L |T|`. -/
theorem polar_unique {T : E →L[ℂ] F} {W : E →L[ℂ] F} (h : W ∘L T.abs = T)
    (hker : T.ker ≤ W.ker) : W = T.polar := by
  have h_ker : Set.EqOn W T.polar T.ker := fun z hz ↦ by
    rw [(T.polar_apply_eq_zero_iff z).mpr hz]
    simpa using hker hz
  have h_orth : Set.EqOn W T.polar T.kerᗮ := by
    rw [orthogonal_ker_eq_topologicalClosure_range_abs, Submodule.topologicalClosure_coe]
    refine Set.EqOn.closure ?_ W.continuous T.polar.continuous
    rintro _ ⟨y, rfl⟩
    simp [← comp_apply, h, polar_comp_abs]
  ext x
  rw [← T.ker.starProjection_add_starProjection_orthogonal x, map_add, map_add,
    h_ker (T.ker.starProjection_apply_mem x), h_orth (T.kerᗮ.starProjection_apply_mem x)]

theorem abs_comp_adjoint_polar (T : E →L[ℂ] F) : T.abs ∘L T.polar.adjoint = T.adjoint := by
  rw [← adjoint_abs, ← adjoint_comp, polar_comp_abs]

theorem abs_adjoint (T : E →L[ℂ] F) :
    T.adjoint.abs = T.polar ∘L T.abs ∘L T.polar.adjoint := by
  have h₁ : T.adjoint ∘L T.polar = T.abs := by
    simpa [adjoint_comp] using congr(adjoint $(T.adjoint_polar_comp_self_eq_abs))
  have h₂ : (T.polar ∘L T.abs ∘L T.polar.adjoint) ∘L
      (T.polar ∘L T.abs ∘L T.polar.adjoint) = T ∘L T.adjoint := by
    rw [abs_comp_adjoint_polar, comp_assoc, ← comp_assoc T.adjoint, h₁, ← comp_assoc,
      polar_comp_abs]
  rw [T.adjoint.abs_def, adjoint_adjoint, ← h₂]
  exact CFC.sqrt_mul_self _ (T.isPositive_abs.conj_adjoint T.polar).nonneg

theorem adjoint_polar (T : E →L[ℂ] F) : T.polar.adjoint = T.adjoint.polar := by
  refine polar_unique ?_ ?_
  · rw [abs_adjoint, ← comp_assoc T.polar, polar_comp_abs, ← comp_assoc,
      adjoint_polar_comp_self_eq_abs, abs_comp_adjoint_polar]
  · refine le_of_eq ?_
    rw [← orthogonal_range, ← orthogonal_range, range_polar, Submodule.orthogonal_closure]

theorem norm_polar_le_one (T : E →L[ℂ] F) : ‖T.polar‖ ≤ 1 :=
  T.isPartialIsometry_polar.norm_le

@[simp]
theorem polar_zero : (0 : E →L[ℂ] F).polar = 0 :=
  (polar_unique (by simp) le_rfl).symm

/-- The absolute value of a partial isometry is its initial projection. -/
theorem IsPartialIsometry.abs_eq {T : E →L[ℂ] F} (hT : T.IsPartialIsometry) :
    T.abs = T.adjoint ∘L T := by
  rw [ContinuousLinearMap.abs_def,
    CFC.sqrt_eq_iff _ _ (hb := T.isPositive_adjoint_comp_self.nonneg)]
  exact hT.isStarProjection_adjoint_comp_self.isIdempotentElem

/-- A partial isometry is its own polar. -/
theorem IsPartialIsometry.polar_eq {T : E →L[ℂ] F} (hT : T.IsPartialIsometry) : T.polar = T :=
  (polar_unique (by rw [hT.abs_eq, hT.self_comp_adjoint_comp_self]) le_rfl).symm

/-- `T` factors through `T.abs`: if `T.abs x = T.abs y`, then `T x = T y`. -/
theorem factorsThrough_abs (T : E →L[ℂ] F) : Function.FactorsThrough T T.abs :=
  fun x y h ↦ by rw [← T.polar_comp_abs, comp_apply, comp_apply, h]

end Polar

end ContinuousLinearMap
