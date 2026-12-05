/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Partial isometries

This file defines partial isometries `T : E →L[𝕜] F` between (potentially distinct) Hilbert spaces
`E` and `F`, i.e. continuous linear maps satisfying `T ∘L T† ∘L T = T`.

## Main definitions

- `ContinuousLinearMap.IsPartialIsometry`: the predicate `T ∘L T† ∘L T = T`.
- `ContinuousLinearMap.IsPartialIsometry.toLinearIsometry`: the restriction of a partial isometry
  `T` to its initial space `(ker T)ᗮ`, as a linear isometry.
- `LinearIsometry.extendByZero`: the extension of a linear isometry `f : K →ₗᵢ[𝕜] F` on a
  subspace `K` admitting an orthogonal projection by zero on `Kᗮ`, which is a partial isometry
  (`LinearIsometry.isPartialIsometry_extendByZero`).

## Main statements

- `ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry`: for `T : E →L[𝕜] E`, this
  agrees with `IsStarPartialIsometry T`.
- `ContinuousLinearMap.isPartialIsometry_tfae`: `T` is a partial isometry if and only if `T† ∘L T`
  (or `T ∘L T†`) is a star projection, if and only if it is an idempotent, if and only if it is the
  projection onto `(ker T)ᗮ` (resp. `(ker T†)ᗮ`).
- `ContinuousLinearMap.IsPartialIsometry.eq_zero_or_norm_eq_one`: a partial isometry is either `0`
  or has norm `1`.
- `ContinuousLinearMap.IsPartialIsometry.adjoint_comp_self_eq_starProjection`: the initial
  projection `T† ∘L T` is the projection onto `(ker T)ᗮ`.
- `ContinuousLinearMap.IsPartialIsometry.isClosed_range`: a partial isometry has closed range.

## Implementation notes

The predicate `ContinuousLinearMap.IsPartialIsometry T` is similar to `IsStarPartialIsometry T` for
a continuous linear map `T : E →L[𝕜] E` acting on a Hilbert space `E`. They agree when `E = F`, see
the theorem `isPartialIsometry_iff_isStarPartialIsometry`. However, when `E ≠ F`, the adjoint is no
longer a star operation and composition is no longer a multiplication, and thus
`IsStarPartialIsometry T` is no longer defined.

-/

public section

open scoped InnerProduct

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

namespace ContinuousLinearMap

/-- A continuous linear map `T : E →L[𝕜] F` between Hilbert spaces is a *partial isometry* when
`T ∘L T† ∘L T = T`.

This is equivalent to `T† ∘L T` being a star projection
(see `isPartialIsometry_iff_isStarProjection_adjoint_comp_self`). -/
def IsPartialIsometry (T : E →L[𝕜] F) : Prop := T ∘L T† ∘L T = T

variable {T : E →L[𝕜] F}

theorem isPartialIsometry_iff : T.IsPartialIsometry ↔ T ∘L T† ∘L T = T := .rfl

@[simp] theorem isPartialIsometry_neg_iff : (-T).IsPartialIsometry ↔ T.IsPartialIsometry := by
  simp [isPartialIsometry_iff, map_neg]

namespace IsPartialIsometry

theorem self_comp_adjoint_comp_self (hT : T.IsPartialIsometry) : T ∘L T† ∘L T = T :=
  hT

variable (𝕜 E F) in
@[simp] protected theorem zero : (0 : E →L[𝕜] F).IsPartialIsometry := by
  simp [isPartialIsometry_iff]

variable (𝕜 E) in
@[simp] protected theorem id : (ContinuousLinearMap.id 𝕜 E).IsPartialIsometry := by
  simp [isPartialIsometry_iff]

variable (𝕜 E) in
@[simp] protected theorem one : (1 : E →L[𝕜] E).IsPartialIsometry :=
  IsPartialIsometry.id 𝕜 E

protected alias ⟨_, neg⟩ := isPartialIsometry_neg_iff

protected theorem smul (hT : T.IsPartialIsometry) {c : 𝕜} (hc : ‖c‖ = 1) :
    (c • T).IsPartialIsometry := by
  have hc' : c * (starRingEnd 𝕜) c = 1 := by simp [RCLike.mul_conj, hc]
  simp only [isPartialIsometry_iff, map_smulₛₗ, smul_comp, comp_smul, smul_smul,
    hT.self_comp_adjoint_comp_self]
  congr 1
  linear_combination c * hc'

protected theorem adjoint (hT : T.IsPartialIsometry) : T†.IsPartialIsometry := by
  simpa [isPartialIsometry_iff, adjoint_comp, comp_assoc] using congr($(hT)†)

theorem adjoint_comp_self_comp_adjoint (hT : T.IsPartialIsometry) : T† ∘L T ∘L T† = T† := by
  simpa using hT.adjoint.self_comp_adjoint_comp_self

theorem isStarProjection_adjoint_comp_self (hT : T.IsPartialIsometry) :
    IsStarProjection (T† ∘L T) where
  isIdempotentElem := by rw [IsIdempotentElem, mul_def, comp_assoc, hT.self_comp_adjoint_comp_self]
  isSelfAdjoint := T.isPositive_adjoint_comp_self.isSelfAdjoint

theorem isStarProjection_self_comp_adjoint (hT : T.IsPartialIsometry) :
    IsStarProjection (T ∘L T†) := by
  simpa using hT.adjoint.isStarProjection_adjoint_comp_self

theorem comp_eq_zero_iff {G : Type*} [TopologicalSpace G] [AddCommGroup G] [Module 𝕜 G]
    (hT : T.IsPartialIsometry) {S : G →L[𝕜] E} : T ∘L S = 0 ↔ T† ∘L T ∘L S = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have hT' : (T ∘L T†) ∘L T = T := by rw [comp_assoc, hT.self_comp_adjoint_comp_self]
  simpa [← comp_assoc, hT'] using congr(T ∘L $h)

theorem of_adjoint_comp_self_eq_id (hT : T† ∘L T = .id 𝕜 E) : T.IsPartialIsometry := by
  simp [isPartialIsometry_iff, hT]

theorem of_self_comp_adjoint_eq_id (hT : T ∘L T† = .id 𝕜 F) : T.IsPartialIsometry := by
  simp [isPartialIsometry_iff, ← comp_assoc, hT]

end IsPartialIsometry

@[simp] theorem isPartialIsometry_adjoint_iff : T†.IsPartialIsometry ↔ T.IsPartialIsometry :=
  ⟨fun hT ↦ by simpa using hT.adjoint, .adjoint⟩

theorem isPartialIsometry_iff_isStarPartialIsometry (T : E →L[𝕜] E) :
    T.IsPartialIsometry ↔ IsStarPartialIsometry T := by
  rw [isPartialIsometry_iff, isStarPartialIsometry_iff, star_eq_adjoint, mul_def, mul_def,
    comp_assoc]

theorem isPartialIsometry_iff_isStarProjection_adjoint_comp_self :
    T.IsPartialIsometry ↔ IsStarProjection (T† ∘L T) := by
  refine ⟨IsPartialIsometry.isStarProjection_adjoint_comp_self, fun hT ↦ ?_⟩
  have hP : T† ∘L T ∘L T† ∘L T = T† ∘L T := by
    simpa [mul_def, comp_assoc] using hT.isIdempotentElem.eq
  rw [isPartialIsometry_iff, ← sub_eq_zero, ← adjoint_comp_self_eq_zero_iff]
  simp only [map_sub, adjoint_comp, adjoint_adjoint, sub_comp, comp_sub, comp_assoc, hP]
  abel

theorem isPartialIsometry_iff_isStarProjection_self_comp_adjoint :
    T.IsPartialIsometry ↔ IsStarProjection (T ∘L T†) := by
  simpa using isPartialIsometry_iff_isStarProjection_adjoint_comp_self (T := T†)

namespace IsPartialIsometry

theorem eq_zero_or_norm_eq_one (hT : T.IsPartialIsometry) : T = 0 ∨ ‖T‖ = 1 := by
  rcases hT.isStarProjection_adjoint_comp_self.eq_zero_or_norm_eq_one with h | h
  · exact .inl (adjoint_comp_self_eq_zero_iff.mp h)
  · rw [norm_adjoint_comp_self, mul_self_eq_one_iff] at h
    grind [norm_nonneg]

theorem norm_le (hT : T.IsPartialIsometry) : ‖T‖ ≤ 1 := by
  grind [hT.eq_zero_or_norm_eq_one, norm_zero]

theorem norm_eq_one_iff (hT : T.IsPartialIsometry) : ‖T‖ = 1 ↔ T ≠ 0 := by
  grind [hT.eq_zero_or_norm_eq_one, norm_eq_zero]

/-! ### Initial and final spaces -/

/-- For a partial isometry `T`, the map `T† ∘L T` acts as the identity on the initial space
`(ker T)ᗮ`. -/
theorem adjoint_apply_apply_of_mem_orthogonal_ker (hT : T.IsPartialIsometry) {x : E}
    (hx : x ∈ T.kerᗮ) : (T†) (T x) = x := by
  rw [orthogonal_ker] at hx
  have : (T†).range.topologicalClosure ≤ (T† ∘L T - .id 𝕜 E).ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker _)
    rintro _ ⟨y, rfl⟩
    simpa [sub_eq_zero] using congr($(hT.adjoint_comp_self_comp_adjoint) y)
  simpa [sub_eq_zero] using this hx

/-- The initial projection `T† ∘L T` of a partial isometry is the projection onto `(ker T)ᗮ`. -/
theorem adjoint_comp_self_eq_starProjection (hT : T.IsPartialIsometry) :
    T† ∘L T = T.kerᗮ.starProjection := by
  ext x
  rw [comp_apply, ← T.apply_starProjection_orthogonal_ker x, Submodule.starProjection_apply,
    hT.adjoint_apply_apply_of_mem_orthogonal_ker (Submodule.coe_mem _)]

/-- The final projection `T ∘L T†` of a partial isometry is the projection onto `(ker T†)ᗮ`,
which is the range of `T` (see `IsPartialIsometry.isClosed_range` and
`ContinuousLinearMap.orthogonal_ker`). -/
theorem self_comp_adjoint_eq_starProjection (hT : T.IsPartialIsometry) :
    T ∘L T† = (T†).kerᗮ.starProjection := by
  simpa using hT.adjoint.adjoint_comp_self_eq_starProjection

/-- A partial isometry is isometric on its initial space `(ker T)ᗮ`. -/
theorem norm_apply_of_mem_orthogonal_ker (hT : T.IsPartialIsometry) {x : E}
    (hx : x ∈ T.kerᗮ) : ‖T x‖ = ‖x‖ := by
  have h := T.apply_norm_sq_eq_inner_adjoint_left x
  rw [comp_apply, hT.adjoint_apply_apply_of_mem_orthogonal_ker hx, inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end IsPartialIsometry

/-- Given a continuous linear map `T : E →L[𝕜] F` between Hilbert spaces, the following are
equivalent:
1. `T` is a partial isometry,
2. `T†` is a partial isometry,
3. `T ∘L T† ∘L T = T`,
4. `T† ∘L T ∘L T† = T†`,
5. `T† ∘L T` is a star projection,
6. `T ∘L T†` is a star projection,
7. `T† ∘L T` is an idempotent,
8. `T ∘L T†` is an idempotent,
9. `T† ∘L T` is the projection onto `(ker T)ᗮ`,
10. `T ∘L T†` is the projection onto `(ker T†)ᗮ`. -/
theorem isPartialIsometry_tfae :
    List.TFAE
      [ T.IsPartialIsometry,
        T†.IsPartialIsometry,
        T ∘L T† ∘L T = T,
        T† ∘L T ∘L T† = T†,
        IsStarProjection (T† ∘L T),
        IsStarProjection (T ∘L T†),
        IsIdempotentElem (T† ∘L T),
        IsIdempotentElem (T ∘L T†),
        T† ∘L T = T.kerᗮ.starProjection,
        T ∘L T† = (T†).kerᗮ.starProjection ] := by
  tfae_have 1 ↔ 2 := isPartialIsometry_adjoint_iff.symm
  tfae_have 1 ↔ 3 := isPartialIsometry_iff
  tfae_have 2 ↔ 4 := by rw [isPartialIsometry_iff, adjoint_adjoint]
  tfae_have 1 ↔ 5 := isPartialIsometry_iff_isStarProjection_adjoint_comp_self
  tfae_have 1 ↔ 6 := isPartialIsometry_iff_isStarProjection_self_comp_adjoint
  tfae_have 5 ↔ 7 := by
    simp [isStarProjection_iff, T.isPositive_adjoint_comp_self.isSelfAdjoint]
  tfae_have 6 ↔ 8 := by
    simp [isStarProjection_iff, T.isPositive_self_comp_adjoint.isSelfAdjoint]
  tfae_have 1 → 9 := IsPartialIsometry.adjoint_comp_self_eq_starProjection
  tfae_have 9 → 5 := fun h ↦ h ▸ isStarProjection_starProjection
  tfae_have 1 → 10 := IsPartialIsometry.self_comp_adjoint_eq_starProjection
  tfae_have 10 → 6 := fun h ↦ h ▸ isStarProjection_starProjection
  tfae_finish

theorem isStarProjection_adjoint_comp_self_iff_isStarProjection_self_comp_adjoint :
    IsStarProjection (T† ∘L T) ↔ IsStarProjection (T ∘L T†) :=
  isPartialIsometry_tfae.out 5 6

theorem isIdempotentElem_adjoint_comp_self_iff_isIdempotentElem_self_comp_adjoint :
    IsIdempotentElem (T† ∘L T) ↔ IsIdempotentElem (T ∘L T†) :=
  isPartialIsometry_tfae.out 7 8

theorem adjoint_comp_self_eq_starProjection_iff_self_comp_adjoint_eq_starProjection :
    T† ∘L T = T.kerᗮ.starProjection ↔ T ∘L T† = (T†).kerᗮ.starProjection :=
  isPartialIsometry_tfae.out 9 10

/-! ### Partial isometries and linear isometries on subspaces -/

namespace IsPartialIsometry

/-- The restriction of a partial isometry `T` to its initial space `(ker T)ᗮ`,
as a linear isometry. -/
@[expose]
def toLinearIsometry (hT : T.IsPartialIsometry) : T.kerᗮ →ₗᵢ[𝕜] F where
  toLinearMap := T.toLinearMap ∘ₗ T.kerᗮ.subtype
  norm_map' x := hT.norm_apply_of_mem_orthogonal_ker x.property

@[simp]
theorem toLinearIsometry_apply (hT : T.IsPartialIsometry) (x : T.kerᗮ) :
    hT.toLinearIsometry x = T x :=
  rfl

end IsPartialIsometry

end ContinuousLinearMap

namespace LinearIsometry

open ContinuousLinearMap

/-- Linear isometries are partial linear isometries. -/
protected theorem isPartialIsometry (f : E →ₗᵢ[𝕜] F) :
    f.toContinuousLinearMap.IsPartialIsometry :=
  IsPartialIsometry.of_adjoint_comp_self_eq_id (by simp [ContinuousLinearMap.one_def])

section extendByZero

variable {K : Submodule 𝕜 E}

section HasOrthogonalProjection

variable [K.HasOrthogonalProjection]
omit [CompleteSpace E] [CompleteSpace F]

/-- Extend a linear isometry `f : K →ₗᵢ[𝕜] F` on a subspace `K` by zero on `Kᗮ`.
The result is a partial isometry `E →L[𝕜] F`
(see `LinearIsometry.isPartialIsometry_extendByZero`). -/
@[expose]
noncomputable def extendByZero (f : K →ₗᵢ[𝕜] F) : E →L[𝕜] F :=
  f.toContinuousLinearMap ∘L K.orthogonalProjectionOnto

theorem extendByZero_apply (f : K →ₗᵢ[𝕜] F) (x : E) :
    f.extendByZero x = f (K.orthogonalProjectionOnto x) :=
  rfl

@[simp]
theorem extendByZero_apply_coe (f : K →ₗᵢ[𝕜] F) (x : K) : f.extendByZero x = f x := by
  simp [extendByZero_apply]

theorem extendByZero_apply_of_mem_orthogonal (f : K →ₗᵢ[𝕜] F) {x : E} (hx : x ∈ Kᗮ) :
    f.extendByZero x = 0 := by
  simp [extendByZero_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hx]

@[simp]
theorem ker_extendByZero (f : K →ₗᵢ[𝕜] F) : f.extendByZero.ker = Kᗮ := by
  ext x
  rw [LinearMap.mem_ker, coe_coe, extendByZero_apply, map_eq_zero_iff f f.injective,
    Submodule.orthogonalProjectionOnto_eq_zero_iff]

@[simp]
theorem range_extendByZero (f : K →ₗᵢ[𝕜] F) : f.extendByZero.range = f.toLinearMap.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨K.orthogonalProjectionOnto x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, by simp⟩

/-- Extending the restriction `f.comp K.subtypeₗᵢ` of a linear isometry `f : E →ₗᵢ[𝕜] F` to `K`
by zero is the composition of `f` with the orthogonal projection onto `K`. -/
theorem extendByZero_comp_subtypeₗᵢ (f : E →ₗᵢ[𝕜] F) :
    (f.comp K.subtypeₗᵢ).extendByZero = f.toContinuousLinearMap ∘L K.starProjection :=
  rfl

end HasOrthogonalProjection

variable [CompleteSpace K]

theorem adjoint_extendByZero (f : K →ₗᵢ[𝕜] F) :
    f.extendByZero† = K.subtypeL ∘L f.toContinuousLinearMap† := by
  simp only [extendByZero, adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto]

/-- The initial projection of `f.extendByZero` is the projection onto `K`. -/
theorem adjoint_comp_self_extendByZero (f : K →ₗᵢ[𝕜] F) :
    f.extendByZero† ∘L f.extendByZero = K.starProjection := by
  ext x
  simp [extendByZero, Submodule.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (f.toContinuousLinearMap†)]

/-- The final projection of `f.extendByZero` agrees with that of `f`. -/
theorem self_comp_adjoint_extendByZero (f : K →ₗᵢ[𝕜] F) :
    f.extendByZero ∘L f.extendByZero† = f.toContinuousLinearMap ∘L f.toContinuousLinearMap† := by
  ext y
  simp [adjoint_extendByZero, extendByZero_apply]

theorem isPartialIsometry_extendByZero (f : K →ₗᵢ[𝕜] F) : f.extendByZero.IsPartialIsometry := by
  rw [isPartialIsometry_iff_isStarProjection_adjoint_comp_self, f.adjoint_comp_self_extendByZero]
  exact isStarProjection_starProjection

end extendByZero

end LinearIsometry

namespace ContinuousLinearMap.IsPartialIsometry

variable {T : E →L[𝕜] F}

/-- Extending the linear isometry associated to a partial isometry `T` by zero recovers `T`. -/
@[simp]
theorem extendByZero_toLinearIsometry (hT : T.IsPartialIsometry) :
    hT.toLinearIsometry.extendByZero = T := by
  ext x
  rw [LinearIsometry.extendByZero_apply, toLinearIsometry_apply, ← Submodule.starProjection_apply,
    apply_starProjection_orthogonal_ker]

@[simp]
theorem range_toLinearIsometry (hT : T.IsPartialIsometry) :
    hT.toLinearIsometry.toLinearMap.range = T.range := by
  simpa using hT.toLinearIsometry.range_extendByZero.symm

/-- The range of a partial isometry is closed. -/
theorem isClosed_range (hT : T.IsPartialIsometry) : IsClosed (T.range : Set F) := by
  rw [← hT.range_toLinearIsometry, LinearMap.coe_range]
  exact hT.toLinearIsometry.isometry.isClosedEmbedding.isClosed_range

protected theorem _root_.IsStarProjection.isPartialIsometry {T : E →L[𝕜] E}
    (hT : IsStarProjection T) :
    T.IsPartialIsometry :=
  (isPartialIsometry_iff_isStarPartialIsometry T).mpr hT.isStarPartialIsometry

protected theorem _root_.LinearIsometryEquiv.isPartialIsometry (f : E ≃ₗᵢ[𝕜] F) :
    f.toLinearIsometry.toContinuousLinearMap.IsPartialIsometry :=
  f.toLinearIsometry.isPartialIsometry

end ContinuousLinearMap.IsPartialIsometry
