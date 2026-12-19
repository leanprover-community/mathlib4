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

This file defines partial isometries `T : E →L[𝕜] F` between (potentially distinct) inner product
spaces `E` and `F`, i.e. continuous linear maps which are isometric on the orthogonal complement
`(ker T)ᗮ` of their kernel.

## Main definitions

- `ContinuousLinearMap.IsPartialIsometry`: the predicate `∀ x ∈ (ker T)ᗮ, ‖T x‖ = ‖x‖`.
- `ContinuousLinearMap.IsPartialIsometry.toLinearIsometry`: the restriction of a partial isometry
  `T` to its initial space `(ker T)ᗮ`, as a linear isometry.
- `LinearIsometry.extendByZero`: the partial isometry formed by extending a linear isometry
  `f : K →ₗᵢ[𝕜] F` on a subspace `K` admitting an orthogonal projection by zero on `Kᗮ`.
- `LinearIsometryEquiv.extendByZero`: the partial isometry formed by extending a linear isometry
  equivalence `e : K ≃ₗᵢ[𝕜] L` between subspaces by zero on `Kᗮ`.
- `ContinuousLinearMap.IsPartialIsometry.toLinearIsometryEquiv`: a partial isometry `T`, as a linear
  isometry equivalence from `(ker T)ᗮ` to `range T`.

## Main statements

- `ContinuousLinearMap.isPartialIsometry_iff_self_comp_adjoint_comp_self`: between Hilbert spaces,
  `T` is a partial isometry if and only if `T ∘L T† ∘L T = T`.
- `ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry`: for `T : E →L[𝕜] E` on a
  Hilbert space, this agrees with `IsStarPartialIsometry T`.
- `ContinuousLinearMap.isPartialIsometry_tfae`: `T` is a partial isometry if and only if `T† ∘L T`
  (or `T ∘L T†`) is a star projection, if and only if it is an idempotent, if and only if it is the
  projection onto `(ker T)ᗮ` (resp. `(ker T†)ᗮ`).
- `ContinuousLinearMap.IsPartialIsometry.eq_zero_or_norm_eq_one`: a partial isometry is either `0`
  or has norm `1`.
- `ContinuousLinearMap.IsPartialIsometry.adjoint_comp_self_eq_starProjection`: the initial
  projection `T† ∘L T` is the projection onto `(ker T)ᗮ`.
- `ContinuousLinearMap.IsPartialIsometry.isClosed_range`: a partial isometry has closed range.
- `LinearIsometryEquiv.adjoint_extendByZero`: the adjoint of `e.extendByZero` is
  `e.symm.extendByZero`.
- `ContinuousLinearMap.IsPartialIsometry.extendByZero_toLinearIsometryEquiv`: every partial isometry
  on a Hilbert space is the extension by zero of a linear isometry equivalence between subspaces.

## Implementation notes

The predicate `ContinuousLinearMap.IsPartialIsometry T` is similar to `IsStarPartialIsometry T` for
a continuous linear map `T : E →L[𝕜] E` acting on a Hilbert space `E`. However, when `E ≠ F`, the
adjoint is no longer a star operation and composition is no longer a multiplication, and thus
`IsStarPartialIsometry T` is no longer defined.

The current definition `∀ x ∈ (ker T)ᗮ, ‖T x‖ = ‖x‖` was chosen over `T ∘L T† ∘L T = T` as it
doesn't require completeness. It does allow some non-zero maps with `T.kerᗮ = ⊥` to be partial
isometries, as on an incomplete space `T.kerᗮ = ⊥` doesn't force `T.ker = ⊤` and thus `T = 0`.

-/

public section

open scoped InnerProduct

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace ContinuousLinearMap

/-- A continuous linear map `T : E →L[𝕜] F` between inner product spaces is a *partial isometry*
when it is isometric on the orthogonal complement `(ker T)ᗮ` of its kernel.

When `E` and `F` are Hilbert spaces, this is equivalent to `T ∘L T† ∘L T = T`
(see `isPartialIsometry_iff_self_comp_adjoint_comp_self`) and to `T† ∘L T` being a star projection
(see `isPartialIsometry_iff_isStarProjection_adjoint_comp_self`). -/
protected def IsPartialIsometry (T : E →L[𝕜] F) : Prop := ∀ x ∈ T.kerᗮ, ‖T x‖ = ‖x‖

variable {T : E →L[𝕜] F}

theorem isPartialIsometry_iff : T.IsPartialIsometry ↔ ∀ x ∈ T.kerᗮ, ‖T x‖ = ‖x‖ := .rfl

@[simp]
theorem isPartialIsometry_neg_iff : (-T).IsPartialIsometry ↔ T.IsPartialIsometry := by
  simp [isPartialIsometry_iff]

namespace IsPartialIsometry

protected alias ⟨_, neg⟩ := isPartialIsometry_neg_iff

/-- A partial isometry is isometric on its initial space `(ker T)ᗮ`. -/
theorem norm_apply_of_mem_orthogonal_ker (hT : T.IsPartialIsometry) {x : E} (hx : x ∈ T.kerᗮ) :
    ‖T x‖ = ‖x‖ :=
  hT x hx

variable (𝕜 E F) in
@[simp]
protected theorem zero : (0 : E →L[𝕜] F).IsPartialIsometry := by
  simp [isPartialIsometry_iff]

variable (𝕜 E) in
@[simp]
protected theorem id : (ContinuousLinearMap.id 𝕜 E).IsPartialIsometry :=
  fun _ _ ↦ rfl

variable (𝕜 E) in
@[simp]
protected theorem one : (1 : E →L[𝕜] E).IsPartialIsometry :=
  IsPartialIsometry.id 𝕜 E

protected theorem smul (hT : T.IsPartialIsometry) {c : 𝕜} (hc : ‖c‖ = 1) :
    (c • T).IsPartialIsometry := by
  have hc₀ : c ≠ 0 := norm_ne_zero_iff.mp (by simp [hc])
  intro x hx
  rw [toLinearMap_smul, LinearMap.ker_smul _ _ hc₀] at hx
  simp [norm_smul, hc, hT x hx]

protected theorem comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    {S : F →L[𝕜] G} (hS : S.IsPartialIsometry) (hT : T.IsPartialIsometry)
    (h : T.range ≤ S.kerᗮ) : (S ∘L T).IsPartialIsometry := by
  intro x hx
  have hx' : x ∈ T.kerᗮ := Submodule.orthogonal_le (fun y hy ↦ by simp_all) hx
  exact (hS.norm_apply_of_mem_orthogonal_ker (h ⟨x, rfl⟩)).trans
    (hT.norm_apply_of_mem_orthogonal_ker hx')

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

/-- A partial isometry preserves inner products on its initial space `(ker T)ᗮ`. -/
theorem inner_apply_apply_of_mem_orthogonal_ker (hT : T.IsPartialIsometry) {x y : E}
    (hx : x ∈ T.kerᗮ) (hy : y ∈ T.kerᗮ) : inner 𝕜 (T x) (T y) = inner 𝕜 x y :=
  hT.toLinearIsometry.inner_map_map ⟨x, hx⟩ ⟨y, hy⟩

end IsPartialIsometry

/-! ### Partial isometries between Hilbert spaces -/

section Complete

variable [CompleteSpace E] [CompleteSpace F]

namespace IsPartialIsometry

/-- The initial projection `T† ∘L T` of a partial isometry is the projection onto `(ker T)ᗮ`. -/
theorem adjoint_comp_self_eq_starProjection (hT : T.IsPartialIsometry) :
    T† ∘L T = T.kerᗮ.starProjection := by
  ext x
  refine ext_inner_right 𝕜 fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left, ← T.apply_starProjection_orthogonal_ker x,
    ← T.apply_starProjection_orthogonal_ker y,
    hT.inner_apply_apply_of_mem_orthogonal_ker (by simp) (by simp)]
  simp [inner_sub_right, Submodule.starProjection_inner_eq_zero]

theorem self_comp_adjoint_comp_self (hT : T.IsPartialIsometry) : T ∘L T† ∘L T = T := by
  rw [hT.adjoint_comp_self_eq_starProjection]
  ext x
  exact T.apply_starProjection_orthogonal_ker x

theorem adjoint_comp_self_comp_adjoint (hT : T.IsPartialIsometry) : T† ∘L T ∘L T† = T† := by
  simpa [adjoint_comp, comp_assoc] using congr($(hT.self_comp_adjoint_comp_self)†)

theorem of_adjoint_comp_self_eq_starProjection (h : T† ∘L T = T.kerᗮ.starProjection) :
    T.IsPartialIsometry := by
  intro x hx
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    apply_norm_sq_eq_inner_adjoint_left, h, Submodule.starProjection_eq_self_iff.mpr hx,
    inner_self_eq_norm_sq]

end IsPartialIsometry

/-- Between Hilbert spaces, `T` is a partial isometry if and only if its initial projection
`T† ∘L T` is the projection onto `(ker T)ᗮ`. -/
theorem isPartialIsometry_iff_adjoint_comp_self_eq_starProjection :
    T.IsPartialIsometry ↔ T† ∘L T = T.kerᗮ.starProjection :=
  ⟨IsPartialIsometry.adjoint_comp_self_eq_starProjection,
    IsPartialIsometry.of_adjoint_comp_self_eq_starProjection⟩

theorem isPartialIsometry_iff_isStarProjection_adjoint_comp_self :
    T.IsPartialIsometry ↔ IsStarProjection (T† ∘L T) := by
  refine ⟨fun hT ↦ hT.adjoint_comp_self_eq_starProjection ▸ isStarProjection_starProjection,
    fun hT ↦ ?_⟩
  obtain ⟨K, _, h⟩ := isStarProjection_iff_eq_starProjection.mp hT
  rw [isPartialIsometry_iff_adjoint_comp_self_eq_starProjection]
  simp [← T.ker_adjoint_comp_self, h]

namespace IsPartialIsometry

theorem isStarProjection_adjoint_comp_self (hT : T.IsPartialIsometry) :
    IsStarProjection (T† ∘L T) :=
  isPartialIsometry_iff_isStarProjection_adjoint_comp_self.mp hT

theorem of_self_comp_adjoint_comp_self (h : T ∘L T† ∘L T = T) : T.IsPartialIsometry :=
  isPartialIsometry_iff_isStarProjection_adjoint_comp_self.mpr
    ⟨by rw [IsIdempotentElem, mul_def, comp_assoc, h], T.isPositive_adjoint_comp_self.isSelfAdjoint⟩

protected theorem adjoint (hT : T.IsPartialIsometry) : T†.IsPartialIsometry := by
  simp [of_self_comp_adjoint_comp_self, hT.adjoint_comp_self_comp_adjoint]

theorem isStarProjection_self_comp_adjoint (hT : T.IsPartialIsometry) :
    IsStarProjection (T ∘L T†) := by
  simpa using hT.adjoint.isStarProjection_adjoint_comp_self

theorem comp_eq_zero_iff {G : Type*} [TopologicalSpace G] [AddCommGroup G] [Module 𝕜 G]
    (hT : T.IsPartialIsometry) {S : G →L[𝕜] E} : T ∘L S = 0 ↔ T† ∘L T ∘L S = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  simpa [← comp_assoc, hT.self_comp_adjoint_comp_self] using congr(T ∘L $h)

theorem of_adjoint_comp_self_eq_id (h : T† ∘L T = .id 𝕜 E) : T.IsPartialIsometry := by
  simp [of_self_comp_adjoint_comp_self, h]

theorem of_self_comp_adjoint_eq_id (h : T ∘L T† = .id 𝕜 F) : T.IsPartialIsometry := by
  simp [of_self_comp_adjoint_comp_self, ← comp_assoc, h]

theorem eq_zero_or_norm_eq_one (hT : T.IsPartialIsometry) : T = 0 ∨ ‖T‖ = 1 := by
  rcases hT.isStarProjection_adjoint_comp_self.eq_zero_or_norm_eq_one with h | h
  · exact .inl (adjoint_comp_self_eq_zero_iff.mp h)
  · rw [norm_adjoint_comp_self, mul_self_eq_one_iff] at h
    grind [norm_nonneg]

theorem norm_le (hT : T.IsPartialIsometry) : ‖T‖ ≤ 1 := by
  grind [hT.eq_zero_or_norm_eq_one, norm_zero]

theorem norm_eq_one_iff (hT : T.IsPartialIsometry) : ‖T‖ = 1 ↔ T ≠ 0 := by
  grind [hT.eq_zero_or_norm_eq_one, norm_eq_zero]

/-- The final projection `T ∘L T†` of a partial isometry is the projection onto `(ker T†)ᗮ`. -/
theorem self_comp_adjoint_eq_starProjection (hT : T.IsPartialIsometry) :
    T ∘L T† = (T†).kerᗮ.starProjection := by
  simpa using hT.adjoint.adjoint_comp_self_eq_starProjection

omit [CompleteSpace F] in
@[simp]
theorem range_toLinearIsometry (hT : T.IsPartialIsometry) :
    hT.toLinearIsometry.toLinearMap.range = T.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨T.kerᗮ.starProjection x, by simp⟩, T.apply_starProjection_orthogonal_ker x⟩

omit [CompleteSpace F] in
/-- The range of a partial isometry is closed. -/
theorem isClosed_range (hT : T.IsPartialIsometry) : IsClosed (T.range : Set F) := by
  rw [← hT.range_toLinearIsometry, LinearMap.coe_range]
  exact hT.toLinearIsometry.isometry.isClosedEmbedding.isClosed_range

end IsPartialIsometry

/-- Between Hilbert spaces, `T` is a partial isometry if and only if `T ∘L T† ∘L T = T`. -/
theorem isPartialIsometry_iff_self_comp_adjoint_comp_self :
    T.IsPartialIsometry ↔ T ∘L T† ∘L T = T :=
  ⟨IsPartialIsometry.self_comp_adjoint_comp_self, IsPartialIsometry.of_self_comp_adjoint_comp_self⟩

/-- Between Hilbert spaces, a symmetric operator `T` is a partial isometry if and only if
`T ∘L T ∘L T = T`. -/
theorem _root_.LinearMap.IsSymmetric.isPartialIsometry_iff_self_comp_self_comp_self
    {T : E →L[𝕜] E} (hS : (T : E →ₗ[𝕜] E).IsSymmetric) :
    T.IsPartialIsometry ↔ T ∘L T ∘L T = T := by
  rw [isPartialIsometry_iff_self_comp_adjoint_comp_self, hS.isSelfAdjoint.adjoint_eq]

@[simp]
theorem isPartialIsometry_adjoint_iff : T†.IsPartialIsometry ↔ T.IsPartialIsometry :=
  ⟨fun hT ↦ by simpa using hT.adjoint, .adjoint⟩

theorem isPartialIsometry_iff_isStarPartialIsometry (T : E →L[𝕜] E) :
    T.IsPartialIsometry ↔ IsStarPartialIsometry T := by
  rw [isPartialIsometry_iff_self_comp_adjoint_comp_self, isStarPartialIsometry_iff,
    star_eq_adjoint, mul_def, mul_def, comp_assoc]

theorem isPartialIsometry_iff_isStarProjection_self_comp_adjoint :
    T.IsPartialIsometry ↔ IsStarProjection (T ∘L T†) := by
  simpa using isPartialIsometry_iff_isStarProjection_adjoint_comp_self (T := T†)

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
  tfae_have 1 ↔ 3 := isPartialIsometry_iff_self_comp_adjoint_comp_self
  tfae_have 2 ↔ 4 := by rw [isPartialIsometry_iff_self_comp_adjoint_comp_self, adjoint_adjoint]
  tfae_have 1 ↔ 5 := isPartialIsometry_iff_isStarProjection_adjoint_comp_self
  tfae_have 1 ↔ 6 := isPartialIsometry_iff_isStarProjection_self_comp_adjoint
  tfae_have 5 ↔ 7 := by
    simp [isStarProjection_iff, T.isPositive_adjoint_comp_self.isSelfAdjoint]
  tfae_have 6 ↔ 8 := by
    simp [isStarProjection_iff, T.isPositive_self_comp_adjoint.isSelfAdjoint]
  tfae_have 1 ↔ 9 := isPartialIsometry_iff_adjoint_comp_self_eq_starProjection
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

protected theorem _root_.IsStarProjection.isPartialIsometry {T : E →L[𝕜] E}
    (hT : IsStarProjection T) : T.IsPartialIsometry :=
  (isPartialIsometry_iff_isStarPartialIsometry T).mpr hT.isStarPartialIsometry

end Complete

end ContinuousLinearMap

/-! ### Partial isometries from linear isometries -/

namespace LinearIsometry

open ContinuousLinearMap

protected theorem isPartialIsometry (f : E →ₗᵢ[𝕜] F) :
    f.toContinuousLinearMap.IsPartialIsometry :=
  fun x _ ↦ f.norm_map x

variable {K : Submodule 𝕜 E}

section HasOrthogonalProjection

variable [K.HasOrthogonalProjection]

/-- The partial isometry formed by extending a linear isometry `f : K →ₗᵢ[𝕜] F` on a subspace `K`
by zero on `Kᗮ`. -/
@[expose]
noncomputable def extendByZero (f : K →ₗᵢ[𝕜] F) : E →L[𝕜] F :=
  f.toContinuousLinearMap ∘L K.orthogonalProjectionOnto

theorem extendByZero_apply (f : K →ₗᵢ[𝕜] F) (x : E) :
    f.extendByZero x = f (K.orthogonalProjectionOnto x) :=
  rfl

@[simp]
theorem extendByZero_apply_coe (f : K →ₗᵢ[𝕜] F) (x : K) : f.extendByZero x = f x := by
  simp [extendByZero_apply]

@[simp]
theorem extendByZero_comp_subtypeL (f : K →ₗᵢ[𝕜] F) :
    f.extendByZero ∘L K.subtypeL = f.toContinuousLinearMap := by
  ext
  simp

@[simp]
theorem norm_extendByZero_apply (f : K →ₗᵢ[𝕜] F) (x : E) :
    ‖f.extendByZero x‖ = ‖K.orthogonalProjectionOnto x‖ := by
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

theorem isPartialIsometry_extendByZero (f : K →ₗᵢ[𝕜] F) : f.extendByZero.IsPartialIsometry := by
  intro x hx
  rw [ker_extendByZero, Submodule.orthogonal_orthogonal] at hx
  simp [Submodule.starProjection_eq_self_iff.mpr hx]

variable (K) in
@[simp]
theorem extendByZero_subtypeₗᵢ : K.subtypeₗᵢ.extendByZero = K.starProjection :=
  rfl

theorem extendByZero_comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    (g : F →ₗᵢ[𝕜] G) (f : K →ₗᵢ[𝕜] F) :
    (g.comp f).extendByZero = g.toContinuousLinearMap ∘L f.extendByZero :=
  rfl

@[simp]
theorem extendByZero_inj {f g : K →ₗᵢ[𝕜] F} : f.extendByZero = g.extendByZero ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext x
  simpa using congr($h x)

end HasOrthogonalProjection

section Complete

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace K]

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

end Complete

end LinearIsometry

/-! ### Partial isometries from linear isometry equivalences -/

namespace LinearIsometryEquiv

open ContinuousLinearMap

protected theorem isPartialIsometry (f : E ≃ₗᵢ[𝕜] F) :
    f.toLinearIsometry.toContinuousLinearMap.IsPartialIsometry :=
  f.toLinearIsometry.isPartialIsometry

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  {K : Submodule 𝕜 E} {L : Submodule 𝕜 F} {M : Submodule 𝕜 G}

section HasOrthogonalProjection

variable [K.HasOrthogonalProjection]

/-- The partial isometry formed by extending a linear isometry equivalence `e : K ≃ₗᵢ[𝕜] L` between
subspaces `K` of `E` and `L` of `F` by zero on `Kᗮ`. -/
@[expose]
noncomputable def extendByZero (e : K ≃ₗᵢ[𝕜] L) : E →L[𝕜] F :=
  (L.subtypeₗᵢ.comp e.toLinearIsometry).extendByZero

theorem extendByZero_apply (e : K ≃ₗᵢ[𝕜] L) (x : E) :
    e.extendByZero x = e (K.orthogonalProjectionOnto x) :=
  rfl

@[simp]
theorem extendByZero_apply_coe (e : K ≃ₗᵢ[𝕜] L) (x : K) : e.extendByZero x = e x := by
  simp [extendByZero_apply]

theorem isPartialIsometry_extendByZero (e : K ≃ₗᵢ[𝕜] L) : e.extendByZero.IsPartialIsometry :=
  LinearIsometry.isPartialIsometry_extendByZero _

@[simp]
theorem ker_extendByZero (e : K ≃ₗᵢ[𝕜] L) : e.extendByZero.ker = Kᗮ :=
  LinearIsometry.ker_extendByZero _

@[simp]
theorem range_extendByZero (e : K ≃ₗᵢ[𝕜] L) : e.extendByZero.range = L := by
  refine le_antisymm ?_ fun y hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩
  rintro _ ⟨x, rfl⟩
  exact (e (K.orthogonalProjectionOnto x)).property

variable (K) in
/-- Extending the identity of `K` by zero gives the orthogonal projection onto `K`. -/
@[simp]
theorem extendByZero_refl : (LinearIsometryEquiv.refl 𝕜 K).extendByZero = K.starProjection :=
  rfl

theorem extendByZero_trans [L.HasOrthogonalProjection] (e : K ≃ₗᵢ[𝕜] L) (e' : L ≃ₗᵢ[𝕜] M) :
    (e.trans e').extendByZero = e'.extendByZero ∘L e.extendByZero := by
  ext x
  simp [extendByZero_apply _ x]

@[simp]
theorem extendByZero_symm_comp_extendByZero [L.HasOrthogonalProjection] (e : K ≃ₗᵢ[𝕜] L) :
    e.symm.extendByZero ∘L e.extendByZero = K.starProjection := by
  rw [← extendByZero_trans, self_trans_symm, extendByZero_refl]

@[simp]
theorem extendByZero_comp_extendByZero_symm [L.HasOrthogonalProjection] (e : K ≃ₗᵢ[𝕜] L) :
    e.extendByZero ∘L e.symm.extendByZero = L.starProjection := by
  rw [← extendByZero_trans, symm_trans_self, extendByZero_refl]

end HasOrthogonalProjection

section Complete

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace K] [CompleteSpace L]

@[simp]
theorem adjoint_extendByZero (e : K ≃ₗᵢ[𝕜] L) : e.extendByZero† = e.symm.extendByZero := by
  symm
  rw [eq_adjoint_iff]
  intro y x
  have h := e.inner_map_map (e.symm (L.orthogonalProjectionOnto y)) (K.orthogonalProjectionOnto x)
  rw [e.apply_symm_apply] at h
  simpa [extendByZero_apply] using h.symm

/-- The initial projection of `e.extendByZero` is the projection onto `K`. -/
theorem adjoint_comp_self_extendByZero (e : K ≃ₗᵢ[𝕜] L) :
    e.extendByZero† ∘L e.extendByZero = K.starProjection := by
  simp

/-- The final projection of `e.extendByZero` is the projection onto `L`. -/
theorem self_comp_adjoint_extendByZero (e : K ≃ₗᵢ[𝕜] L) :
    e.extendByZero ∘L e.extendByZero† = L.starProjection := by
  simp

end Complete

end LinearIsometryEquiv

namespace ContinuousLinearMap.IsPartialIsometry

variable [CompleteSpace E] {T : E →L[𝕜] F}

/-- Extending the linear isometry associated to a partial isometry `T` by zero recovers `T`. -/
@[simp]
theorem extendByZero_toLinearIsometry (hT : T.IsPartialIsometry) :
    hT.toLinearIsometry.extendByZero = T := by
  ext x
  rw [LinearIsometry.extendByZero_apply, toLinearIsometry_apply, ← Submodule.starProjection_apply,
    apply_starProjection_orthogonal_ker]

/-- A partial isometry `T`, as a linear isometry equivalence from its initial space `(ker T)ᗮ` to
its final space `range T`. -/
noncomputable def toLinearIsometryEquiv (hT : T.IsPartialIsometry) : T.kerᗮ ≃ₗᵢ[𝕜] T.range :=
  hT.toLinearIsometry.equivRange.trans (.ofEq _ _ hT.range_toLinearIsometry)

@[simp]
theorem coe_toLinearIsometryEquiv_apply (hT : T.IsPartialIsometry) (x : T.kerᗮ) :
    (hT.toLinearIsometryEquiv x : F) = T x := by
  rfl

/-- Extending the linear isometry equivalence associated to a partial isometry `T` by zero
recovers `T`. -/
@[simp]
theorem extendByZero_toLinearIsometryEquiv (hT : T.IsPartialIsometry) :
    hT.toLinearIsometryEquiv.extendByZero = T :=
  hT.extendByZero_toLinearIsometry

end ContinuousLinearMap.IsPartialIsometry
