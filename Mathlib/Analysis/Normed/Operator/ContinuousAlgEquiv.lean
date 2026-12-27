/-
Copyright (c) 2025 Monica Omar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Continuous (star-)algebra equivalences between continuous endomorphisms are (isometrically) inner

This file shows that continuous (star-)algebra equivalences between continuous endomorphisms are
(isometrically) inner.
See `Mathlib/LinearAlgebra/GeneralLinearGroup/AlgEquiv.lean` for the non-continuous version.
The proof follows the same idea as the non-continuous version.

## TODO

* when `V = W`, we can state that the group homomorphism
  `(V →L[𝕜] V)ˣ →* ((V →L[𝕜] V) ≃A[𝕜] (V →L[𝕜] V))` is surjective,
  see `Module.End.mulSemiringActionToAlgEquiv_conjAct_surjective` for the non-continuous
  version of this.
-/

open ContinuousLinearMap ContinuousLinearEquiv

section
variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup V] [AddCommGroup W]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [Module 𝕜 V] [Module 𝕜 W] [SeparatingDual 𝕜 V] [SeparatingDual 𝕜 W]
  [ContinuousSMul 𝕜 V] [ContinuousSMul 𝕜 W]

/-- This is the continuous version of `AlgEquiv.eq_linearEquivConjAlgEquiv`. -/
public theorem ContinuousAlgEquiv.eq_continuousLinearEquivConjContinuousAlgEquiv
    (f : (V →L[𝕜] V) ≃A[𝕜] (W →L[𝕜] W)) :
    ∃ U : V ≃L[𝕜] W, f = U.conjContinuousAlgEquiv := by
  /- The proof goes as follows:
    We want to show the existence of a continuous linear equivalence `U : V ≃L[𝕜] W` such that
    `f A (U x) = U (A x)` for all `A : V →L[𝕜] V` and `x : V`.
    Assume nontriviality of `V`, and let `(u : V) ≠ 0`. Let `v` be a strong dual on `V` such that
    `v u ≠ 0` (exists since it has a separating dual).
    Let `z : W` such that `f (smulRight v u) z ≠ 0`.
    Then we construct a bijective continuous linear map `T : V →L[𝕜] W`
    given by `x ↦ f (smulRight v x) z` and so satisfies `T (A x) = f A (T x)` for all
    `A : V →L[𝕜] V` and `x : V`. So it remains to show that this map has a continuous inverse.
    Let `d` be a strong dual on `W` such that `d ((f (smulRight v u)) z) = 1` (exists since it has
    a separating dual).
    We then construct a right-inverse continuous linear map `T' : W →L[𝕜] V` given by
    `x ↦ f.symm (smulRight d x) u`.
    And so it follows that `T` is also a continuous linear equivalence. -/
  by_cases! hV : Subsingleton V
  · by_cases! hV : Subsingleton W
    · exact ⟨{ toLinearEquiv := 0 }, ext <| Subsingleton.allEq _ _⟩
    simpa using congr(f $(Subsingleton.allEq 0 1))
  simp_rw [ContinuousAlgEquiv.ext_iff, funext_iff, conjContinuousAlgEquiv_apply, ← comp_assoc,
    eq_comp_toContinuousLinearMap_symm]
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  obtain ⟨v, huv⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hu
  obtain ⟨z, hz⟩ : ∃ z : W, ¬ f (smulRight v u) z = (0 : W →L[𝕜] W) z := by
    simp_rw [← not_forall, ← ContinuousLinearMap.ext_iff, map_eq_zero_iff,
      ContinuousLinearMap.ext_iff, not_forall, smulRight_apply, zero_apply,
      smul_eq_zero_iff_left hu]
    exact ⟨u, huv⟩
  set T := applyₗ _ (.id 𝕜) z ∘L f.toContinuousAlgHom.toContinuousLinearMap ∘L
    smulRightL 𝕜 _ _ _ _ v
  have hT x : T x = f (smulRight v x) z := rfl
  have this A x : T (A x) = f A (T x) := by
    simp only [hT, ← mul_apply_eq_comp, ← map_mul]
    congr; ext; simp
  have ⟨d, hd⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hz
  have surj : Function.Surjective T := fun w ↦ ⟨f.symm (smulRight d w) u, by simp [T, this, hd]⟩
  have inj : Function.Injective T := fun x y hxy ↦ by
    have h_smul : smulRight v x = smulRight v y := by
      apply f.injective <| ContinuousLinearMap.ext fun z ↦ ?_
      obtain ⟨w, rfl⟩ := surj z
      simp [← this, hxy]
    simpa [huv.isUnit.smul_left_cancel] using congr($h_smul u)
  set Tₗ : V ≃ₗ[𝕜] W := .ofBijective T.toLinearMap ⟨inj, surj⟩
  set T' := applyₗ _ (.id 𝕜) u ∘L f.symm.toContinuousAlgHom.toContinuousLinearMap ∘L
    smulRightL 𝕜 _ _ _ _ d
  set TL : V ≃L[𝕜] W := { Tₗ with
    continuous_toFun := T.continuous
    continuous_invFun := by
      change Continuous Tₗ.symm.toLinearMap
      suffices T'.toLinearMap = Tₗ.symm from this ▸ T'.continuous
      ext; simp [← Tₗ.injective.eq_iff, T', this, hT, hd, Tₗ, LinearEquiv.ofBijective] }
  exact ⟨TL, fun A ↦ (ContinuousLinearMap.ext <| this A).symm⟩

variable (𝕜 V W) in
public theorem ContinuousLinearEquiv.conjContinuousAlgEquiv_surjective :
    Function.Surjective (conjContinuousAlgEquiv (𝕜 := 𝕜) (G := V) (H := W)) :=
  fun f ↦ f.eq_continuousLinearEquivConjContinuousAlgEquiv.imp fun _ h ↦ h.symm

end

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]

open ComplexOrder InnerProductSpace

/-- The ⋆-algebra equivalence version of
`ContinuousAlgEquiv.eq_continuousLinearEquivConjContinuousAlgEquiv`. -/
public theorem StarAlgEquiv.eq_linearIsometryEquivConjStarAlgEquiv
    (f : (V →L[𝕜] V) ≃⋆ₐ[𝕜] (W →L[𝕜] W)) :
    ∃ U : V ≃ₗᵢ[𝕜] W, f = U.conjStarAlgEquiv := by
  -- Assume nontriviality of `V`.
  by_cases! Subsingleton V
  · by_cases! Subsingleton W
    · use { toLinearEquiv := 0, norm_map' _ := by simp [Subsingleton.eq_zero (α := V)] }
      exact ext fun _ ↦ Subsingleton.allEq _ _
    simpa using congr(f $(Subsingleton.allEq 0 1))
  -- Let `u ≠ 0` be an element in `V` and let `v` be a unit vector in `V`.
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  obtain ⟨v, hv0, hv⟩ : ∃ e ≠ (0 : V), ‖e‖ = 1 := ⟨(‖u‖⁻¹ : 𝕜) • u, by simpa, norm_smul_inv_norm hu⟩
  -- There exists `w : W` such that `f (rankOne 𝕜 v v) w ≠ 0` since `v ≠ 0` and `f` is injective.
  obtain ⟨w, hw⟩ : ∃ w, ¬ f (rankOne 𝕜 v v) w = (0 : W →L[𝕜] W) w := by
    simp_rw [← not_forall, ← ContinuousLinearMap.ext_iff]
    simpa
  /- There exists a unit vector `z : W` such that `f (rankOne 𝕜 v v) z = z` since
  `f (rankOne 𝕜 e e)` is an idempotent. -/
  obtain ⟨z, hz, hfz⟩ : ∃ z : W, ‖z‖ = 1 ∧ f (rankOne 𝕜 v v) z = z := by
    refine ⟨_, norm_smul_inv_norm (𝕜 := 𝕜) hw, ?_⟩
    simp [← mul_apply_eq_comp, (isIdempotentElem_rankOne_self hv).map f |>.eq]
  /- Now we construct a linear map `T` such that `x ↦ f (rankOne 𝕜 x v) z`.
  It is clear that `f A (T x) = T (A x)` for all `A` and `x`.
  It is also clear that `T` is an isometry and surjective, which means it is also a linear isometry
  equivalence. And so we are done. -/
  let T : V →ₗ[𝕜] W :=
    { toFun x := f (rankOne 𝕜 x v) z
      map_add' := by simp
      map_smul' := by simp }
  have hT x : T x = f (rankOne 𝕜 x v) z := rfl
  have this A x : f A (T x) = T (A x) := by simp [hT, ← comp_rankOne, ← mul_def]
  have iso x y : inner 𝕜 (T x) (T y) = inner 𝕜 x y := by
    rw [hT, ← adjoint_inner_right, ← star_eq_adjoint, ← map_star, star_eq_adjoint,
      adjoint_rankOne, this]
    simp [inner_smul_right, hT, hfz, hz]
  have surj : Function.Surjective T := fun w ↦
    ⟨f.symm (rankOne 𝕜 w z) v, by simp [← this, hT, hfz, hz]⟩
  let U : V ≃ₗᵢ[𝕜] W := .ofSurjective (T.isometryOfInner iso) surj
  exact ⟨U, by simpa [StarAlgEquiv.ext_iff, ContinuousLinearMap.ext_iff, U.surjective.forall]⟩

variable (𝕜 V W) in
public theorem LinearIsometryEquiv.conjStarAlgEquiv_surjective :
    Function.Surjective (conjStarAlgEquiv (𝕜 := 𝕜) (H := V) (K := W)) :=
  fun f ↦ f.eq_linearIsometryEquivConjStarAlgEquiv.imp fun _ h ↦ h.symm

@[simp]
-- A restatement of `StarAlgEquiv.norm_map f x` for *-algebra equivalences for continuous linear
-- maps. This exists so that we can have the theorem available in `simp` for these equivalences.
public theorem StarAlgEquiv.norm_apply (f : (V →L[𝕜] V) ≃⋆ₐ[𝕜] (W →L[𝕜] W)) (x : V →L[𝕜] V) :
    ‖f x‖ = ‖x‖ := by
  obtain ⟨U, rfl⟩ := f.eq_linearIsometryEquivConjStarAlgEquiv
  simp [U.conjStarAlgEquiv_apply, -LinearIsometryEquiv.toContinuousLinearEquiv_symm]

public theorem StarAlgEquiv.isometry_clm (f : (V →L[𝕜] V) ≃⋆ₐ[𝕜] (W →L[𝕜] W)) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f f.norm_apply

/- TODO: Remove instance when the continuous functional calculus works for general `𝕜`, since
this then becomes an instance for star algebra homomorphisms between C⋆-algebras over `𝕜`. -/
public instance (priority := 100) {F : Type*} [EquivLike F (V →L[𝕜] V) (W →L[𝕜] W)]
    [AlgEquivClass F 𝕜 _ _] [StarHomClass F _ _] : ContinuousLinearMapClass F 𝕜 _ _ where
  map_continuous f :=
    (StarAlgEquiv.isometry_clm (.ofClass f : (V →L[𝕜] V) ≃⋆ₐ[𝕜] (W →L[𝕜] W))).continuous

/- TODO: Remove instance when we have `StarOrderedRing (V →L[𝕜] V)` since
this then becomes an instance from `StarRingEquivClass.instOrderIsoClass`. -/
public instance (priority := 100) {F : Type*} [EquivLike F (V →L[𝕜] V) (W →L[𝕜] W)]
    [AlgEquivClass F 𝕜 _ _] [StarHomClass F _ _] : OrderIsoClass F _ _ where
  map_le_map_iff f x y := by
    obtain ⟨U, hU⟩ := StarAlgEquiv.eq_linearIsometryEquivConjStarAlgEquiv (.ofClass f)
    have this a : f a = U.conjStarAlgEquiv a := by simpa using! congr($hU a)
    simp_rw [le_def, ← _root_.map_sub, ← isPositive_toLinearMap_iff, this]
    exact LinearMap.isPositive_linearIsometryEquiv_conj_iff U
