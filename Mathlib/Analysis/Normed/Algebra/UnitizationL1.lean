/-
Copyright (c) 2024 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Analysis.Normed.Lp.ProdLp

set_option doc.verso.suggestions false

/-! # Unitization equipped with the $`L^1` norm

In another file, the `Unitization 𝕜 A` of a non-unital normed `𝕜`-algebra `A` is equipped with the
norm inherited as the pullback via a map (closely related to) the left-regular representation of the
algebra on itself (see `Unitization.instNormedRing`).

However, this construction is only valid (and an isometry) when `A` is a `RegularNormedAlgebra`.
Sometimes it is useful to consider the unitization of a non-unital algebra with the $`L^1` norm
instead. This file provides that norm on the type synonym `WithLp 1 (Unitization 𝕜 A)`, along
with the algebra isomorphism between `Unitization 𝕜 A` and `WithLp 1 (Unitization 𝕜 A)`.
Note that `TrivSqZeroExt` is also equipped with the $`L^1` norm in the analogous way, but it is
registered as an instance without the type synonym.

One application of this is a straightforward proof that the quasispectrum of an element in a
non-unital Banach algebra is compact, which can be established by passing to the unitization.
-/

@[expose] public section

variable (𝕜 A : Type*) [NormedField 𝕜] [NonUnitalNormedRing A]
variable [NormedSpace 𝕜 A]

namespace WithLp

open Unitization

/-- The natural map between `Unitization 𝕜 A` and `𝕜 × A`, transferred to their `WithLp 1`
synonyms. -/
noncomputable def unitizationAddEquivProd : WithLp 1 (Unitization 𝕜 A) ≃+ WithLp 1 (𝕜 × A) :=
  (WithLp.linearEquiv 1 𝕜 (Unitization 𝕜 A)).toAddEquiv.trans <|
    (addEquiv 𝕜 A).trans (WithLp.linearEquiv 1 𝕜 (𝕜 × A)).symm.toAddEquiv

@[deprecated (since := "2026-12-21")]
alias unitization_addEquiv_prod := unitizationAddEquivProd

noncomputable instance instUnitizationNormedAddCommGroup :
    NormedAddCommGroup (WithLp 1 (Unitization 𝕜 A)) :=
  NormedAddCommGroup.induced (WithLp 1 (Unitization 𝕜 A)) (WithLp 1 (𝕜 × A))
    (unitizationAddEquivProd 𝕜 A) (AddEquiv.injective _)

/-- Bundle `WithLp.unitizationAddEquivProd` as a `UniformEquiv`. -/
noncomputable def uniformEquiv_unitization_addEquiv_prod :
    WithLp 1 (Unitization 𝕜 A) ≃ᵤ WithLp 1 (𝕜 × A) :=
  { unitizationAddEquivProd 𝕜 A with
    uniformContinuous_invFun := uniformContinuous_comap' uniformContinuous_id
    uniformContinuous_toFun := uniformContinuous_iff_le_comap.mpr le_rfl }

instance instCompleteSpace [CompleteSpace 𝕜] [CompleteSpace A] :
    CompleteSpace (WithLp 1 (Unitization 𝕜 A)) :=
  completeSpace_congr (uniformEquiv_unitization_addEquiv_prod 𝕜 A).isUniformEmbedding |>.mpr
    inferInstance

variable {𝕜 A}

open ENNReal in
lemma unitization_norm_def (x : WithLp 1 (Unitization 𝕜 A)) :
    ‖x‖ = ‖(ofLp x).fst‖ + ‖(ofLp x).snd‖ := calc
  ‖x‖ = (‖(ofLp x).fst‖ ^ (1 : ℝ≥0∞).toReal +
      ‖(ofLp x).snd‖ ^ (1 : ℝ≥0∞).toReal) ^ (1 / (1 : ℝ≥0∞).toReal) :=
    prod_norm_eq_add (by simp : 0 < (1 : ℝ≥0∞).toReal) _
  _ = ‖(ofLp x).fst‖ + ‖(ofLp x).snd‖ := by simp

lemma unitization_nnNorm_def (x : WithLp 1 (Unitization 𝕜 A)) :
    ‖x‖₊ = ‖(ofLp x).fst‖₊ + ‖(ofLp x).snd‖₊ :=
  Nonneg.ext <| unitization_norm_def x

@[deprecated (since := "2026-10-31")] alias unitization_nnnorm_def := unitization_nnNorm_def

lemma unitization_eNorm_def (x : WithLp 1 (Unitization 𝕜 A)) :
    ‖x‖ₑ = ‖(ofLp x).fst‖ₑ + ‖(ofLp x).snd‖ₑ := by
  simp [eNorm_eq_nnNorm, unitization_nnNorm_def]

@[simp]
lemma unitization_norm_inr (x : A) : ‖toLp 1 (x : Unitization 𝕜 A)‖ = ‖x‖ := by
  simp [unitization_norm_def]

@[simp]
lemma unitization_nnNorm_inr (x : A) : ‖toLp 1 (x : Unitization 𝕜 A)‖₊ = ‖x‖₊ := by
  simp [unitization_nnNorm_def]

@[deprecated (since := "2026-10-31")] alias unitization_nnnorm_inr := unitization_nnNorm_inr

@[simp]
lemma unitization_eNorm_inr (x : A) : ‖toLp 1 (x : Unitization 𝕜 A)‖ₑ = ‖x‖ₑ := by
  simp [eNorm_eq_nnNorm]

lemma unitization_isometry_inr : Isometry fun x : A ↦ toLp 1 (x : Unitization 𝕜 A) :=
  AddMonoidHomClass.isometry_of_norm
    ((WithLp.linearEquiv 1 𝕜 (Unitization 𝕜 A)).symm.comp <| Unitization.inrHom 𝕜 𝕜 A)
    unitization_norm_inr

variable [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

instance instUnitizationRing : Ring (WithLp 1 (Unitization 𝕜 A)) :=
  (WithLp.equiv 1 (Unitization 𝕜 A)).ring

@[simp]
lemma unitization_mul (x y : WithLp 1 (Unitization 𝕜 A)) : ofLp (x * y) = ofLp x * ofLp y := rfl

instance {R : Type*} [CommSemiring R] [Algebra R 𝕜] [DistribMulAction R A] [IsScalarTower R 𝕜 A] :
    Algebra R (WithLp 1 (Unitization 𝕜 A)) :=
  (WithLp.equiv 1 (Unitization 𝕜 A)).algebra R

@[simp]
lemma unitization_ofLp_one : ofLp (1 : WithLp 1 (Unitization 𝕜 A)) = 1 := rfl

@[simp]
lemma unitization_toLp_one : toLp 1 (1 : Unitization 𝕜 A) = 1 := rfl

instance : NormOneClass (WithLp 1 (Unitization 𝕜 A)) where
  norm_one := by simp [unitization_norm_def]

@[simp]
lemma unitization_algebraMap (r : 𝕜) :
    ofLp (algebraMap 𝕜 (WithLp 1 (Unitization 𝕜 A)) r) = algebraMap 𝕜 (Unitization 𝕜 A) r := rfl

/-- `equiv` bundled as an algebra isomorphism with `Unitization 𝕜 A`. -/
@[simps! -isSimp apply symm_apply symm_apply_ofLp]
def unitizationAlgEquiv (R : Type*) [CommSemiring R] [Algebra R 𝕜] [DistribMulAction R A]
    [IsScalarTower R 𝕜 A] : WithLp 1 (Unitization 𝕜 A) ≃ₐ[R] Unitization 𝕜 A where
  __ := WithLp.linearEquiv _ R _
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

attribute [simp] unitizationAlgEquiv_apply unitizationAlgEquiv_symm_apply

noncomputable instance instUnitizationNormedRing : NormedRing (WithLp 1 (Unitization 𝕜 A)) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le x y := by
    simp_rw [unitization_norm_def, add_mul, mul_add, unitization_mul, fst_mul, snd_mul]
    rw [add_assoc, add_assoc]
    grw [norm_mul_le, norm_add_le, norm_smul, norm_add_le, norm_smul, norm_mul_le]
    congr! 3
    exact mul_comm ..

noncomputable instance instUnitizationNormedAlgebra :
    NormedAlgebra 𝕜 (WithLp 1 (Unitization 𝕜 A)) where
  norm_smul_le r x := by
    simp_rw [unitization_norm_def, ofLp_smul, fst_smul, snd_smul, norm_smul, mul_add]
    exact le_rfl

instance [HasSummableGeomSeries A] :
    HasSummableGeomSeries (WithLp 1 (Unitization 𝕜 A)) := by
  /- Take `x = (r, a) : Unitization 𝕜 A` with `‖x‖ = ‖r‖ + ‖a‖ < 1`.
  Then `‖r‖ < 1`, so `r ≠ 1`, and `‖b‖ < 1` where `b := (1 - r)⁻¹ • a`. By hypothesis, `-b` is
  quasiregular, so `1 - ↑b` is invertible in `Unitization 𝕜 A`. But then
  `1 - x = (1 - r) • (1 - ↑b)` is invertible. -/
  rw [hasSummableGeomSeries_iff_isUnit]
  intro x hx₁
  let (eq := hx) (r, a) := (ofLp x).toProd
  have hra_norm : ‖r‖ + ‖a‖ < 1 := by simpa [hx, unitization_norm_def] using hx₁
  have ha : ‖a‖ < ‖1 - r‖ := by linarith [norm_sub_norm_le 1 r, norm_one (α := 𝕜)]
  have hr : 0 < ‖1 - r‖ := (norm_nonneg a).trans_lt ha
  have hr₁ : 1 - r ≠ 0 := norm_pos_iff.mp hr
  have key : IsQuasiregular (-((1 - r)⁻¹ • a)) :=
    .of_norm_lt_one <| by rwa [norm_neg, norm_smul, norm_inv, inv_mul_lt_one₀ hr]
  rw [← isUnit_map_iff (unitizationAlgEquiv 𝕜)]
  convert key.isUnit' 𝕜 |>.smul <| Units.mk0 (1 - r) hr₁
  ext <;> simp [hx, smul_inv_smul₀, hr₁]

end WithLp
