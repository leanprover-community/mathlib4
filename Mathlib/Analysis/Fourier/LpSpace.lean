/-
Copyright (c) 2025 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The Fourier transform on $L^p$

In this file we define the Fourier transform on $L^2$ as a linear isometry equivalence.

## Main definitions

* `MeasureTheory.Lp.fourierTransformₗᵢ`: The Fourier transform on $L^2$ as a linear isometry
  equivalence.

## Main statements

* `SchwartzMap.toLp_fourier_eq`: The Fourier transform on `𝓢(E, F)` agrees with the Fourier
  transform on $L^2$.
* `MeasureTheory.Lp.fourier_toTemperedDistribution_eq`: The Fourier transform on $L^2$ agrees with
  the Fourier transform on `𝓢'(E, F)`.
-/

@[expose] public section

noncomputable section

section FourierTransform

variable {E F : Type*}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open SchwartzMap MeasureTheory FourierTransform

open scoped ComplexInnerProductSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace MeasureTheory.Lp

variable (E F) in
/-- The Fourier transform on `L2` as a linear isometry equivalence. -/
@[wikidata Q6520159]
def fourierTransformₗᵢ : (Lp F 2 (volume : Measure E)) ≃ₗᵢ[ℂ] (Lp F 2 (volume : Measure E)) :=
  (fourierEquiv ℂ 𝓢(E, F)).extendOfIsometry
    (toLpCLM ℂ (E := E) F 2 volume) (toLpCLM ℂ (E := E) F 2 volume)
    -- Not explicitly stating the measure as being the volume causes time-outs in the proofs below
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    norm_fourier_toL2_eq

instance instFourierTransform :
    FourierTransform (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) where
  fourier := fourierTransformₗᵢ E F

instance instFourierAdd :
    FourierAdd (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) where
  fourier_add := (fourierTransformₗᵢ E F).map_add

instance instFourierSMul :
    FourierSMul ℂ (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) where
  fourier_smul := (fourierTransformₗᵢ E F).map_smul

instance instContinuousFourier :
    ContinuousFourier (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) where
  continuous_fourier := (fourierTransformₗᵢ E F).continuous

instance instFourierTransformInv :
    FourierTransformInv (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) where
  fourierInv := (fourierTransformₗᵢ E F).symm

instance instFourierInvAdd :
    FourierInvAdd (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) where
  fourierInv_add := (fourierTransformₗᵢ E F).symm.map_add

instance instFourierInvSMul :
    FourierInvSMul ℂ (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) where
  fourierInv_smul := (fourierTransformₗᵢ E F).symm.map_smul

instance instContinuousFourierInv :
    ContinuousFourierInv (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) where
  continuous_fourierInv := (fourierTransformₗᵢ E F).symm.continuous

instance instFourierPair :
    FourierPair (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) where
  fourierInv_fourier_eq := (Lp.fourierTransformₗᵢ E F).symm_apply_apply

instance instFourierPairInv :
    FourierInvPair (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) where
  fourier_fourierInv_eq := (Lp.fourierTransformₗᵢ E F).apply_symm_apply

/-- Plancherel's theorem for `L2` functions. -/
@[simp]
theorem norm_fourier_eq (f : Lp F 2 (volume : Measure E)) : ‖𝓕 f‖ = ‖f‖ :=
  (Lp.fourierTransformₗᵢ E F).norm_map f

@[simp]
theorem inner_fourier_eq (f g : Lp F 2 (volume : Measure E)) : ⟪𝓕 f, 𝓕 g⟫ = ⟪f, g⟫ :=
  (Lp.fourierTransformₗᵢ E F).inner_map_map f g

end MeasureTheory.Lp

@[simp]
theorem SchwartzMap.toLp_fourier_eq (f : 𝓢(E, F)) : 𝓕 (f.toLp 2) = (𝓕 f).toLp 2 := by
  apply LinearMap.extendOfNorm_eq
  · exact SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  use 1
  intro f
  rw [one_mul]
  exact (norm_fourier_toL2_eq f).le

@[simp]
theorem SchwartzMap.toLp_fourierInv_eq (f : 𝓢(E, F)) : 𝓕⁻ (f.toLp 2) = (𝓕⁻ f).toLp 2 := by
  apply LinearMap.extendOfNorm_eq
  · exact SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  use 1
  intro f
  rw [one_mul]
  convert! (norm_fourier_toL2_eq (𝓕⁻ f)).symm.le
  simp

namespace MeasureTheory.Lp

/-- The `𝓢'`-Fourier transform and the `L2`-Fourier transform coincide on `L2`. -/
theorem fourier_toTemperedDistribution_eq (f : Lp F 2 (volume : Measure E)) :
    𝓕 (f : 𝓢'(E, F)) = (𝓕 f : Lp F 2 (volume : Measure E)) := by
  set p := fun f : Lp F 2 (volume : Measure E) ↦
    𝓕 (f : 𝓢'(E, F)) = (𝓕 f : Lp F 2 (volume : Measure E))
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · exact (fourierCLM ℂ 𝓢'(E, F) ∘L toTemperedDistributionCLM F volume 2).continuous
    · exact (toTemperedDistributionCLM F volume 2 ∘L
        fourierCLM ℂ (Lp F 2 (volume : Measure E))).continuous
  intro f
  simp [p, TemperedDistribution.fourier_toTemperedDistributionCLM_eq]

/-- The `𝓢'`-inverse Fourier transform and the `L2`-inverse Fourier transform coincide on `L2`. -/
theorem fourierInv_toTemperedDistribution_eq (f : Lp F 2 (volume : Measure E)) :
    𝓕⁻ (f : 𝓢'(E, F)) = (𝓕⁻ f : Lp F 2 (volume : Measure E)) := calc
  _ = 𝓕⁻ (Lp.toTemperedDistribution (𝓕 (𝓕⁻ f))) := by
    congr; exact (fourier_fourierInv_eq f).symm
  _ = 𝓕⁻ (𝓕 (Lp.toTemperedDistribution (𝓕⁻ f))) := by
    rw [fourier_toTemperedDistribution_eq]
  _ = _ := fourierInv_fourier_eq _

end MeasureTheory.Lp

end FourierTransform
