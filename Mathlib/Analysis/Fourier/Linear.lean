/-
Copyright (c) 2026 Seewoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Seewoo Lee
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# The Fourier transform under a linear change of variables

We show that precomposing a function with a linear equivalence `A` rescales its Fourier transform
and precomposes it with the adjoint of `A⁻¹`.

## Main results

* `Real.fourier_comp_linearEquiv`: for a linear equivalence `A : W ≃ₗ[ℝ] V` of finite-dimensional
  real inner product spaces, `𝓕 (f ∘ A) w = (LinearMap.normDet A)⁻¹ • 𝓕 f (A.symm.adjoint w)`.
* `Real.fourier_comp_linearEquiv'`: the case `W = V`, where the scaling factor is `|det A|⁻¹`.

This lives in its own file because `LinearMap.normDet` depends on `Mathlib.Geometry.Euclidean`,
which the measure theory and probability files importing
`Mathlib.Analysis.Fourier.FourierTransform` must not depend on.
-/

public section

open MeasureTheory
open scoped FourierTransform

namespace Real

variable {V W E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Equivariance of Fourier transform under linear isomorphism:
`A : W ≃ₗ[ℝ] V` rescales the Fourier transform by `(LinearMap.normDet A)⁻¹` and precomposes it
with the adjoint of `A⁻¹`. -/
theorem fourier_comp_linearEquiv (A : W ≃ₗ[ℝ] V) (f : V → E) (w : W) :
    𝓕 (f ∘ A) w = A.toLinearMap.normDet⁻¹ • 𝓕 f (A.symm.adjoint w) := by
  have hemb : MeasurableEmbedding A := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [fourier_eq, fourier_eq, ← ENNReal.toReal_ofReal (inv_nonneg.2 A.normDet_pos.le),
    ← integral_smul_measure, ← A.map_volume_eq_smul_volume, hemb.integral_map]
  simp [LinearMap.adjoint_inner_right]

/-- The case `W = V` of `Real.fourier_comp_linearEquiv`. -/
theorem fourier_comp_linearEquiv' (A : V ≃ₗ[ℝ] V) (f : V → E) (w : V) :
    𝓕 (f ∘ A) w = |A.toLinearMap.det|⁻¹ • 𝓕 f (A.symm.adjoint w) := by
  rw [← LinearMap.normDet_eq_abs_det, fourier_comp_linearEquiv]

end Real
