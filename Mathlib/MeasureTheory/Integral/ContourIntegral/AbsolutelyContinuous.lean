/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Integral.ContourIntegral.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.AbsolutelyContinuous

/-!
# Contour integrals along absolutely continuous paths

In this file we specialize theorems about curve integrals along absolutely continuous paths
to contour integrals.
Since `ℂ` is finite dimensional, an absolutely continuous path in `ℂ` is differentiable a.e.,
so we don't need to assume this.

## Main results

- `ContinuousOn.contourIntegrable_of_absolutelyContinuousOnInterval`:
  a continuous function is contour integrable along an absolutely continuous path.

- `contourIntegral_eq_sub_of_hasStrictDerivAt`, `contourIntegral_eq_sub_of_eventually_hasDerivAt`:
  the integral of `f'` along a path from `a` to `b` is equal to `f b - f a`.

- `contourIntegral_const`: the integral of a constant `y` along a path from `a` to `b`
  is equal to `(b - a) • y`.

- `norm_contourIntegral_le_of_norm_le`: if the norm of a function is at most `C` along a path,
  then the norm of the integral is at most `C` times the length of the path.
-/

public section

open MeasureTheory Set Filter
open scoped Topology unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : ℂ} {f f' : ℂ → E}
  {γ : Path a b}

/-- If a function `f` is continuous on a set `s`,
then it is contour integrable along any absolutely continuous path in this set. -/
theorem ContinuousOn.contourIntegrable_of_absolutelyContinuousOnInterval {s : Set ℂ}
    (hf : ContinuousOn f s) (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1)
    (hγs : ∀ t, γ t ∈ s) : ContourIntegrable f γ := by
  rw [contourIntegrable_iff_curveIntegrable]
  refine ContinuousOn.curveIntegrable_of_absolutelyContinuousOnInterval ?_ hγ hγs
  exact ContinuousLinearMap.toSpanSingletonCLE.continuous.comp_continuousOn hf

/-- **Fundamental theorem of calculus** for contour integrals:
if `γ` is an absolutely continuous path from `a` to `b`
and `f` has strict derivative `f'` at each point of the path,
then `∫ᶜᵗ z in γ, f' z = f b - f a`. -/
theorem contourIntegral_eq_sub_of_hasStrictDerivAt [CompleteSpace E]
    (hf : ∀ t, HasStrictDerivAt f (f' (γ t)) (γ t))
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1) :
    ∫ᶜᵗ z in γ, f' z = f b - f a := by
  rw [contourIntegral_eq_curveIntegral]
  refine curveIntegral_eq_sub_of_hasStrictFDerivAt (fun t ↦ (hf t).hasStrictFDerivAt) hγ ?_
  simpa only [uIcc_of_le zero_le_one] using hγ.ae_differentiableAt

/-- **Fundamental theorem of calculus** for contour integrals:
if `γ` is an absolutely continuous path from `a` to `b`,
`f` is a primitive of `f'` near each point of the path,
and `f'` is continuous at each point of the path,
then `∫ᶜᵗ z in γ, f' z = f b - f a`. -/
theorem contourIntegral_eq_sub_of_eventually_hasDerivAt [CompleteSpace E]
    (hf : ∀ t, ∀ᶠ z in 𝓝 (γ t), HasDerivAt f (f' z) z) (hf' : ∀ t, ContinuousAt f' (γ t))
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1) :
    ∫ᶜᵗ z in γ, f' z = f b - f a :=
  contourIntegral_eq_sub_of_hasStrictDerivAt
    (fun t ↦ hasStrictDerivAt_of_hasDerivAt_of_continuousAt (hf t) (hf' t)) hγ

/-- The integral of a constant `y` along an absolutely continuous path from `a` to `b`
is equal to `(b - a) • y`. -/
theorem contourIntegral_const [CompleteSpace E] (y : E)
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1) :
    ∫ᶜᵗ _ in γ, y = (b - a) • y := by
  rw [contourIntegral_eq_sub_of_hasStrictDerivAt (f := (· • y)) (fun t ↦ ?_) hγ, sub_smul]
  simpa using (hasStrictDerivAt_id (γ t)).smul_const y

/-- If `‖f z‖ ≤ C` at all points of a path `γ` of bounded variation,
then the norm of `∫ᶜᵗ z in γ, f z` is at most `C` times the length of `γ`.

If `γ` is absolutely continuous, then the assumption `hγ` follows from
`AbsolutelyContinuousOnInterval.boundedVariationOn`. -/
theorem norm_contourIntegral_le_of_norm_le {C : ℝ} (hγ : BoundedVariationOn γ.extend I)
    (hC : ∀ t, ‖f (γ t)‖ ≤ C) :
    ‖∫ᶜᵗ z in γ, f z‖ ≤ C * (eVariationOn γ.extend I).toReal := by
  rw [contourIntegral_eq_curveIntegral]
  exact norm_curveIntegral_le_of_norm_le hγ fun t ↦ by simpa using hC t
