/-
Copyright (c) 2027 Dennj Osele. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dennj Osele
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Laplace transform

We define the Laplace transform of a function `f : V → E` with respect to a measure `μ` on an
additive monoid `V` and a pairing `L : V →+ W →ₗ[ℂ] ℂ` of `V` with a complex vector space `W`. It is
the function `W → E` given by `w ↦ ∫ v, exp (-L v w) • f v ∂μ`.

The one-sided Laplace transform of `f : ℝ → E` is the case where `V = ℝ`, `W = ℂ`, `L t s = s * t`
and `μ` is the Lebesgue measure on `(0, ∞)`. Other choices of `V` and `L` give the transform in
several variables and its discrete analogues, and restricting `μ` to a submonoid of `V` gives
one-sided transforms.

This is the analogue of `VectorFourier.fourierIntegral` for characters which need not be unitary.
The integral therefore only converges for some `w`, even if `f` is integrable.

## Main definitions

* `VectorLaplace.Convergent μ L f w`: the integral defining the Laplace transform converges at `w`.
* `VectorLaplace.laplaceIntegral μ L f w`: the Laplace transform of `f` at `w`.
* `laplace f s`: the one-sided Laplace transform of `f : ℝ → E` at `s : ℂ`.

## Main results

* `VectorLaplace.Convergent.mono`: if the integral converges at `w₀`, then it converges at every `w`
  such that `(L v w₀).re ≤ (L v w).re` for almost all `v`.
* `VectorLaplace.convex_setOfPred_convergent`: the region of convergence is convex.
* `VectorLaplace.laplaceIntegral_cexp_smul`: multiplying `f` by an exponential translates its
  Laplace transform.
* `VectorLaplace.laplaceIntegral_comp_add_right`: translating `f` multiplies its Laplace transform
  by an exponential.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace VectorLaplace

variable {V W E : Type*} [MeasurableSpace V] [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

section AddMonoid

variable [AddMonoid V] {μ : Measure V} {L : V →+ W →ₗ[ℂ] ℂ} {f g : V → E} {w w₀ : W}

/-! ### Definitions -/

/-- The integral defining the Laplace transform of `f` with respect to the measure `μ` and the
pairing `L` converges at `w`. -/
def Convergent (μ : Measure V) (L : V →+ W →ₗ[ℂ] ℂ) (f : V → E) (w : W) : Prop :=
  Integrable (fun v ↦ Complex.exp (-L v w) • f v) μ

/-- The Laplace transform of `f : V → E` with respect to the measure `μ` and the pairing `L`. It
takes the junk value `0` at `w` if the integral does not converge, see
`VectorLaplace.Convergent`. -/
def laplaceIntegral (μ : Measure V) (L : V →+ W →ₗ[ℂ] ℂ) (f : V → E) (w : W) : E :=
  ∫ v, Complex.exp (-L v w) • f v ∂μ

theorem Convergent.congr_ae (hf : Convergent μ L f w) (hfg : f =ᵐ[μ] g) : Convergent μ L g w :=
  hf.congr <| hfg.mono fun _ hv ↦ by simp [hv]

theorem convergent_congr_ae (hfg : f =ᵐ[μ] g) : Convergent μ L f w ↔ Convergent μ L g w :=
  ⟨(·.congr_ae hfg), (·.congr_ae hfg.symm)⟩

theorem laplaceIntegral_congr_ae (hfg : f =ᵐ[μ] g) :
    laplaceIntegral μ L f = laplaceIntegral μ L g := by
  ext w
  exact integral_congr_ae <| hfg.mono fun _ hv ↦ by simp [hv]

/-! ### Linearity -/

@[simp]
theorem Convergent.zero : Convergent μ L (0 : V → E) w := by
  simp [Convergent]

@[simp]
theorem laplaceIntegral_zero : laplaceIntegral μ L (0 : V → E) = 0 := by
  ext
  simp [laplaceIntegral]

theorem Convergent.add (hf : Convergent μ L f w) (hg : Convergent μ L g w) :
    Convergent μ L (f + g) w :=
  (Integrable.add hf hg).congr <| .of_forall fun _ ↦ (smul_add _ _ _).symm

theorem laplaceIntegral_add (hf : Convergent μ L f w) (hg : Convergent μ L g w) :
    laplaceIntegral μ L (f + g) w = laplaceIntegral μ L f w + laplaceIntegral μ L g w := by
  simpa [laplaceIntegral] using integral_add hf hg

theorem Convergent.neg (hf : Convergent μ L f w) : Convergent μ L (-f) w :=
  (Integrable.neg hf).congr <| .of_forall fun _ ↦ (smul_neg _ _).symm

@[simp]
theorem laplaceIntegral_neg : laplaceIntegral μ L (-f) = -laplaceIntegral μ L f := by
  ext
  simp [laplaceIntegral, integral_neg]

theorem Convergent.sub (hf : Convergent μ L f w) (hg : Convergent μ L g w) :
    Convergent μ L (f - g) w := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem laplaceIntegral_sub (hf : Convergent μ L f w) (hg : Convergent μ L g w) :
    laplaceIntegral μ L (f - g) w = laplaceIntegral μ L f w - laplaceIntegral μ L g w := by
  simpa [sub_eq_add_neg] using laplaceIntegral_add hf hg.neg

theorem Convergent.const_smul (hf : Convergent μ L f w) (c : ℂ) : Convergent μ L (c • f) w :=
  (Integrable.smul c hf).congr <| .of_forall fun _ ↦ smul_comm _ _ _

@[simp]
theorem laplaceIntegral_const_smul (c : ℂ) :
    laplaceIntegral μ L (c • f) = c • laplaceIntegral μ L f := by
  ext
  simp [laplaceIntegral, smul_comm _ c, integral_smul]

/-! ### Multiplication by an exponential -/

theorem convergent_cexp_smul_iff (a : W) :
    Convergent μ L (fun v ↦ Complex.exp (L v a) • f v) w ↔ Convergent μ L f (w - a) := by
  simp [Convergent, smul_smul, ← Complex.exp_add, sub_eq_add_neg, add_comm]

/-- Multiplying a function by an exponential translates its Laplace transform. -/
theorem laplaceIntegral_cexp_smul (a : W) :
    laplaceIntegral μ L (fun v ↦ Complex.exp (L v a) • f v) w = laplaceIntegral μ L f (w - a) := by
  simp [laplaceIntegral, smul_smul, ← Complex.exp_add, sub_eq_add_neg, add_comm]

/-! ### The region of convergence -/

theorem Convergent.aestronglyMeasurable (hf : Convergent μ L f w)
    (hL : AEMeasurable (L · w) μ) : AEStronglyMeasurable f μ := by
  simpa [Pi.smul_def', smul_smul, ← Complex.exp_add] using
    hL.cexp.aestronglyMeasurable.smul (Integrable.aestronglyMeasurable hf)

/-- The Laplace transform of `f` converges at `w` if and only if `v ↦ exp (-(L v w).re) * ‖f v‖` is
integrable. In particular, this only depends on the real part of `L v w`. -/
theorem convergent_iff_integrable_norm (hL : AEMeasurable (L · w) μ)
    (hf : AEStronglyMeasurable f μ) :
    Convergent μ L f w ↔ Integrable (fun v ↦ Real.exp (-(L v w).re) * ‖f v‖) μ := by
  have : AEStronglyMeasurable (fun v ↦ Complex.exp (-L v w) • f v) μ :=
    hL.neg.cexp.aestronglyMeasurable.smul hf
  rw [Convergent, ← integrable_norm_iff this]
  simp [norm_smul, Complex.norm_exp]

theorem norm_laplaceIntegral_le :
    ‖laplaceIntegral μ L f w‖ ≤ ∫ v, Real.exp (-(L v w).re) * ‖f v‖ ∂μ := by
  simpa [laplaceIntegral, norm_smul, Complex.norm_exp] using
    norm_integral_le_integral_norm (μ := μ) fun v ↦ Complex.exp (-L v w) • f v

/-- If the Laplace transform of `f` converges at `w₀`, then it converges at every `w` such that
`(L v w₀).re ≤ (L v w).re` for almost all `v`. For the one-sided Laplace transform on `ℝ`, this
says that convergence at `s₀` implies convergence at every `s` with `s₀.re ≤ s.re`. -/
theorem Convergent.mono (hf : Convergent μ L f w₀) (hL₀ : AEMeasurable (L · w₀) μ)
    (hL : AEMeasurable (L · w) μ) (h : ∀ᵐ v ∂μ, (L v w₀).re ≤ (L v w).re) :
    Convergent μ L f w := by
  have hfm := hf.aestronglyMeasurable hL₀
  rw [convergent_iff_integrable_norm hL₀ hfm] at hf
  rw [convergent_iff_integrable_norm hL hfm]
  refine hf.mono' (by fun_prop) (h.mono fun v hv ↦ ?_)
  rw [norm_mul, norm_norm, Real.norm_eq_abs, Real.abs_exp]
  gcongr

/-- The region of convergence of the Laplace transform is convex. -/
theorem convex_setOfPred_convergent (hL : ∀ w, AEMeasurable (L · w) μ) :
    Convex ℝ {w | Convergent μ L f w} := by
  intro w₁ h₁ w₂ h₂ a b ha hb hab
  have hfm := Convergent.aestronglyMeasurable h₁ (hL w₁)
  rw [mem_ofPred_eq, convergent_iff_integrable_norm (hL _) hfm] at *
  refine ((h₁.const_mul a).add (h₂.const_mul b)).mono' (by fun_prop) (.of_forall fun v ↦ ?_)
  -- This is the convexity of `exp`, multiplied by `‖f v‖`.
  have := convexOn_exp.2 (mem_univ (-(L v w₁).re)) (mem_univ (-(L v w₂).re)) ha hb hab
  calc
    _ = Real.exp (a • -(L v w₁).re + b • -(L v w₂).re) * ‖f v‖ := by
      simp [← Complex.coe_smul, add_comm]
    _ ≤ (a • Real.exp (-(L v w₁).re) + b • Real.exp (-(L v w₂).re)) * ‖f v‖ := by gcongr
    _ = _ := by simp [add_mul, mul_assoc]

end AddMonoid

/-! ### Translation -/

section AddGroup

variable [AddGroup V] [MeasurableAdd V] {μ : Measure V} [μ.IsAddRightInvariant]
  {L : V →+ W →ₗ[ℂ] ℂ} {f : V → E} {w : W}

/-- Translating a function multiplies its Laplace transform by an exponential. -/
theorem laplaceIntegral_comp_add_right (a : V) :
    laplaceIntegral μ L (fun v ↦ f (v + a)) w =
      Complex.exp (L a w) • laplaceIntegral μ L f w := by
  rw [laplaceIntegral, laplaceIntegral,
    ← integral_add_right_eq_self (fun v ↦ Complex.exp (-L v w) • f v) a, ← integral_smul]
  simp [smul_smul, ← Complex.exp_add]

theorem convergent_comp_add_right_iff (a : V) :
    Convergent μ L (fun v ↦ f (v + a)) w ↔ Convergent μ L f w := by
  rw [Convergent, Convergent,
    ← (measurePreserving_add_right μ a).integrable_comp_emb (measurableEmbedding_addRight a)
      (g := fun v ↦ Complex.exp (-L v w) • f v),
    ← integrable_smul_iff (Complex.exp_ne_zero (L a w)) (_ ∘ _)]
  simp [Function.comp_def, Pi.smul_def, smul_smul, ← Complex.exp_add]

end AddGroup

end VectorLaplace

/-! ### The one-sided Laplace transform on `ℝ` -/

/-- The pairing `(t, s) ↦ s * t` of `ℝ` with `ℂ` used to define the one-sided Laplace transform. -/
def Real.laplacePairing : ℝ →+ ℂ →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ ℂ).flip.toAddMonoidHom.comp Complex.ofRealHom.toAddMonoidHom

@[simp]
theorem Real.laplacePairing_apply (t : ℝ) (s : ℂ) : Real.laplacePairing t s = s * t := rfl

/-- The one-sided Laplace transform `s ↦ ∫ t in (0, ∞), exp (-(s * t)) • f t` of `f : ℝ → E`. -/
def laplace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℝ → E) : ℂ → E :=
  VectorLaplace.laplaceIntegral (volume.restrict (Ioi 0)) Real.laplacePairing f

theorem laplace_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℝ → E) (s : ℂ) :
    laplace f s = ∫ t : ℝ in Ioi 0, Complex.exp (-(s * t)) • f t := rfl

end
