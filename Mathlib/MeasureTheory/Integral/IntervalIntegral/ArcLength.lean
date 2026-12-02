/-
Copyright (c) 2026 kuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: kuma
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Arc length of a `C¹` curve

Let `f : ℝ → E` be a curve in a real normed space `E`. The length of `f` on `[a, b]` is its
variation `eVariationOn f (Icc a b)`. In this file we prove the classical arc length formula:
if `a ≤ b`, `f` is continuous on `[a, b]`, continuously differentiable on `(a, b)`, and `‖f'‖`
is integrable on `[a, b]`, then the length of `f` on `[a, b]` equals `∫ t in a..b, ‖f' t‖`.

The `eVariationOn` versions of the formula do not assume `a ≤ b`. If `b < a`, then
`Icc a b = ∅`, so the variation vanishes; the integral `∫ t in a..b, ‖f' t‖` is then nonpositive
(e.g., it equals `b - a < 0` for `f t = t`), so its image under `ENNReal.ofReal` vanishes as
well. This is why the real-valued version `variationOnFromTo_Icc_eq_integral_norm_deriv`
assumes `a ≤ b`.

The space `E` need not be complete.

## Main results

* `eVariationOn_Icc_le_ofReal_integral_norm_deriv`: the length of a curve is at most the integral
  of its speed.
* `boundedVariationOn_Icc_of_intervalIntegrable_norm_deriv`: a curve with integrable speed has
  bounded variation.
* `eVariationOn_Icc_eq_ofReal_integral_norm_deriv`: the arc length formula.
* `ContDiffOn.eVariationOn_Icc_eq_ofReal_integral_norm_deriv`: the arc length formula for a curve
  which is `C¹` on `[a, b]`.
* `ContDiff.eVariationOn_Icc_eq_ofReal_integral_norm_deriv`: the arc length formula for a `C¹`
  curve.
* `eVariationOn_Icc_eq_lintegral_eNorm_deriv`: the arc length formula with a lower Lebesgue
  integral `∫⁻ t in Icc a b, ‖f' t‖ₑ`, without any integrability assumption (both sides may be
  infinite). This is the form used in the definition of `Manifold.pathELength`.
* `ContDiffOn.eVariationOn_Icc_eq_lintegral_eNorm_deriv`,
  `ContDiff.eVariationOn_Icc_eq_lintegral_eNorm_deriv`: versions for `C¹` curves.
* `eVariationOn_Icc_euclideanSpace_two_eq_ofReal_integral_sqrt`: the length of a plane curve
  `t ↦ (x t, y t)` which is `C¹` on `[a, b]` is `∫ t in a..b, √(x' t ^ 2 + y' t ^ 2)`.

In other words, the distance traveled along a curve (its length, defined intrinsically as the
supremum of the lengths of inscribed polygonal lines) is the integral of its speed.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}

/-- If `b < a`, then the variation on `Icc a b = ∅` vanishes, and so does `ENNReal.ofReal` of
the nonpositive integral `∫ t in a..b, ‖f' t‖`. -/
private theorem eVariationOn_Icc_eq_ofReal_integral_norm_deriv_of_lt (hba : b < a) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖deriv f t‖) := by
  rw [Icc_eq_empty_of_lt hba, eVariationOn.subsingleton f subsingleton_empty,
    intervalIntegral.integral_symm, ENNReal.ofReal_of_nonpos]
  exact neg_nonpos.2 (intervalIntegral.integral_nonneg hba.le fun _ _ ↦ norm_nonneg _)

/-- The length of a curve is at most the integral of its speed.

Let `f : ℝ → E` be continuous on `[a, b]` and differentiable on `(a, b)`, with `‖f'‖`
integrable on `[a, b]`. Then the variation of `f` on `[a, b]` is at most
`∫ t in a..b, ‖f' t‖`. -/
theorem eVariationOn_Icc_le_ofReal_integral_norm_deriv
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hf'i : IntervalIntegrable (fun t ↦ ‖deriv f t‖) volume a b) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖deriv f t‖) := by
  rcases lt_or_ge b a with hba | hab
  · exact (eVariationOn_Icc_eq_ofReal_integral_norm_deriv_of_lt hba).le
  set G : ℝ → ℝ := fun t ↦ ∫ s in a..t, ‖deriv f s‖ with hG
  have hint : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      IntervalIntegrable (fun t ↦ ‖deriv f t‖) volume x y := fun x hx y hy ↦
    hf'i.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hsub : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, G y - G x = ∫ t in x..y, ‖deriv f t‖ :=
    fun x hx y hy ↦ intervalIntegral.integral_interval_sub_left (hint a ha y hy) (hint a ha x hx)
  have hmono : MonotoneOn G (Icc a b) := fun x hx y hy hxy ↦ by
    rw [← sub_nonneg, hsub x hx y hy]
    exact intervalIntegral.integral_nonneg hxy fun _ _ ↦ norm_nonneg _
  calc eVariationOn f (Icc a b) ≤ eVariationOn G (Icc a b) := by
        refine eVariationOn.le_of_edist_le fun x hx y hy hxy ↦ ?_
        rw [edist_dist, edist_dist, dist_comm, dist_eq_norm, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (hmono hx hy hxy)), hsub x hx y hy]
        refine ENNReal.ofReal_le_ofReal <| norm_sub_le_integral_of_norm_deriv_le_of_le hxy
          (hfc.mono (Icc_subset_Icc hx.1 hy.2)) (hfd.mono (Ioo_subset_Ioo hx.1 hy.2))
          (.of_forall fun _ _ ↦ le_rfl) (hint x hx y hy)
    _ = ENNReal.ofReal (G b - G a) := by
        simpa using hmono.eVariationOn_eq ha (right_mem_Icc.2 hab)
    _ = ENNReal.ofReal (∫ t in a..b, ‖deriv f t‖) := by simp [hG]

/-- A curve which is continuous on `[a, b]` and differentiable on `(a, b)` with integrable speed
has bounded variation on `[a, b]`. -/
theorem boundedVariationOn_Icc_of_intervalIntegrable_norm_deriv
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hf'i : IntervalIntegrable (fun t ↦ ‖deriv f t‖) volume a b) :
    BoundedVariationOn f (Icc a b) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (eVariationOn_Icc_le_ofReal_integral_norm_deriv hfc hfd hf'i)

/-- **Arc length formula**.

Let `f : ℝ → E` be a curve in a real normed space which is continuous on `[a, b]`,
differentiable on `(a, b)` with derivative continuous on `(a, b)`, and such that `‖f'‖` is
integrable on `[a, b]`. Then the length (variation) of `f` on `[a, b]` is
`∫ t in a..b, ‖f' t‖`. No assumption `a ≤ b` is needed. -/
theorem eVariationOn_Icc_eq_ofReal_integral_norm_deriv
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hf'c : ContinuousOn (deriv f) (Ioo a b))
    (hf'i : IntervalIntegrable (fun t ↦ ‖deriv f t‖) volume a b) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖deriv f t‖) := by
  rcases lt_or_ge b a with hba | hab
  · exact eVariationOn_Icc_eq_ofReal_integral_norm_deriv_of_lt hba
  rcases hab.eq_or_lt with rfl | hab'
  · simp [eVariationOn.subsingleton]
  have hbv : BoundedVariationOn f (Icc a b) :=
    boundedVariationOn_Icc_of_intervalIntegrable_norm_deriv hfc hfd hf'i
  set G : ℝ → ℝ := fun t ↦ ∫ s in a..t, ‖deriv f s‖ with hG
  set V : ℝ → ℝ := variationOnFromTo f (Icc a b) a with hV
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hint : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      IntervalIntegrable (fun t ↦ ‖deriv f t‖) volume x y := fun x hx y hy ↦
    hf'i.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))
  -- Bounds on the variation on a subinterval `[x, y]`.
  have hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      eVariationOn f (Icc x y) ≤ ENNReal.ofReal (∫ t in x..y, ‖deriv f t‖) :=
    fun x hx y hy hxy ↦ eVariationOn_Icc_le_ofReal_integral_norm_deriv
      (hfc.mono (Icc_subset_Icc hx.1 hy.2)) (hfd.mono (Ioo_subset_Ioo hx.1 hy.2)) (hint x hx y hy)
  have hsubG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, G y - G x = ∫ t in x..y, ‖deriv f t‖ :=
    fun x hx y hy ↦ intervalIntegral.integral_interval_sub_left (hint a ha y hy) (hint a ha x hx)
  have hsubV : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      V y - V x = (eVariationOn f (Icc x y)).toReal := fun x hx y hy hxy ↦ by
    rw [hV, variationOnFromTo.sub_right hbv.locallyBoundedVariationOn ha hy hx,
      variationOnFromTo.eq_of_le _ _ hxy, inter_eq_right.2 (Icc_subset_Icc hx.1 hy.2)]
  -- `‖f y - f x‖ ≤ V y - V x ≤ G y - G x`.
  have hlower : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ‖f y - f x‖ ≤ V y - V x :=
    fun x hx y hy hxy ↦ by
      rw [hsubV x hx y hy hxy, ← dist_eq_norm, dist_comm]
      exact (hbv.mono (Icc_subset_Icc hx.1 hy.2)).dist_le (left_mem_Icc.2 hxy)
        (right_mem_Icc.2 hxy)
  have hupper : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → V y - V x ≤ G y - G x :=
    fun x hx y hy hxy ↦ by
      rw [hsubV x hx y hy hxy, hsubG x hx y hy]
      exact ENNReal.toReal_le_of_le_ofReal
        (intervalIntegral.integral_nonneg hxy fun _ _ ↦ norm_nonneg _) (hle x hx y hy hxy)
  -- Continuity of `G` and `V` on `[a, b]`.
  have hGc : ContinuousOn G (Icc a b) := by
    simpa [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hf'i (left_mem_uIcc (b := b))
  have hVc : ContinuousOn V (Icc a b) := fun x hx ↦
    (hbv.continuousWithinAt_variationOnFromTo_iff ha hx).2 (hfc x hx)
  -- At interior points, `V` and `G` have the same right derivative `‖f' x‖`.
  have hGd : ∀ x ∈ Ioo a b, HasDerivAt G ‖deriv f x‖ x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right (hint a ha x (Ioo_subset_Icc_self hx))
      (hf'c.norm.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf'c.norm.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hVd : ∀ x ∈ Ioo a b, HasDerivWithinAt V ‖deriv f x‖ (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)]
    have hf' : Tendsto (fun z ↦ ‖slope f x z‖) (𝓝[>] x) (𝓝 ‖deriv f x‖) :=
      ((hasDerivAt_iff_tendsto_slope.1 (hfd.differentiableAt
        (isOpen_Ioo.mem_nhds hx)).hasDerivAt).mono_left
        (nhdsWithin_mono _ fun _ hz ↦ ne_of_gt hz)).norm
    have hG' : Tendsto (slope G x) (𝓝[>] x) (𝓝 ‖deriv f x‖) :=
      (hasDerivAt_iff_tendsto_slope.1 (hGd x hx)).mono_left
        (nhdsWithin_mono _ fun _ hz ↦ ne_of_gt hz)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf' hG' ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hx.2] with z hz
      have hzI : z ∈ Icc a b := ⟨hx.1.le.trans hz.1.le, hz.2.le⟩
      rw [slope_def_module, slope_def_field, norm_smul, norm_inv, Real.norm_of_nonneg
        (sub_nonneg.2 hz.1.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hlower x hxI z hzI hz.1.le)
        (inv_nonneg.2 (sub_nonneg.2 hz.1.le))
    · filter_upwards [Ioo_mem_nhdsGT hx.2] with z hz
      have hzI : z ∈ Icc a b := ⟨hx.1.le.trans hz.1.le, hz.2.le⟩
      rw [slope_def_field, slope_def_field]
      exact div_le_div_of_nonneg_right (hupper x hxI z hzI hz.1.le) (sub_nonneg.2 hz.1.le)
  -- Hence `V - G` is constant on `(a, b]`, and by continuity on `[a, b]`.
  set φ : ℝ → ℝ := V - G with hφ
  have hφc : ContinuousOn φ (Icc a b) := hVc.sub hGc
  have hφb : ∀ c ∈ Ioo a b, φ c = φ b := fun c hc ↦
    (constant_of_has_deriv_right_zero (hφc.mono (Icc_subset_Icc hc.1.le le_rfl))
      (fun x hx ↦ by
        simpa using (hVd x ⟨hc.1.trans_le hx.1, hx.2⟩).sub
          (hGd x ⟨hc.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt) b ⟨hc.2.le, le_rfl⟩).symm
  -- `V` need not be right-differentiable at `a` (as `f'` need not be continuous there), so we
  -- reach `a` by continuity.
  have hφa : φ a = φ b := by
    have := left_nhdsWithin_Ioo_neBot hab'
    refine tendsto_nhds_unique ((hφc a ha).mono Ioo_subset_Icc_self) ?_
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun c hc ↦ (hφb c hc).symm)
  have h0 : φ a = 0 := by simp [hφ, hV, hG, variationOnFromTo.self]
  have hφb0 : φ b = 0 := hφa ▸ h0
  have hVb : (eVariationOn f (Icc a b)).toReal = G b := by
    rw [← sub_eq_zero.1 hφb0, hV, variationOnFromTo.eq_of_le _ _ hab, inter_self]
  rw [← ENNReal.ofReal_toReal hbv, hVb]

/-- **Arc length formula**, real-valued version using `variationOnFromTo`.

Here `a ≤ b` is needed: if `b < a`, then the left-hand side is `0` while the right-hand side is
`-∫ t in b..a, ‖f' t‖`. -/
theorem variationOnFromTo_Icc_eq_integral_norm_deriv (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hf'c : ContinuousOn (deriv f) (Ioo a b))
    (hf'i : IntervalIntegrable (fun t ↦ ‖deriv f t‖) volume a b) :
    variationOnFromTo f (Icc a b) a b = ∫ t in a..b, ‖deriv f t‖ := by
  rw [variationOnFromTo.eq_of_le _ _ hab, inter_self,
    eVariationOn_Icc_eq_ofReal_integral_norm_deriv hfc hfd hf'c hf'i,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)]

/-- **Arc length formula** for a curve which is `C¹` on `[a, b]`. -/
theorem ContDiffOn.eVariationOn_Icc_eq_ofReal_integral_norm_deriv
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖deriv f t‖) := by
  rcases lt_or_ge b a with hba | hab
  · exact eVariationOn_Icc_eq_ofReal_integral_norm_deriv_of_lt hba
  rcases hab.eq_or_lt with rfl | hab'
  · simp [eVariationOn.subsingleton]
  refine _root_.eVariationOn_Icc_eq_ofReal_integral_norm_deriv hf.continuousOn
    ((hf.differentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
    ((hf.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl) ?_
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hcont := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab') le_rfl).norm
  refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun x hx ↦ ?_)
    measurableSet_Ioo
  simp only [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- **Arc length formula** for a `C¹` curve. -/
theorem ContDiff.eVariationOn_Icc_eq_ofReal_integral_norm_deriv (hf : ContDiff ℝ 1 f) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖deriv f t‖) :=
  hf.contDiffOn.eVariationOn_Icc_eq_ofReal_integral_norm_deriv

/-! ### Arc length as a lower Lebesgue integral -/

omit [NormedSpace ℝ E] in
private theorem ofReal_intervalIntegral_norm_eq_lintegral_eNorm {g : ℝ → E} (hab : a ≤ b)
    (hg : IntegrableOn g (Icc a b)) :
    ENNReal.ofReal (∫ t in a..b, ‖g t‖) = ∫⁻ t in Icc a b, ‖g t‖ₑ := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_norm_eq_lintegral_eNorm hg]

/-- **Arc length formula**, lower Lebesgue integral version.

Let `f : ℝ → E` be a curve in a real normed space which is continuous on `[a, b]` and
differentiable on `(a, b)` with derivative continuous on `(a, b)`. Then the length (variation) of
`f` on `[a, b]` is `∫⁻ t in Icc a b, ‖f' t‖ₑ`. No integrability assumption is needed: both sides
may be infinite. If `b ≤ a`, both sides vanish. -/
theorem eVariationOn_Icc_eq_lintegral_eNorm_deriv
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hf'c : ContinuousOn (deriv f) (Ioo a b)) :
    eVariationOn f (Icc a b) = ∫⁻ t in Icc a b, ‖deriv f t‖ₑ := by
  rcases le_or_gt b a with hba | hab
  · rw [eVariationOn.subsingleton f (subsingleton_Icc_of_ge hba), setLIntegral_measure_zero _ _
      (by simp [Real.volume_Icc, ENNReal.ofReal_of_nonpos (sub_nonpos.2 hba)])]
  -- On a subinterval `[x, y] ⊆ (a, b)`, `f'` is continuous, so the integral is finite and the
  -- arc length formula applies.
  have hsub : ∀ x y, a < x → x ≤ y → y < b →
      ∫⁻ t in Icc x y, ‖deriv f t‖ₑ ≤ eVariationOn f (Icc a b) := fun x y hax hxy hyb ↦ by
    have hc : ContinuousOn (deriv f) (Icc x y) := hf'c.mono (Icc_subset_Ioo hax hyb)
    rw [← ofReal_intervalIntegral_norm_eq_lintegral_eNorm hxy hc.integrableOn_Icc,
      ← eVariationOn_Icc_eq_ofReal_integral_norm_deriv
        (hfc.mono (Icc_subset_Icc hax.le hyb.le)) (hfd.mono (Ioo_subset_Ioo hax.le hyb.le))
        (hf'c.mono (Ioo_subset_Ioo hax.le hyb.le)) (hc.norm.intervalIntegrable_of_Icc hxy)]
    exact eVariationOn.mono f (Icc_subset_Icc hax.le hyb.le)
  -- Exhaust `(a, b)` by an increasing sequence of closed subintervals.
  have hge : ∫⁻ t in Icc a b, ‖deriv f t‖ₑ ≤ eVariationOn f (Icc a b) := by
    obtain ⟨u, hu, hua, hut⟩ := exists_seq_strictAnti_tendsto' (left_lt_add_div_two.2 hab)
    obtain ⟨v, hv, hvb, hvt⟩ := exists_seq_strictMono_tendsto' (add_div_two_lt_right.2 hab)
    have hU : Ioo a b = ⋃ n, Icc (u n) (v n) := by
      refine Subset.antisymm (fun t ht ↦ ?_) (iUnion_subset fun n ↦
        Icc_subset_Ioo (hua n).1 (hvb n).2)
      obtain ⟨n, hn, hn'⟩ := ((hut.eventually (eventually_lt_nhds ht.1)).and
        (hvt.eventually (eventually_gt_nhds ht.2))).exists
      exact mem_iUnion.2 ⟨n, hn.le, hn'.le⟩
    have hdir : Directed (· ⊆ ·) fun n ↦ Icc (u n) (v n) :=
      Monotone.directed_le fun _ _ hnm ↦ Icc_subset_Icc (hu.antitone hnm) (hv.monotone hnm)
    rw [← restrict_Ioo_eq_restrict_Icc, hU, setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_le fun n ↦ hsub _ _ (hua n).1 ((hua n).2.le.trans (hvb n).1.le) (hvb n).2
  refine le_antisymm ?_ hge
  -- If the integral is finite, then `f'` is integrable and the previous bound applies.
  rcases eq_top_or_lt_top (∫⁻ t in Icc a b, ‖deriv f t‖ₑ) with h | h
  · exact h ▸ le_top
  have hi : IntegrableOn (deriv f) (Icc a b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    refine ⟨hf'c.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rwa [hasFiniteIntegral_iff_eNorm, restrict_Ioo_eq_restrict_Icc]
  rw [← ofReal_intervalIntegral_norm_eq_lintegral_eNorm hab.le hi]
  exact eVariationOn_Icc_le_ofReal_integral_norm_deriv hfc hfd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hi.norm)

/-- **Arc length formula** for a curve which is `C¹` on `[a, b]`, lower Lebesgue integral
version. -/
theorem ContDiffOn.eVariationOn_Icc_eq_lintegral_eNorm_deriv
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    eVariationOn f (Icc a b) = ∫⁻ t in Icc a b, ‖deriv f t‖ₑ :=
  _root_.eVariationOn_Icc_eq_lintegral_eNorm_deriv hf.continuousOn
    ((hf.differentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
    ((hf.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)

/-- **Arc length formula** for a `C¹` curve, lower Lebesgue integral version. -/
theorem ContDiff.eVariationOn_Icc_eq_lintegral_eNorm_deriv (hf : ContDiff ℝ 1 f) :
    eVariationOn f (Icc a b) = ∫⁻ t in Icc a b, ‖deriv f t‖ₑ :=
  hf.contDiffOn.eVariationOn_Icc_eq_lintegral_eNorm_deriv

end Line

section Plane

/-- **Length of a plane curve**: for functions `x y : ℝ → ℝ` which are `C¹` on `[a, b]`, the
length of the curve `t ↦ (x t, y t)` in the Euclidean plane on `[a, b]` is
`∫ t in a..b, √(x' t ^ 2 + y' t ^ 2)`.

Note that the Euclidean plane is `EuclideanSpace ℝ (Fin 2)`, not `ℝ × ℝ`, whose norm is the
sup norm. -/
theorem eVariationOn_Icc_euclideanSpace_two_eq_ofReal_integral_sqrt {x y : ℝ → ℝ} {a b : ℝ}
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b)) :
    eVariationOn (fun t ↦ !₂[x t, y t]) (Icc a b) =
      ENNReal.ofReal (∫ t in a..b, √(deriv x t ^ 2 + deriv y t ^ 2)) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty_of_lt hba, eVariationOn.subsingleton _ subsingleton_empty,
      intervalIntegral.integral_symm, ENNReal.ofReal_of_nonpos]
    exact neg_nonpos.2 (intervalIntegral.integral_nonneg hba.le fun _ _ ↦ Real.sqrt_nonneg _)
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm
  have he : (fun t ↦ !₂[x t, y t]) = fun t ↦ e ![x t, y t] := rfl
  have hf : ContDiffOn ℝ 1 (fun t ↦ !₂[x t, y t]) (Icc a b) := by
    rw [he]
    exact e.contDiff.comp_contDiffOn (contDiffOn_pi.2 (Fin.forall_fin_two.2 ⟨hx, hy⟩))
  -- At interior points, `x` and `y` are differentiable.
  have hd : ∀ t ∈ Ioo a b, deriv (fun t ↦ !₂[x t, y t]) t = !₂[deriv x t, deriv y t] :=
    fun t ht ↦ by
      have hn : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
      rw [he]
      exact (e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 (Fin.forall_fin_two.2
        ⟨(((hx.differentiableOn one_ne_zero) t htI).differentiableAt hn).hasDerivAt,
          (((hy.differentiableOn one_ne_zero) t htI).differentiableAt hn).hasDerivAt⟩))).deriv
  rw [hf.eVariationOn_Icc_eq_ofReal_integral_norm_deriv, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    simp [hd t ht, EuclideanSpace.norm_eq, Fin.sum_univ_two]

end Plane
