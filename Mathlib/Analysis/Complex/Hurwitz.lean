/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Rouche
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRight

/-!
# Hurwitz's theorem

In this file we prove several versions of Hurwitz's theorem.

If a family of meromorphic functions `F i` converges uniformly on a circle to a function `f`
that has no zeros on this circle, then eventually the number of zeros minus the number of poles
of `F i` in the closed disc is equal to that of `f`.
We also prove local versions of this theorem and deduce facts about limits
of nonvanishing functions and of injective functions.

## Main results

* `TendstoUniformlyOn.eventually_finsum_divisor_closedBall_eq_finsum`,
  `TendstoUniformlyOn.eventually_finsum_mem_closedBall_analyticOrderNatAt_eq`:
  Hurwitz's theorem on a fixed disc, for meromorphic and for holomorphic functions.
* `Complex.eventually_nhdsGT_finsum_divisor_closedBall_eq_of_tendstoLocallyUniformlyOn`,
  `Complex.eventually_nhdsGT_finsum_analyticOrderNatAt_eq_of_tendstoLocallyUniformlyOn`:
  Hurwitz's theorem on all sufficiently small discs centered at a given point,
  for meromorphic and for holomorphic functions.
* `Complex.eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn`:
  a locally uniform limit of nonvanishing holomorphic functions on a preconnected open set
  either is identically zero or does not vanish.
* `Complex.eqOn_const_or_injOn_of_tendstoLocallyUniformlyOn`:
  a locally uniform limit of injective holomorphic functions on a preconnected open set
  is either constant or injective.
-/

public section

open Complex Filter Metric MeromorphicOn Set
open scoped Topology

section DimOne

variable {ι : Type*} {c : ℂ} {r : ℝ} {f : ℂ → ℂ} {F : ι → ℂ → ℂ} {l : Filter ι}

/-- **Hurwitz's theorem**: if a family of functions `F i` meromorphic on a closed disc
and analytic on a neighborhood of its boundary circle converges uniformly on the circle
to a function `f` with the same properties that does not vanish on the circle,
then eventually the number of zeros minus the number of poles of `F i` in the closed disc
is equal to that of `f`. -/
theorem TendstoUniformlyOn.eventually_finsum_divisor_closedBall_eq_finsum
    (hF : TendstoUniformlyOn F f l (sphere c r))
    (hFm : ∀ᶠ i in l, MeromorphicOn (F i) (closedBall c r))
    (hFa : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) (sphere c r))
    (hfm : MeromorphicOn f (closedBall c r))
    (hfa : AnalyticOnNhd ℂ f (sphere c r))
    (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∀ᶠ i in l, ∑ᶠ z, divisor (F i) (closedBall c r) z = ∑ᶠ z, divisor f (closedBall c r) z := by
  rcases l.eq_or_neBot with rfl | hl; · simp
  filter_upwards [hF.eventually_norm_sub_lt (hFa.frequently.mono fun i hi ↦ hi.continuousOn)
    (isCompact_sphere _ _) hf₀, hFm, hFa] with i hi_lt him hia
  exact finsum_divisor_closedBall_eq_of_norm_sub_lt him hfm hia hfa fun z hz ↦
    (hi_lt z hz).trans_le <| by simp

/-- **Hurwitz's theorem** for holomorphic functions:
if a family of functions `F i` complex differentiable on an open disc and continuous on its closure
converges uniformly on the boundary circle
to a function `f` with the same properties that does not vanish on the circle,
then eventually `F i` and `f` have the same number of zeros in the closed disc,
counted with multiplicities. -/
theorem TendstoUniformlyOn.eventually_finsum_mem_closedBall_analyticOrderNatAt_eq
    (hF : TendstoUniformlyOn F f l (sphere c r))
    (hFd : ∀ᶠ i in l, DiffContOnCl ℂ (F i) (ball c r)) (hfd : DiffContOnCl ℂ f (ball c r))
    (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∀ᶠ i in l, ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt (F i) z =
      ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z := by
  rcases l.eq_or_neBot with rfl | hl; · simp
  filter_upwards [hF.eventually_norm_sub_lt (hFd.frequently.mono fun i hi ↦
    hi.continuousOn_ball.mono sphere_subset_closedBall) (isCompact_sphere _ _) hf₀, hFd]
    with i hi_lt hid
  exact finsum_mem_closedBall_analyticOrderNatAt_eq_of_norm_sub_lt hid hfd fun z hz ↦
    (hi_lt z hz).trans_le <| by simp

namespace Complex

variable {U : Set ℂ}

/-- **Hurwitz's theorem**, local version for meromorphic functions.

Let `F i` be a family of functions that converge to `f` locally uniformly
on a punctured neighborhood `U` of `c`.
Suppose that `f` is meromorphic at `c` and is not identically zero near `c`,
and that eventually `F i` is meromorphic on `U ∪ {c}`.
Suppose also that for each sufficiently small circle centered at `c`,
eventually `F i` is analytic on a neighborhood of this circle.

Then for each sufficiently small `r > 0`, eventually the number of zeros minus the number of poles
of `F i` in `closedBall c r`, counted with multiplicities, is equal to the order of `f` at `c`.

We do not assume that `F i` is analytic on `U`,
because the poles of `F i` may depend on `i` and converge to `c`,
as in the example `F n z = (z - 1 / n)⁻¹`, `f z = z⁻¹`, `c = 0`. -/
theorem eventually_nhdsGT_finsum_divisor_closedBall_eq_of_tendstoLocallyUniformlyOn
    (hF : TendstoLocallyUniformlyOn F f l U) (hU : U ∈ 𝓝[≠] c)
    (hFm : ∀ᶠ i in l, MeromorphicOn (F i) (insert c U))
    (hFa : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) (sphere c r))
    (hfm : MeromorphicAt f c) (hf₀ : meromorphicOrderAt f c ≠ ⊤) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ i in l,
      ∑ᶠ z, divisor (F i) (closedBall c r) z = (meromorphicOrderAt f c).untop₀ := by
  have H : ∀ᶠ z in 𝓝 c, z ≠ c → z ∈ U ∧ AnalyticAt ℂ f z ∧ f z ≠ 0 :=
    eventually_nhdsWithin_iff.1 <| (eventually_mem_set.2 hU).and <|
      hfm.eventually_analyticAt.and <|
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hfm).1 hf₀
  filter_upwards [hFa, (eventually_closedBall_subset H).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hFar hr (hr₀ : 0 < r)
  have hsph : ∀ z ∈ sphere c r, z ∈ U ∧ AnalyticAt ℂ f z ∧ f z ≠ 0 := fun z hz ↦
    hr (sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr₀.ne')
  have hsub : closedBall c r ⊆ insert c U := fun z hz ↦
    or_iff_not_imp_left.2 fun hne ↦ (hr hz hne).1
  have hfm' : MeromorphicOn f (closedBall c r) := fun z hz ↦ by
    rcases eq_or_ne z c with rfl | hne
    · exact hfm
    · exact (hr hz hne).2.1.meromorphicAt
  have hdiv : ∑ᶠ z, divisor f (closedBall c r) z = (meromorphicOrderAt f c).untop₀ := by
    rw [finsum_eq_single _ c, hfm'.divisor_apply (mem_closedBall_self hr₀.le)]
    intro z hne
    by_cases hz : z ∈ closedBall c r
    · exact (hr hz hne).2.1.divisor_eq_zero (hr hz hne).2.2
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz
  rw [← hdiv]
  exact (hF.mono fun z hz ↦ (hsph z hz).1).tendstoUniformlyOn (isCompact_sphere c r)
    |>.eventually_finsum_divisor_closedBall_eq_finsum (hFm.mono fun i hi ↦ hi.mono_set hsub) hFar
      hfm' (fun z hz ↦ (hsph z hz).2.1) (fun z hz ↦ (hsph z hz).2.2)

/-- **Hurwitz's theorem**, local version for holomorphic functions.

Let `F i` be a family of functions that converge to `f` locally uniformly
on a neighborhood `U` of `c`.
Suppose that eventually `F i` is complex differentiable on `U`
and `f` is not identically zero in a neighborhood of `c`.

Then for each sufficiently small `r > 0`, eventually the number of zeros of `F i`
in `closedBall c r`, counted with multiplicities, is equal to the order of vanishing of `f` at `c`.
In particular, it is zero if `f c ≠ 0`. -/
theorem eventually_nhdsGT_finsum_analyticOrderNatAt_eq_of_tendstoLocallyUniformlyOn
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hF : TendstoLocallyUniformlyOn F f l U) (hU : U ∈ 𝓝 c) (hf₀ : ¬f =ᶠ[𝓝 c] 0) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ i in l,
      ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt (F i) z = analyticOrderNatAt f c := by
  rcases l.eq_or_neBot with rfl | hl; · simp
  wlog hUo : IsOpen U generalizing U
  · exact this (hFd.mono fun i hi ↦ hi.mono interior_subset) (hF.mono interior_subset)
      (interior_mem_nhds.2 hU) isOpen_interior
  have hFa : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) U := hFd.mono fun i hi ↦ hi.analyticOnNhd hUo
  have hfa : AnalyticAt ℂ f c := (hF.differentiableOn hFd hUo).analyticAt hU
  have hord : (meromorphicOrderAt f c).untop₀ = analyticOrderNatAt f c := by
    rw [hfa.meromorphicOrderAt_eq, analyticOrderNatAt]
    cases analyticOrderAt f c <;> simp
  have hsub : ∀ᶠ r in 𝓝[>] 0, closedBall c r ⊆ U :=
    (eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds
  have key := eventually_nhdsGT_finsum_divisor_closedBall_eq_of_tendstoLocallyUniformlyOn hF
    (mem_nhdsWithin_of_mem_nhds hU)
    (hFa.mono fun i hi ↦ by simpa [insert_eq_of_mem (mem_of_mem_nhds hU)] using hi.meromorphicOn)
    (hsub.mono fun r hr ↦ hFa.mono fun i hi ↦ hi.mono (sphere_subset_closedBall.trans hr))
    hfa.meromorphicAt (by simpa [hfa.meromorphicOrderAt_eq] using mt analyticOrderAt_eq_top.1 hf₀)
  filter_upwards [key, hsub] with r hr hrU
  filter_upwards [hr, hFa] with i hi hia
  zify
  rw [(hia.mono hrU).finsum_mem_analyticOrderNatAt_eq_finsum_divisor, hi, hord]

/-- **Hurwitz's theorem**, local version for holomorphic functions.

This is a version of
`Complex.eventually_nhdsGT_finsum_analyticOrderNatAt_eq_of_tendstoLocallyUniformlyOn`
that claims existence of a single radius `r > 0` such that `closedBall c r ⊆ U`. -/
theorem exists_finsum_analyticOrderNatAt_eq_of_tendstoLocallyUniformlyOn
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hF : TendstoLocallyUniformlyOn F f l U) (hU : U ∈ 𝓝 c) (hf₀ : ¬f =ᶠ[𝓝 c] 0) :
    ∃ r > 0, closedBall c r ⊆ U ∧
      ∀ᶠ i in l, ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt (F i) z = analyticOrderNatAt f c :=
  have := eventually_nhdsGT_finsum_analyticOrderNatAt_eq_of_tendstoLocallyUniformlyOn hFd hF hU hf₀
  eventually_closedBall_subset hU |>.filter_mono nhdsWithin_le_nhds
    |>.and this |>.exists_gt_of_nhdsGT

/-- Auxiliary lemma for `eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn`. -/
private theorem eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn_dim1 [NeBot l]
    (hF₀ : ∀ᶠ i in l, ∀ x ∈ U, F i x ≠ 0) (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hF : TendstoLocallyUniformlyOn F f l U) (hU : U ∈ 𝓝 c) (hf₀ : f c = 0) :
    f =ᶠ[𝓝 c] 0 := by
  contrapose! hf₀
  rcases exists_finsum_analyticOrderNatAt_eq_of_tendstoLocallyUniformlyOn hFd hF hU hf₀
    with ⟨r, hr₀, hrU, hfr⟩
  rcases (hF₀.and hfr).exists with ⟨i, hFi, hfi⟩
  rw [finsum_mem_eq_zero_of_forall_eq_zero, eq_comm, analyticOrderNatAt_eq_zero] at hfi
  · refine hfi.neg_resolve_left ?_ |>.resolve_right hf₀
    grw [← interior_subset (s := U)] at hFd hF
    exact hF.differentiableOn hFd isOpen_interior |>.analyticAt <| interior_mem_nhds.mpr hU
  · intro x hx
    simp [analyticOrderNatAt_eq_zero, hFi x (hrU hx)]

end Complex

end DimOne

namespace Complex

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Filter ι} [l.NeBot]

/-- Let `F i` be a family of nonvanishing holomorphic functions
that converge to `f` locally uniformly on a neighborhood of `c`.
If `f c = 0`, then `f` is identically zero in a neighborhood of `c`. -/
theorem eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn
    {U : Set E} {F : ι → E → ℂ} {f : E → ℂ} {c : E}
    (hF₀ : ∀ᶠ i in l, ∀ x ∈ U, F i x ≠ 0) (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hF : TendstoLocallyUniformlyOn F f l U) (hU : U ∈ 𝓝 c) (hf₀ : f c = 0) :
    f =ᶠ[𝓝 c] 0 := by
  -- Apply the one-dimensional version to the restrictions to complex lines passing through `c`.
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε₀, hε⟩
  filter_upwards [ball_mem_nhds c hε₀] with x hx
  obtain ⟨r, hr₁, hrε⟩ : ∃ r > 1, dist c x * r < ε :=
    continuous_const_mul (dist c x) |>.tendsto' 1 (dist c x) (by simp) |>.eventually_lt_const
      (mem_ball'.mp hx) |>.exists_gt
  have hr₀ : 0 < r := by positivity
  set V : Set ℂ := ball 0 r
  set φ : ℂ →ᵃ[ℂ] E := AffineMap.lineMap c x
  suffices EqOn (f ∘ φ) 0 V by simpa [φ, V, hr₁] using @this 1
  have hφ : Differentiable ℂ φ := by
    have : ⇑φ = fun t : ℂ ↦ t • (x - c) + c := by
      ext t
      simp [φ, AffineMap.lineMap_apply]
    rw [this]
    fun_prop
  have hVU : MapsTo φ V U := by
    simp only [V]
    grw [ball_subset_closedBall]
    refine (lipschitzWith_lineMap c x).mapsTo_closedBall _ _ |>.mono_right ?_
    refine closedBall_subset_ball' ?_ |>.trans hε
    simpa
  replace hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i ∘ φ) V :=
    hFd.mono fun i hi ↦ hi.comp hφ.differentiableOn hVU
  replace hF : TendstoLocallyUniformlyOn (fun n ↦ F n ∘ φ) (f ∘ φ) l V :=
    hF.comp φ hVU hφ.continuous.continuousOn
  have hfa : AnalyticOnNhd ℂ (f ∘ φ) V :=
    hF.differentiableOn hFd isOpen_ball |>.analyticOnNhd isOpen_ball
  have hf₀ : f ∘ ⇑φ =ᶠ[𝓝 0] 0 :=
    eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn_dim1
      (hF₀.mono fun i hi z hz ↦ hi (φ z) (hVU hz)) hFd hF
      (ball_mem_nhds _ hr₀) (by simpa [φ])
  exact hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (z₀ := 0)
    isPreconnected_ball (by simp [V, hr₀]) hf₀

/-- **Hurwitz's theorem**, version for nonvanishing functions:
if a family of nonvanishing holomorphic functions on a preconnected open set `U`
converges to `f` locally uniformly on `U`,
then `f` either is identically zero on `U` or does not vanish on `U`. -/
theorem eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn
    {U : Set E} {F : ι → E → ℂ} {f : E → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hF₀ : ∀ᶠ i in l, ∀ x ∈ U, F i x ≠ 0)
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hF : TendstoLocallyUniformlyOn F f l U) :
    EqOn f 0 U ∨ ∀ x ∈ U, f x ≠ 0 := by
  simp only [EqOn, Pi.zero_apply]
  by_contra! hf₀
  have hfc : ContinuousOn f U := hF.continuousOn <| hFd.frequently.mono fun i hi ↦ hi.continuousOn
  have Ho₁ : IsOpen {x | f =ᶠ[𝓝 x] 0} := isOpen_setOfPred_eventually_nhds
  have Ho₂ : IsOpen (U ∩ {x | f x ≠ 0}) := hfc.isOpen_inter_preimage hUo isOpen_compl_singleton
  have Hmem₁ : ∀ x ∈ U, f x = 0 → f =ᶠ[𝓝 x] 0 := fun x hx ↦
    eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn hF₀ hFd hF (hUo.mem_nhds hx)
  specialize hUc _ _ Ho₁ Ho₂ ?Hsub ?Hne₁ ?Hne₂
  case Hsub => simpa +contextual [subset_def, or_iff_not_imp_right]
  case Hne₁ =>
    rcases hf₀ with ⟨-, x, hxU, hx⟩
    exact ⟨x, hxU, Hmem₁ x hxU hx⟩
  case Hne₂ =>
    rcases hf₀ with ⟨⟨x, hxU, hx⟩, -⟩
    exact ⟨x, hxU, hxU, hx⟩
  rcases hUc with ⟨x, -, hx₁, -, hx₂⟩
  exact hx₂ hx₁.self_of_nhds

/-- **Hurwitz's theorem**, version for injective functions:
if a family of injective holomorphic functions on a preconnected open set `U`
converges to `f` locally uniformly on `U`,
then `f` is either constant on `U` or injective on `U`. -/
theorem eqOn_const_or_injOn_of_tendstoLocallyUniformlyOn
    {U : Set ℂ} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hFi : ∀ᶠ i in l, InjOn (F i) U)
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hF : TendstoLocallyUniformlyOn F f l U) :
    (∃ C, EqOn f (Function.const ℂ C) U) ∨ InjOn f U := by
  rw [or_iff_not_imp_left]
  intro hfU x hx y hy hxy
  by_contra! hne
  obtain ⟨r, hr₀, hrU, hry⟩ : ∃ r > 0, ball x r ⊆ U ∧ y ∉ ball x r := by
    simp_rw [← subset_compl_singleton_iff, ← subset_inter_iff, ← Metric.mem_nhds_iff]
    simp [hUo.mem_nhds hx, hne]
  have hF_sub : TendstoLocallyUniformlyOn (fun i z ↦ F i z - F i y) (f · - f y) l (ball x r) := by
    refine (hF.mono hrU).fun_sub <|
      (Tendsto.tendstoUniformly_const ?_).tendstoUniformlyOn.tendstoLocallyUniformlyOn
    exact hF.tendsto_at hy
  refine eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn isOpen_ball isPreconnected_ball
    (hFi.mono fun i hi z hz ↦ ?_) ?_ hF_sub |>.resolve_left ?_ x (by simpa) (by rwa [sub_eq_zero])
  · rw [sub_ne_zero, hi.ne_iff (hrU hz) hy]
    exact ne_of_mem_of_not_mem hz hry
  · exact hFd.mono fun i hi ↦ hi.mono hrU |>.sub_const _
  · intro heq
    refine hfU ⟨f y, ?_⟩
    refine hF.differentiableOn hFd hUo |>.analyticOnNhd hUo
      |>.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc hx ?_
    exact heq.eventuallyEq_of_mem (ball_mem_nhds _ hr₀) |>.mono fun z hz ↦ sub_eq_zero.mp hz

end Complex
