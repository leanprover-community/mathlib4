module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected

/-!
TODO
-/

open Filter Metric Set
open scoped Real Topology

public section


namespace Complex

theorem circleIntegral_logDeriv_eq_finsum_analyticOrderNatAdd {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hf₀ : ∀ z ∈ sphere c R, f z ≠ 0) (hR : 0 ≤ R) :
    ∮ z in C(c, R), logDeriv f z = (2 * π * I) * (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z : ℕ) := by
  have hf₀' : ¬EqOn f 0 (closedBall c R) := fun h ↦
    hf₀ (c + R) (by simp [hR]) <| h (by simp [abs_of_nonneg hR])
  rcases hf.exists_finset_mem_iff_eq_zero (isCompact_closedBall _ _) isPreconnected_closedBall
    hf₀' with ⟨s, hs⟩
  rcases hf.exists_eq_prod_sub_pow_analyticOrderNatAt_smul_ne_zero isPreconnected_closedBall
    hf₀' hs with ⟨g, hga, hg₀, hfg⟩
  have hne : ∀ z ∈ sphere c R, ∀ w ∈ s, z - w ≠ 0 := by
    simp only [sub_ne_zero]
    rintro z hz w hw rfl
    rw [hs] at hw
    exact hf₀ _ hz hw.2
  have hs_sub : ↑s ⊆ ball c R := by
    simp only [← closedBall_sdiff_sphere, Set.subset_def, Finset.mem_coe, hs, Set.mem_sdiff]
    exact fun _ ↦ And.imp_right <| imp_not_comm.mpr <| hf₀ _
  have hleft : EqOn (logDeriv f)
      (fun z ↦ (∑ w ∈ s, analyticOrderNatAt f w / (z - w)) + logDeriv g z) (sphere c R) := by
    intro z hz
    conv_lhs => rw [funext hfg]
    simp only [smul_eq_mul]
    rw [logDeriv_fun_mul, logDeriv_fun_prod]
    · congr 2 with w
      rw [logDeriv_fun_pow (by fun_prop), logDeriv]
      simp [div_eq_mul_inv]
    · intro w hw
      apply pow_ne_zero
      exact hne z hz w hw
    · intros
      fun_prop
    · rw [Finset.prod_ne_zero_iff]
      exact fun w hw ↦ pow_ne_zero _ (hne z hz w hw)
    · specialize hf₀ z hz
      rw [hfg] at hf₀
      exact right_ne_zero_of_smul hf₀
    · fun_prop
    · exact hga _ (sphere_subset_closedBall hz) |>.differentiableAt
  have hfint : ∀ z ∈ s, CircleIntegrable (fun w ↦ analyticOrderNatAt f z / (w - z)) c R := by
    intro z hzs
    simp only [div_eq_mul_inv]
    refine .const_mul (circleIntegrable_sub_inv_iff.mpr <| .inr fun hz ↦ ?_) _
    exact hf₀ z (by rwa [← abs_of_nonneg hR]) <| ((hs _).mp hzs).2
  have hdcl : DiffContOnCl ℂ (logDeriv g) (ball c R) :=
    hga.deriv.div hga hg₀ |>.differentiableOn.diffContOnCl_ball subset_rfl
  rw [circleIntegral.integral_congr hR hleft, finsum_mem_eq_sum_of_subset (t := s),
    circleIntegral.integral_add, circleIntegral.integral_fun_sum,
    DiffContOnCl.circleIntegral_eq_zero hR, add_zero, Nat.cast_sum, Finset.mul_sum] <;>
    try assumption
  · refine Finset.sum_congr rfl fun z hz ↦ ?_
    exact DiffContOnCl.circleIntegral_div_sub_of_diffContOnCl diffContOnCl_const (hs_sub hz)
  · exact .fun_sum _ hfint
  · exact hdcl.continuousOn_ball.mono sphere_subset_closedBall |>.circleIntegrable hR
  · simp +contextual [Set.subset_def, hs, le_of_lt, apply_eq_zero_of_analyticOrderNatAt_ne_zero]

theorem finsum_analyticOrderNatAt_eq_of_dist_circleIntegral_logDeriv_lt
    {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hf₀ : ∀ z ∈ sphere c R, f z ≠ 0)
    (hg : AnalyticOnNhd ℂ g (closedBall c R)) (hg₀ : ∀ z ∈ sphere c R, g z ≠ 0)
    (hR : 0 ≤ R)
    (hdist : dist (∮ z in C(c, R), logDeriv f z) (∮ z in C(c, R), logDeriv g z) < 2 * π) :
    ∑ᶠ z ∈ ball c R, analyticOrderNatAt f z = ∑ᶠ z ∈ ball c R, analyticOrderNatAt g z := by
  contrapose! hdist
  rw [circleIntegral_logDeriv_eq_finsum_analyticOrderNatAdd hf hf₀ hR,
    circleIntegral_logDeriv_eq_finsum_analyticOrderNatAdd hg hg₀ hR]
  simpa (disch := positivity) [le_mul_iff_one_le_right, dist_natCast_natCast]
    using Nat.pairwise_one_le_dist hdist

/-- **Hurwitz theorem**. Let `F : ι → ℂ → ℂ` be a family of functions
that converge to `f` locally uniformly on a neighborhood `U` of `c` along a filter `l`.
Suppose that `F i` is complex differentiable eventually along `l`
and `f` is not identically zero in a neighborhood of `c`.

Then for sufficiently small positive `r`, eventually along `l`,
the sum of the analytic orders of all zeros `F i` in `Metric.ball c r`
equals the analytic order of `f` at `c`.
In particular, it's zero if `f c ≠ 0`. -/
theorem eventually_nhdsGT_finsum_analyticOrderNatAt_eq_of_tendstoLocallyUniformlyOn
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {c : ℂ} {U : Set ℂ}
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hf : TendstoLocallyUniformlyOn F f l U) (hU : U ∈ 𝓝 c) (hf₀ : ¬f =ᶠ[𝓝 c] 0) :
    ∀ᶠ r in 𝓝[>] 0,
      ∀ᶠ i in l, ∑ᶠ z ∈ ball c r, analyticOrderNatAt (F i) z = analyticOrderNatAt f c := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  wlog hU' : IsOpen U ∧ ∀ z ∈ U \ {c}, f z ≠ 0 generalizing U
  · replace hf₀ : ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 := by
      grw [← interior_subset (s := U)] at hf hFd
      exact hf.differentiableOn hFd isOpen_interior
        |>.analyticOnNhd isOpen_interior c (mem_interior_iff_mem_nhds.mpr hU)
        |>.eventually_eq_zero_or_eventually_ne_zero.resolve_left hf₀
    rw [eventually_nhdsWithin_iff] at hf₀
    rcases Metric.eventually_nhds_iff_ball.mp (hf₀.and <| eventually_mem_set.mpr hU)
      with ⟨R, hR₀, hR⟩
    have hRU : ball c R ⊆ U := fun z hz ↦ (hR z hz).2
    grw [← hRU] at hFd hf
    exact this hFd hf (ball_mem_nhds c hR₀) ⟨isOpen_ball, fun z hz ↦ (hR z hz.1).1 hz.2⟩
  clear hf₀ -- TODO use replacing hf₀
  rcases hU' with ⟨hUo, hf₀⟩
  simp only [eventually_nhdsWithin_iff, mem_Ioi]
  refine eventually_closedBall_subset hU |>.mono fun r hrU hr₀ ↦ ?_
  obtain ⟨V, hVU, hVo, hVr, hfV, hFV⟩ :
      ∃ V ⊆ U, IsOpen V ∧ sphere c r ⊆ V ∧ (∀ z ∈ V, f z ≠ 0) ∧ ∀ᶠ i in l, ∀ z ∈ V, F i z ≠ 0 := by
    obtain ⟨K, hKc, hrK, hKU⟩ : ∃ K, IsCompact K ∧ sphere c r ⊆ interior K ∧ K ⊆ U \ {c} := by
      refine exists_compact_between (isCompact_sphere c r) (hUo.sdiff isClosed_singleton) ?_
      refine subset_sdiff_singleton (sphere_subset_closedBall.trans hrU) ?_
      simp [hr₀.ne]
    grw [← hKU] at hf₀
    refine ⟨interior K, interior_subset.trans <| hKU.trans sdiff_subset, isOpen_interior, hrK, ?_⟩
    grw [interior_subset]
    refine ⟨hf₀, ?_⟩
    refine hf.mono (hKU.trans sdiff_subset) |>.tendstoUniformlyOn hKc
      |>.eventually_forall_ne hKc ?_ continuousOn_const hf₀
    exact (hFd.frequently.mono fun i hi ↦ hi.continuousOn.mono (hKU.trans sdiff_subset))
  have hlogDeriv :
      Tendsto (fun i ↦ ∮ z in C(c, r), logDeriv (F i) z) l (𝓝 (∮ z in C(c, r), logDeriv f z)) := by
    grw [← hVU] at hFd hf
    apply TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn hr₀.le
    · filter_upwards [hFd, hFV] with i hi hi₀
      exact hi |>.logDeriv hVo hi₀ |>.continuousOn.mono hVr
    · exact hf.logDeriv hFd hVo hfV |>.mono hVr |>.tendstoUniformlyOn (isCompact_sphere _ _)
  filter_upwards [
    hFd,
    hFV,
    Metric.tendsto_nhds.mp hlogDeriv (2 * π) (by positivity)
    ] with i hFid hFiV hi_dist
  rw [finsum_analyticOrderNatAt_eq_of_dist_circleIntegral_logDeriv_lt _ _ _ _ _ hi_dist,
    finsum_mem_eq_sum_of_subset, Finset.sum_singleton]
  · rintro z ⟨hzr, hfz⟩
    rw [Finset.coe_singleton, mem_singleton_iff]
    contrapose! hfz
    simp [analyticOrderNatAt_eq_zero, hf₀ z ⟨hrU <| ball_subset_closedBall hzr, hfz⟩]
  · simpa
  · exact hFid.analyticOnNhd hUo |>.mono hrU
  · exact fun z hz ↦ hFiV z <| hVr hz
  · exact hf.differentiableOn hFd hUo |>.analyticOnNhd hUo |>.mono hrU
  · exact fun z hz ↦ hfV z <| hVr hz
  · exact hr₀.le

/-- **Hurwitz theorem**. Let `F : ι → ℂ → ℂ` be a family of functions
that converge to `f` locally uniformly on a neighborhood `U` of `c` along a filter `l`.
Suppose that `F i` is complex differentiable eventually along `l`
and `f` is not identically zero in a neighborhood of `c`.

Then for sufficiently small positive `r`, eventually along `l`,
the sum of the analytic orders of all zeros `F i` in `Metric.ball c r`
equals the analytic order of `f` at `c`.
In particular, it's zero if `f c ≠ 0`. -/
theorem exists_finsum_analyticOrderNatAt_eq_of_tendstoLocallyUniformlyOn
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {c : ℂ} {U : Set ℂ}
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hf : TendstoLocallyUniformlyOn F f l U) (hU : U ∈ 𝓝 c) (hf₀ : ¬f =ᶠ[𝓝 c] 0) :
    ∃ r > 0, closedBall c r ⊆ U ∧
      ∀ᶠ i in l, ∑ᶠ z ∈ ball c r, analyticOrderNatAt (F i) z = analyticOrderNatAt f c :=
  have := eventually_nhdsGT_finsum_analyticOrderNatAt_eq_of_tendstoLocallyUniformlyOn hFd hf hU hf₀
  eventually_closedBall_subset hU |>.filter_mono nhdsWithin_le_nhds
    |>.and this |>.exists_gt_of_nhdsGT

private theorem eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn_dim1
    {ι : Type*} {U : Set ℂ} {l : Filter ι} [NeBot l] {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {c : ℂ}
    (hF : ∀ᶠ i in l, ∀ x ∈ U, F i x ≠ 0) (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hf : TendstoLocallyUniformlyOn F f l U) (hU : U ∈ 𝓝 c) (hf₀ : f c = 0) :
    f =ᶠ[𝓝 c] 0 := by
  contrapose! hf₀
  rcases exists_finsum_analyticOrderNatAt_eq_of_tendstoLocallyUniformlyOn hFd hf hU hf₀
    with ⟨r, hr₀, hrU, hfr⟩
  rcases (hF.and <| hFd.and hfr).exists with ⟨i, hFi, hFdi, hfi⟩
  rw [finsum_mem_eq_zero_of_forall_eq_zero, eq_comm, analyticOrderNatAt_eq_zero] at hfi
  · refine hfi.neg_resolve_left ?_ |>.resolve_right hf₀
    grw [← interior_subset (s := U)] at hFd hf
    exact hf.differentiableOn hFd isOpen_interior |>.analyticAt <| interior_mem_nhds.mpr hU
  · intro x hx
    simp [analyticOrderNatAt_eq_zero, hFi x (hrU <| ball_subset_closedBall hx)]

theorem eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn'
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {l : Filter ι} [l.NeBot]
    {F : ι → E → ℂ} {f : E → ℂ} {c : E}
    (hF : ∀ᶠ i in l, ∀ x ∈ U, F i x ≠ 0)
    (hFd : ∀ᶠ i in l, ∀ x ∈ U, ∀ v, LineDifferentiableWithinAt ℂ (F i) U x v)
    (hf : TendstoLocallyUniformlyOn F f l U) (hU : U ∈ 𝓝 c) (hf₀ : f c = 0) :
    f =ᶠ[𝓝 c] 0 := by
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε₀, hε⟩
  filter_upwards [ball_mem_nhds c hε₀] with x hx
  obtain ⟨r, hr₁, hrε⟩ : ∃ r > 1, dist c x * r < ε :=
    continuous_const_mul (dist c x) |>.tendsto' 1 (dist c x) (by simp) |>.eventually_lt_const
      (mem_ball'.mp hx) |>.exists_gt
  have hr₀ : 0 < r := by positivity
  set V : Set ℂ := ball 0 r
  set φ : ℂ →ᵃ[ℂ] E := AffineMap.lineMap c x
  suffices EqOn (f ∘ φ) 0 V by simpa [φ, V, hr₁] using @this 1
  have hVU : MapsTo φ V U := by
    simp only [V]
    grw [ball_subset_closedBall]
    refine (lipschitzWith_lineMap c x).mapsTo_closedBall _ _ |>.mono_right ?_
    refine closedBall_subset_ball' ?_ |>.trans hε
    simpa
  replace hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i ∘ φ) V := by
    refine hFd.mono fun i hi z hz ↦ DifferentiableAt.differentiableWithinAt ?_
    -- TODO: move to a lemma about LineDifferentiableWithinAt
    rw [differentiableAt_iff_comp_add_const (b := z), sub_self]
    have H w : φ (w + z) = φ z + w • (x - c) := by
      simp [φ, AffineMap.lineMap_apply]
      module
    convert hi (φ z) (hVU hz) (x - c) |>.differentiableAt ?_ with w
    · simp [H]
    · have := isOpen_ball.mem_nhds hz
      rw [← map_add_right_nhds_zero, mem_map] at this
      filter_upwards [this] with w hw
      simpa [H] using hVU hw
  replace hf : TendstoLocallyUniformlyOn (fun n ↦ F n ∘ φ) (f ∘ φ) l V :=
    hf.comp φ hVU (by fun_prop)
  have hfa : AnalyticOnNhd ℂ (f ∘ φ) V :=
    hf.differentiableOn hFd isOpen_ball |>.analyticOnNhd isOpen_ball
  have hf₀ : f ∘ ⇑φ =ᶠ[𝓝 0] 0 :=
    eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn_dim1
      (hF.mono fun i hi z hz ↦ hi (φ z) (hVU hz)) hFd hf
      (ball_mem_nhds _ hr₀) (by simpa [φ])
  exact hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (z₀ := 0)
    isPreconnected_ball (by simp [V, hr₀]) hf₀

theorem eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {l : Filter ι} [l.NeBot]
    {F : ι → E → ℂ} {f : E → ℂ} {c : E}
    (hF : ∀ᶠ i in l, ∀ x ∈ U, F i x ≠ 0) (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hf : TendstoLocallyUniformlyOn F f l U) (hU : U ∈ 𝓝 c) (hf₀ : f c = 0) :
    f =ᶠ[𝓝 c] 0 := by
  refine eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn' hF ?_ hf hU hf₀
  exact hFd.mono fun i hi x hx v ↦ (hi x hx).lineDifferentiableWithinAt

theorem eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {U : Set E} {l : Filter ι} [l.NeBot] {F : ι → E → ℂ} {f : E → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hF : ∀ᶠ i in l, ∀ x ∈ U, F i x ≠ 0)
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hf : TendstoLocallyUniformlyOn F f l U) :
    EqOn f 0 U ∨ ∀ x ∈ U, f x ≠ 0 := by
  simp only [EqOn, Pi.zero_apply]
  by_contra! hf₀
  have hfc : ContinuousOn f U := hf.continuousOn <| hFd.frequently.mono fun i hi ↦ hi.continuousOn
  have Ho₁ : IsOpen {x | f =ᶠ[𝓝 x] 0} := isOpen_setOfPred_eventually_nhds
  have Ho₂ : IsOpen (U ∩ {x | f x ≠ 0}) := hfc.isOpen_inter_preimage hUo isOpen_compl_singleton
  have Hmem₁ : ∀ x ∈ U, f x = 0 → f =ᶠ[𝓝 x] 0 := fun x hx ↦
    eventuallyEq_zero_of_eq_zero_of_tendstoLocallyUniformlyOn hF hFd hf (hUo.mem_nhds hx)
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

theorem eqOn_const_or_injOn_of_tendstoLocallyUniformlyOn {ι : Type*} {U : Set ℂ}
    {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hF : ∀ᶠ i in l, InjOn (F i) U)
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hf : TendstoLocallyUniformlyOn F f l U) :
    (∃ C, EqOn f (Function.const ℂ C) U) ∨ InjOn f U := by
  rw [or_iff_not_imp_left]
  intro hfU x hx y hy hxy
  by_contra! hne
  obtain ⟨r, hr₀, hrU, hry⟩ : ∃ r > 0, ball x r ⊆ U ∧ y ∉ ball x r := by
    simp_rw [← subset_compl_singleton_iff, ← subset_inter_iff, ← Metric.mem_nhds_iff]
    simp [hUo.mem_nhds hx, hne]
  have hf_sub : TendstoLocallyUniformlyOn (fun i z ↦ F i z - F i y) (f · - f y) l (ball x r) := by
    refine (hf.mono hrU).fun_sub <|
      (Tendsto.tendstoUniformly_const ?_).tendstoUniformlyOn.tendstoLocallyUniformlyOn
    exact hf.tendsto_at hy
  refine eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn isOpen_ball isPreconnected_ball
    (hF.mono fun i hi z hz ↦ ?_) ?_ hf_sub |>.resolve_left ?_ x (by simpa) (by rwa [sub_eq_zero])
  · rw [sub_ne_zero, hi.ne_iff (hrU hz) hy]
    exact ne_of_mem_of_not_mem hz hry
  · exact hFd.mono fun i hi ↦ hi.mono hrU |>.sub_const _
  · intro heq
    refine hfU ⟨f y, ?_⟩
    refine hf.differentiableOn hFd hUo |>.analyticOnNhd hUo
      |>.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc hx ?_
    exact heq.eventuallyEq_of_mem (ball_mem_nhds _ hr₀) |>.mono fun z hz ↦ sub_eq_zero.mp hz

end Complex
