module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Divisor

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
-/

public section

open Filter Function MeromorphicOn Metric
open scoped Real Topology

protected theorem TendstoUniformlyOn.eventually_norm_sub_lt {ι X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] {l : Filter ι} {s : Set X} {F : ι → X → E} {f : X → E}
    (hF : TendstoUniformlyOn F f l s) (hFc : ∃ᶠ i in l, ContinuousOn (F i) s)
    (hs : IsCompact s) (hf₀ : ∀ x ∈ s, f x ≠ 0) :
    ∀ᶠ i in l, ∀ x ∈ s, ‖F i x - f x‖ < ‖f x‖ := by
  obtain ⟨a, ha₀, ha⟩ : ∃ a, 0 < a ∧ ∀ b ∈ s, a ≤ ‖f b‖ :=
    hs.exists_forall_le' (hF.continuousOn hFc).norm <| by simpa
  refine Metric.tendstoUniformlyOn_iff.mp hF a ha₀ |>.mono fun i hi z hz ↦ ?_
  rw [← dist_eq_norm']
  exact (hi z hz).trans_le (ha z hz)

namespace Complex

variable {c : ℂ} {r : ℝ} {f g : ℂ → ℂ}

theorem mem_slitPlane_iff_re_lt_norm {z : ℂ} : z ∈ slitPlane ↔ -‖z‖ < z.re := by
  rw [mem_slitPlane_iff]
  cases le_or_gt z.re 0 with
  | inl hle =>
    rw [neg_lt_iff_pos_add, ← neg_lt_iff_pos_add',
      ← sq_lt_sq₀ (neg_nonneg_of_nonpos hle) (norm_nonneg z), Complex.sq_norm, normSq_apply]
    simp [hle.not_gt, ← sq, sq_pos_iff]
  | inr hgt =>
    simp [hgt, (neg_nonpos_of_nonneg (norm_nonneg z)).trans_lt]

theorem mem_slitPlane_iff_norm_sub_one_lt {z : ℂ} : z ∈ slitPlane ↔ ‖z - 1‖ < ‖z‖ + 1 := by
  rw [← sq_lt_sq₀ (by positivity) (by positivity), mem_slitPlane_iff_re_lt_norm]
  simp [add_sq, Complex.sq_norm, normSq_apply]
  grind

theorem div_mem_slitPlane_iff_triangle {z w : ℂ} : z / w ∈ slitPlane ↔ ‖z - w‖ < ‖z‖ + ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw₀
  · simp
  · rw [mem_slitPlane_iff_norm_sub_one_lt, div_sub_one hw₀, norm_div]
    simp [field]


/-- If two functions `f g : ℂ → ℂ` are analytic on a neighborhood of the circle `sphere c r`
and never have opposite directions, `‖f z - g z‖ < ‖f z‖ + ‖g z‖` for all `z ∈ sphere c r`,
then the integrals of `logDeriv f` and of `logDeriv g` over the circle are equal.
-/
theorem circleIntegral_logDeriv_congr_of_norm_sub_lt (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ f (sphere c r)) (hg : AnalyticOnNhd ℂ g (sphere c r))
    (hfg : ∀ z ∈ sphere c r, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    ∮ z in C(c, r), logDeriv f z = ∮ z in C(c, r), logDeriv g z := by
  have hf₀ : ∀ z ∈ sphere c r, f z ≠ 0 := fun z hz hfz ↦ by simpa [hfz] using hfg z hz
  have hg₀ : ∀ z ∈ sphere c r, g z ≠ 0 := fun z hz hgz ↦ by simpa [hgz] using hfg z hz
  have hflog : AnalyticOnNhd ℂ (logDeriv f) (sphere c r) := hf.deriv.div hf hf₀
  have hglog : AnalyticOnNhd ℂ (logDeriv g) (sphere c r) := hg.deriv.div hg hg₀
  have hslit : ∀ z ∈ sphere c r, f z / g z ∈ slitPlane := by
    intro z hz
    rw [div_mem_slitPlane_iff_triangle]
    exact hfg z hz
  have hfg_diff : ∀ z ∈ sphere c r, DifferentiableAt ℂ (f / g) z := by
    intro z hz
    exact (hf z hz).differentiableAt.div (hg z hz).differentiableAt (hg₀ z hz)
  rw [← sub_eq_zero, ← circleIntegral.integral_sub (hflog.continuousOn.circleIntegrable hr)
    (hglog.continuousOn.circleIntegrable hr),
    ← circleIntegral.integral_deriv_of_differentiableAt hr (f := log ∘ (f / g))]
  · refine circleIntegral.integral_congr hr fun z hz ↦ ?_
    rw [Complex.deriv_log_comp_eq_logDeriv, logDeriv_div]
    · exact hf₀ z hz
    · exact hg₀ z hz
    · exact (hf z hz).differentiableAt
    · exact (hg z hz).differentiableAt
    · exact hfg_diff z hz
    · exact hslit z hz
  · exact fun z hz ↦ differentiableAt_log (hslit z hz) |>.comp z (hfg_diff z hz)

theorem circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (hr : 0 ≤ r)
    (hf_ball : MeromorphicOn f (closedBall c r)) (hf_sphere : AnalyticOnNhd ℂ f (sphere c r))
    (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) {g' : ℂ → E} (hg' : DiffContOnCl ℂ g' (ball c r)) :
    ∮ z in C(c, r), logDeriv f z • g' z =
      (2 * π * I) • ∑ᶠ z, divisor f (closedBall c r) z • g' z := by
  set B := closedBall c r
  set S := sphere c r
  set d := divisor f B
  have htop : ∀ z ∈ B, meromorphicOrderAt f z ≠ ⊤ := by
    intro z hz hfz
    rcases NormedSpace.sphere_nonempty (x := c) |>.mpr hr with ⟨w, hw⟩
    refine hf₀ w hw <| apply_eq_zero_of_analyticOrderAt_ne_zero fun hfw ↦ ?_
    have : meromorphicOrderAt f w = ⊤ :=
      hf_ball.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_closedBall hz
        (sphere_subset_closedBall hw) hfz
    simp [(hf_sphere w hw).meromorphicOrderAt_eq, hfw] at this
  have hdfin : d.support.Finite := (divisor _ _).finiteSupport (isCompact_closedBall _ _)
  obtain ⟨s, hs⟩ : ∃ s : Finset ℂ, d.support = s := ⟨hdfin.toFinset, by simp⟩
  rcases hf_ball.extract_zeros_poles_eqOn htop hdfin with ⟨g, hga, hg₀, hfg⟩
  have hd₀ : ∀ x ∈ sphere c r, d x = 0 := fun  x hx ↦
    (hf_sphere x hx).divisor_eq_zero (hf₀ x hx)
  calc
    ∮ z in C(c, r), logDeriv f z • g' z
      = ∮ z in C(c, r), logDeriv (factorizedRational d * g) z • g' z := by
      apply circleIntegral.integral_congr hr
      intro x hx
      refine congrArg (· • g' x) ?_
      refine logDeriv_congr_nhds ?_ |>.eq_of_nhds
      exact hfg.eventuallyEq_of_mem <| (hf_sphere x hx).eventually_analyticAt.mono fun _ h _ ↦ h
    _ = ∮ z in C(c, r), (∑ w ∈ s, (d w / (z - w)) • g' z) + (logDeriv g z) • g' z := by
      apply circleIntegral.integral_congr hr
      intro x hx
      specialize @hf₀ x hx
      rw [hfg (fun _ ↦ hf_sphere x hx), Pi.smul_apply', smul_ne_zero_iff] at hf₀
      simp only
      rw [logDeriv_mul, Function.FactorizedRational.logDeriv_eq_sum (hd₀ x hx) hs.le, add_smul,
        Finset.sum_smul]
      · exact hf₀.left
      · exact hf₀.right
      · exact FactorizedRational.analyticAt (hd₀ x hx).ge |>.differentiableAt
      · exact (hga x <| sphere_subset_closedBall hx).differentiableAt
    _ = ∑ w ∈ s, ∮ z in C(c, r), (d w / (z - w)) • g' z := by
      have Hi : ∀ z ∈ s, CircleIntegrable (fun w ↦ (d z / (w - z)) • g' w) c r := by
        intro z hz
        refine ContinuousOn.circleIntegrable hr ?_
        refine continuousOn_const.div (by fun_prop) (fun x hx ↦ ?_) |>.smul ?_
        · rw [sub_ne_zero]
          rintro rfl
          rw [← Finset.mem_coe, ← hs, mem_support] at hz
          exact hz <| hd₀ x hx
        · exact hg'.continuousOn_ball.mono sphere_subset_closedBall
      rw [circleIntegral.integral_add, circleIntegral.integral_fun_sum,
        DiffContOnCl.circleIntegral_eq_zero hr, add_zero]
      · exact hga.deriv.div hga hg₀ |>.differentiableOn.diffContOnCl_ball subset_rfl |>.smul hg'
      · exact Hi
      · exact .fun_sum _ Hi
      · refine hga.deriv.div hga hg₀ |>.continuousOn.mono sphere_subset_closedBall |>.smul ?_
          |>.circleIntegrable hr
        exact hg'.continuousOn_ball.mono sphere_subset_closedBall
    _ = (2 * π * I) • ∑ z ∈ s, d z • g' z := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz' : z ∈ ball c r := by
        rw [← Finset.mem_coe, ← hs, mem_support] at hz
        rw [← closedBall_sdiff_sphere]
        exact ⟨d.mem_of_apply_ne_zero hz, mt (hd₀ z) hz⟩
      simp only [div_eq_inv_mul, mul_smul, Int.cast_smul_eq_zsmul]
      rw [DiffContOnCl.circleIntegral_sub_inv_smul _ hz']
      · simp [mul_smul]
      · exact hg'.const_smul (d z)
    _ = (2 * π * I) • ∑ᶠ z, d z • g' z := by
      congr 1
      rw [finsum_eq_sum_of_support_subset]
      rw [← hs]
      simp +contextual [not_imp_not]

theorem circleIntegral_logDeriv_eq_finsum_divisor_closedBall (hr : 0 ≤ r)
    (hf_ball : MeromorphicOn f (closedBall c r)) (hf_sphere : AnalyticOnNhd ℂ f (sphere c r))
    (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∮ z in C(c, r), logDeriv f z = (2 * π * I) • ∑ᶠ z, (divisor f (closedBall c r) z : ℂ) := by
  simpa using circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall hr
    hf_ball hf_sphere hf₀ (diffContOnCl_const (c := (1 : ℂ)))

theorem finsum_divisor_closedBall_eq_of_norm_sub_lt
    (hfm : MeromorphicOn f (closedBall c r)) (hgm : MeromorphicOn g (closedBall c r))
    (hfa : AnalyticOnNhd ℂ f (sphere c r)) (hga : AnalyticOnNhd ℂ g (sphere c r))
    (hfg : ∀ z ∈ sphere c r, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    ∑ᶠ z, divisor f (closedBall c r) z = ∑ᶠ z, divisor g (closedBall c r) z := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [hr]
  · have hf₀ : ∀ z ∈ sphere c r, f z ≠ 0 := fun z hz hfz ↦ by simpa [hfz] using hfg z hz
    have hg₀ : ∀ z ∈ sphere c r, g z ≠ 0 := fun z hz hgz ↦ by simpa [hgz] using hfg z hz
    simpa [circleIntegral_logDeriv_eq_finsum_divisor_closedBall hr hfm hfa hf₀,
      circleIntegral_logDeriv_eq_finsum_divisor_closedBall hr hgm hga hg₀, ← Int.cast_finsum']
      using circleIntegral_logDeriv_congr_of_norm_sub_lt hr hfa hga hfg

/-- For an analytic function, the number of zeros in a set
is equal to the number of zeros and poles. -/
theorem finsum_mem_analyticOrderNatAt_eq_finsum_divisor {s : Set ℂ} (hs : AnalyticOnNhd ℂ f s) :
    ∑ᶠ z ∈ s, (analyticOrderNatAt f z : ℤ) = ∑ᶠ z, divisor f s z := by
  classical
  refine finsum_congr fun z ↦ ?_
  by_cases hzs : z ∈ s
  · simp [hzs, (hs z hzs).divisor_apply hs.meromorphicOn]
  · simp [hzs]

theorem finsum_mem_closedBall_analyticOrderNatAt_eq_of_norm_sub_lt
    (hf : DiffContOnCl ℂ f (ball c r)) (hg : DiffContOnCl ℂ g (ball c r))
    (hfg : ∀ z ∈ sphere c r, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z =
      ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt g z := by
  obtain ⟨r', hr'r, hfgr'⟩ :
      ∃ r' < r, ∀ z ∈ closedBall c r \ ball c r', ‖f z - g z‖ < ‖f z‖ + ‖g z‖ := by
    set K := {z ∈ closedBall c r | ‖f z - g z‖ ≥ ‖f z‖ + ‖g z‖}
    have hKc : IsCompact K := by
      refine .of_isClosed_subset (isCompact_closedBall c r) ?_ (Set.sep_subset _ _)
      exact isClosed_closedBall.isClosed_le
        (hf.continuousOn_ball.norm.add hg.continuousOn_ball.norm)
        (hf.continuousOn_ball.sub hg.continuousOn_ball).norm
    obtain ⟨r', hr'r, hr'⟩ : ∃ r' < r, ∀ z ∈ K, dist z c ≤ r' := by
      refine hKc.exists_forall_ge' (continuous_id.dist continuous_const).continuousOn fun x hx ↦ ?_
      contrapose! hx
      simp_all [K, dist_eq_norm, le_antisymm hx]
    rcases exists_between hr'r with ⟨r'', h⟩
    refine ⟨r'', h.right, fun z hz ↦ ?_⟩
    contrapose! hz
    simp_all [K, h.left.trans_le']
  calc
    ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z
      = ∑ᶠ z ∈ closedBall c r', analyticOrderNatAt f z := by
      classical
      refine finsum_congr fun z ↦ .symm <|
        finsum_eq_of_imp (fun hz ↦ closedBall_subset_closedBall hr'r.le hz) (fun _ ↦ rfl) ?_
      refine fun hzr hzr' ↦ analyticOrderNatAt_eq_zero.mpr <| .inr <| .inl fun hz₀ ↦ ?_
      simpa [hz₀] using hfgr' z ⟨hzr, by grw [ball_subset_closedBall]; exact hzr'⟩
    _ = ∑ᶠ z ∈ closedBall c r', analyticOrderNatAt g z := by
      zify
      replace hf := hf.differentiableOn.analyticOnNhd isOpen_ball |>.mono
        <| closedBall_subset_ball hr'r
      replace hg := hg.differentiableOn.analyticOnNhd isOpen_ball |>.mono
        <| closedBall_subset_ball hr'r
      rw [finsum_mem_analyticOrderNatAt_eq_finsum_divisor,
        finsum_mem_analyticOrderNatAt_eq_finsum_divisor,
        finsum_divisor_closedBall_eq_of_norm_sub_lt]
      · exact hf.meromorphicOn
      · exact hg.meromorphicOn
      · exact hf.mono sphere_subset_closedBall
      · exact hg.mono sphere_subset_closedBall
      · simp_all [dist_eq_norm, hr'r.le]
      · exact hg
      · exact hf
    _ = ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt g z := by
      classical
      refine finsum_congr fun z ↦
        finsum_eq_of_imp (fun hz ↦ closedBall_subset_closedBall hr'r.le hz) (fun _ ↦ rfl) ?_
      refine fun hzr hzr' ↦ analyticOrderNatAt_eq_zero.mpr <| .inr <| .inl fun hz₀ ↦ ?_
      simpa [hz₀] using hfgr' z ⟨hzr, by grw [ball_subset_closedBall]; exact hzr'⟩


theorem _root_.TendstoUniformlyOn.eventually_finsum_divisor_closedBall_eq_finsum {ι : Type*}
    {F : ι → ℂ → ℂ} {l : Filter ι} (hF : TendstoUniformlyOn F f l (sphere c r))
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



end Complex
