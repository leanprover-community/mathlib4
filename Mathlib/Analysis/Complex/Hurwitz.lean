/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Topology.UniformSpace.UniformApproximation

import Mathlib.Analysis.Complex.Rouche
import Mathlib.Topology.Order.Compact

/-!
# Hurwitz's theorem

In this file we prove a version of Hurwitz's theorem:
if a family of meromorphic functions `F i` converges uniformly on a circle to a function `f`
that has no zeros on this circle, then eventually the number of zeros minus the number of poles
of `F i` in the closed disc is equal to that of `f`.
-/

public section

open Filter Metric MeromorphicOn
open scoped Topology

/-- If `F i` tends uniformly to `f` on a compact set `s` and `f` has no zeros on `s`,
then eventually `‖F i x - f x‖ < ‖f x‖` for all `x ∈ s`. -/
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

variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ}

/-- **Hurwitz's theorem**: if a family of functions `F i` meromorphic on a closed disc
and analytic on a neighborhood of its boundary circle converges uniformly on the circle
to a function `f` with the same properties that does not vanish on the circle,
then eventually the number of zeros minus the number of poles of `F i` in the closed disc
is equal to that of `f`. -/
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
