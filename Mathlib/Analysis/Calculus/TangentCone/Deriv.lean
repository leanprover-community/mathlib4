/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The positive tangent cone and curves

In this file we provide a characterization of the positive tangent cone in terms of the derivative
of curves.

-/

@[expose] public section

open Filter Set Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x y y' : E}

/-- If a curve `γ` is fully contained in a set `s` for all positive times and `γ t₀ = x`, then
the derivative of `γ` at `t₀` is contained in the positive tangent cone. -/
lemma HasDerivWithinAt.mem_posTangentConeAt {γ : ℝ → E} {t₀ : ℝ} (h_cont : ContinuousOn γ (Ici t₀))
    (h_diff : HasDerivWithinAt γ y (Ici t₀) t₀) (h₀ : γ t₀ = x) (hs : ∀ᶠ t in 𝓝[>] t₀, γ t ∈ s) :
    y ∈ posTangentConeAt s x := by
  apply mem_tangentConeAt_of_seq (𝓝[>] (t₀ : ℝ)) (fun t ↦ (t - t₀)⁻¹ |>.toNNReal) (γ · - γ t₀)
  · suffices Tendsto (γ · - γ t₀) (𝓝[≥] t₀) (𝓝 0) from
      this.mono_left <| nhdsWithin_mono t₀ (by simp)
    simpa using (h_cont t₀ (by simp)).tendsto.sub (tendsto_const_nhds (x := γ t₀))
  · filter_upwards [self_mem_nhdsWithin, hs] with t ht hs'
    simpa [h₀]
  · rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h_diff
    apply h_diff.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [NNReal.smul_def, Real.coe_toNNReal _ (by simp [ht.le])]
    simp [slope]

/-- If a curve `γ` is fully contained in a set `s` for all positive times and `γ t₀ = x`, then
the derivative of `γ` at `t₀` is contained in the positive tangent cone. -/
lemma HasDerivAt.mem_posTangentConeAt {γ : ℝ → E} {t₀ : ℝ} (hc : Continuous γ)
    (hd : HasDerivAt γ y t₀) (h0 : γ t₀ = x) (hs : ∀ᶠ t in 𝓝[>] t₀, γ t ∈ s) :
    y ∈ posTangentConeAt s x :=
  hd.hasDerivWithinAt.mem_posTangentConeAt hc.continuousOn h0 hs
