/-
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UnitDisc.HomeomorphHalfPlane
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.UnitDisc.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Schwarz-Pick lemma for maps from a ball

In this file we prove a version of the Schwarz lemma that estimates `dist (f z) (f w)`
for two points of a disc where `f` is complex differentiable and is bounded.

As a corollary, we prove a similar estimate for a function bounded on a polydisc,
then use it to show that a function that is separately holomorphic on a polydisc `U`
and is bounded on `U` is continuous on `U`.

The latter lemma is a step towards Hartogs's theorem
saying that a function that is separately holomorphic must be holomorphic.
-/

open Function Set Metric
open scoped Complex.UnitDisc ComplexConjugate Manifold MatrixGroups Topology UpperHalfPlane

public section

namespace Complex

namespace UnitDisc

theorem one_sub_conj_mul_ne_zero (z w : 𝔻) : (1 - conj (z : ℂ) * w : ℂ) ≠ 0 := by
  simpa [sub_eq_zero] using (star z * w).coe_ne_one.symm

/-- The Möbius transformation between the unit disc and the upper half-plane
sends the pseudo-hyperbolic distance on the unit disc
to the pseudo-hyperbolic distance on the upper half-plane. -/
theorem dist_div_norm_one_sub_conj_mul_eq_tanh (z w : 𝔻) :
    dist (z : ℂ) w / ‖(1 - conj (z : ℂ) * w : ℂ)‖ =
      Real.tanh (dist (homeomorphUpperHalfPlane z) (homeomorphUpperHalfPlane w) / 2) := by
  have hz : (1 - z : ℂ) ≠ 0 := by simp [sub_eq_zero, z.coe_ne_one.symm]
  have hz' : (1 - conj (z : ℂ) : ℂ) ≠ 0 := by simpa using (map_ne_zero (starRingEnd ℂ)).mpr hz
  have hw : (1 - w : ℂ) ≠ 0 := by simp [sub_eq_zero, w.coe_ne_one.symm]
  have hzw := one_sub_conj_mul_ne_zero z w
  have h₁ : (homeomorphUpperHalfPlane z - homeomorphUpperHalfPlane w : ℂ) =
      2 * I * (z - w) / ((1 - z) * (1 - w)) := by
    simp only [coe_homeomorphUpperHalfPlane_apply]
    field_simp
    ring
  have h₂ : (conj (homeomorphUpperHalfPlane z : ℂ) - homeomorphUpperHalfPlane w : ℂ) =
      -2 * I * (1 - conj (z : ℂ) * w) / ((1 - conj (z : ℂ)) * (1 - w)) := by
    simp only [coe_homeomorphUpperHalfPlane_apply, map_div₀, map_mul, map_add, map_sub, map_one,
      conj_I]
    field_simp
    ring
  have h₃ : ‖(1 - conj (z : ℂ) : ℂ)‖ = ‖(1 - z : ℂ)‖ := by
    rw [← norm_conj (1 - z : ℂ), map_sub, map_one]
  rw [UpperHalfPlane.tanh_half_dist, ← dist_conj_comm,
    dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub, h₁, h₂]
  simp only [norm_div, norm_mul, h₃, norm_neg, norm_I, norm_ofNat]
  have := norm_ne_zero_iff.mpr hz
  have := norm_ne_zero_iff.mpr hw
  have := norm_ne_zero_iff.mpr hzw
  field_simp

/-- The pseudo-hyperbolic distance on the unit disc
is invariant under the action of `SL(2, ℝ)`. -/
theorem dist_sl_smul_div_norm_one_sub_conj_mul (g : SL(2, ℝ)) (z w : 𝔻) :
    dist (↑(g • z) : ℂ) ↑(g • w) / ‖(1 - conj (↑(g • z) : ℂ) * ↑(g • w) : ℂ)‖ =
      dist (z : ℂ) w / ‖(1 - conj (z : ℂ) * w : ℂ)‖ := by
  simp only [dist_div_norm_one_sub_conj_mul_eq_tanh, homeomorphUpperHalfPlane_sl_smul, dist_smul]

end UnitDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {c : ℂ} {r R : ℝ}

/-- **Schwarz-Pick lemma** for a map from a disc in `ℂ` to a disc in a normed space,
estimating the distance between the images of two points in the disc.

This version assumes that the disc in the codomain
is centered around the image of one of the points. -/
theorem dist_le_of_mapsTo_ball_of_mem {z w : ℂ} (hd : DifferentiableOn ℂ f (ball c r))
    (h_maps : MapsTo f (ball c r) (closedBall (f z) R))
    (hz : z ∈ ball c r) (hw : w ∈ ball c r) :
    dist (f z) (f w) ≤ R * r * dist z w / ‖r ^ 2 - conj (z - c) * (w - c)‖ := by
  wlog H : c = 0 ∧ r = 1
  · set g : ℂ → ℂ := fun x ↦ c + r • x
    have hr₀ : 0 < r := nonempty_ball.mp ⟨z, hz⟩
    have hg_img : g '' ball 0 1 = ball c r := by
      simpa only [g, ← image_smul, ← image_vadd, image_image, vadd_eq_add] using
        affinity_unitBall hr₀ c
    rw [← hg_img, mem_image] at hz hw
    rcases hz with ⟨z, hz, rfl⟩
    rcases hw with ⟨w, hw, rfl⟩
    replace hd : DifferentiableOn ℂ (f ∘ g) (ball 0 1) :=
      hd.comp (by fun_prop) (hg_img ▸ mapsTo_image _ _)
    replace h_maps : MapsTo (f ∘ g) (ball 0 1) (closedBall (f (g z)) R) :=
      h_maps.comp (hg_img ▸ mapsTo_image _ _)
    have hdist : dist (g z) (g w) = r * dist z w := by
      simp [g, abs_of_pos hr₀]
    have hden : ‖(r ^ 2 - conj (g z - c) * (g w - c) : ℂ)‖ = r ^ 2 * ‖(1 - conj z * w : ℂ)‖ := by
      have : (r ^ 2 - conj (g z - c) * (g w - c) : ℂ) = (r ^ 2 : ℝ) * (1 - conj z * w) := by
        simp [g]
        ring
      rw [this, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hdist, hden]
    refine (this hd h_maps hz hw ⟨rfl, rfl⟩).trans_eq ?_
    simp only [ofReal_one, one_pow, sub_zero]
    field_simp
  rcases H with ⟨rfl, rfl⟩
  rw [mem_ball_zero_iff] at hz hw
  lift z to 𝔻 using hz
  lift w to 𝔻 using hw
  -- Choose a Möbius transformation `g` that sends zero to `z`,
  -- then apply the usual Schwarz lemma to `f ∘ g`.
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) (0 : 𝔻) z
  set G : ℂ → ℂ := UnitDisc.coe ∘ (g • ·) ∘ UnitDisc.ofComplex
  have hG (x : 𝔻) : G x = ↑(g • x) := by simp [G]
  have hG₀ : G 0 = z := by simpa [hg] using hG 0
  have hG_maps : MapsTo G (ball 0 1) (ball 0 1) := fun x _ ↦
    mem_ball_zero_iff.mpr (UnitDisc.norm_lt_one _)
  have hGd : DifferentiableOn ℂ G (ball 0 1) :=
    mdifferentiableOn_iff_differentiableOn.mp <|
      UnitDisc.mdifferentiable_coe.comp_mdifferentiableOn <|
        ((contMDiff_const_smul (n := 1) g).mdifferentiable one_ne_zero).comp_mdifferentiableOn
          UnitDisc.mdifferentiableOn_ofComplex
  have hnorm : ‖(↑(g⁻¹ • w) : ℂ)‖ = dist (z : ℂ) w / ‖(1 - conj (z : ℂ) * w : ℂ)‖ := by
    simpa [hg] using (UnitDisc.dist_sl_smul_div_norm_one_sub_conj_mul g 0 (g⁻¹ • w)).symm
  have := dist_le_div_mul_dist_of_mapsTo_ball (hd.comp hGd hG_maps)
    (by simpa only [Function.comp_apply, hG₀] using h_maps.comp hG_maps)
    (mem_ball_zero_iff.mpr (g⁻¹ • w).norm_lt_one)
  simpa [hG, hG₀, dist_comm, hnorm, mul_div_assoc] using this

/-- Given a function that is separately holomorphic on an open polydisc and is bounded on it,
this lemma provides an explicit estimate on the distance between the images of any two points. -/
theorem dist_le_of_differentiableOn_update_of_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → E} {c : ι → ℂ} {r : ι → ℝ} {M : ℝ}
    (hfd : ∀ z ∈ univ.pi fun i ↦ ball (c i) (r i), ∀ i,
      DifferentiableOn ℂ (f ∘ update z i) (ball (c i) (r i)))
    (hM : ∀ z ∈ univ.pi fun i ↦ ball (c i) (r i), ‖f z‖ ≤ M)
    {z w : ι → ℂ} (hz : z ∈ univ.pi fun i ↦ ball (c i) (r i))
    (hw : w ∈ univ.pi fun i ↦ ball (c i) (r i)) :
    dist (f z) (f w) ≤ 2 * M * ∑ i,
      r i * dist (z i) (w i) / ‖r i ^ 2 - conj (z i - c i) * (w i - c i)‖ := by
  rcases Finite.exists_equiv_fin ι with ⟨n, ⟨e⟩⟩
  set z' : Fin (n + 1) → ι → ℂ := fun k i ↦ if (e i).castSucc < k then w i else z i
  have hz'_dist (i : ι) :
      dist (f (z' (e i).castSucc)) (f (z' (e i).succ)) ≤
        2 * M * r i * dist (z i) (w i) / ‖r i ^ 2 - conj (z i - c i) * (w i - c i)‖ := by
    simp only [mem_univ_pi, mem_ball] at *
    set g : ℂ → E := f ∘ update (z' (e i).castSucc) i
    have hgd : DifferentiableOn ℂ g (ball (c i) (r i)) := by
      refine hfd (z' (e i).castSucc) (fun j ↦ ?_) i
      by_cases H : e j < e i <;> simp [z', H, hz, hw]
    have hmaps : MapsTo g (ball (c i) (r i)) (closedBall (g (z i)) (2 * M)) := by
      intro x hx
      rw [mem_ball] at hx
      rw [mem_closedBall, two_mul]
      refine (dist_le_norm_add_norm _ _).trans (add_le_add ?_ ?_) <;> apply hM <;>
        · intro j
          rcases eq_or_ne j i with rfl | hj <;> [skip; by_cases H : e j < e i] <;> simp [z', *]
    convert dist_le_of_mapsTo_ball_of_mem (w := w i) hgd hmaps (by simp [hz]) (by simp [hw])
      using 1
    simp only [g, Function.comp_apply]
    congr 2 with j <;>
      rcases eq_or_ne j i with rfl | hj <;> simp [z', *, le_iff_eq_or_lt]
  calc
    dist (f z) (f w) ≤ ∑ k : Fin n, dist (f (z' k.castSucc)) (f (z' k.succ)) := by
      rw [Finset.sum_fin_eq_sum_range]
      convert dist_le_range_sum_dist (fun i ↦ if h : i < n + 1 then f (z' ⟨i, h⟩) else 0) n
        with i hi
      · simp [z', Fin.lt_def]
      · simp [z', Fin.lt_def]
      · rw [Finset.mem_range] at hi
        simp [hi, hi.trans n.lt_add_one]
    _ ≤ _ := by
      rw [← e.sum_comp, Finset.mul_sum]
      gcongr with i hi
      simpa [mul_assoc, mul_div_assoc] using hz'_dist i

/-- A function that is separately holomorphic and is bounded on a polydisc
must be continuous on the same polydisc.

This is a preliminary lemma that is needed to prove Hartogs's theorem
saying that the first assumption is enough to conclude that the function is in fact analytic
on the polydisc. -/
theorem continuousOn_of_differentiableOn_update_of_bddAbove {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℂ) → E} {c : ι → ℂ} {r : ι → ℝ}
    (hfd : ∀ z ∈ univ.pi fun i ↦ ball (c i) (r i), ∀ i,
      DifferentiableOn ℂ (f ∘ update z i) (ball (c i) (r i)))
    (hbdd : BddAbove ((‖f ·‖) '' univ.pi fun i ↦ ball (c i) (r i))) :
    ContinuousOn f (univ.pi fun i ↦ ball (c i) (r i)) := by
  rcases nonempty_fintype ι
  rcases hbdd with ⟨M, hM⟩
  rw [mem_upperBounds, forall_mem_image] at hM
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
    (eventually_mem_nhdsWithin.mono fun _ h ↦
      dist_le_of_differentiableOn_update_of_norm_le hfd hM h hz) ?_
  convert ContinuousWithinAt.tendsto _
  · simp
  · refine continuousWithinAt_const.mul <| tendsto_finsetSum _ fun i _ ↦
      ContinuousWithinAt.div ?_ ?_ ?_
    · exact Continuous.continuousWithinAt (by fun_prop)
    · exact Continuous.continuousWithinAt (by fun_prop)
    · rw [norm_ne_zero_iff, sub_ne_zero, conj_mul']
      norm_cast
      refine ne_of_gt ?_
      gcongr
      simpa [← dist_eq_norm_sub] using hz i

end Complex
