/-
Copyright (c) 2023 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.RCLike.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Birkhoff average in a normed space

In this file we prove some lemmas about the Birkhoff average (`birkhoffAverage`)
of a function which takes values in a normed space over `ℝ` or `ℂ`.

At the time of writing, all lemmas in this file
are motivated by the proof of the von Neumann Mean Ergodic Theorem,
see `LinearIsometry.tendsto_birkhoffAverage_orthogonalProjection`.
-/

public section

open Function Set Filter
open scoped Topology ENNReal Uniformity

section

variable {α E : Type*}

/-- The Birkhoff averages of a function `g` over the orbit of a fixed point `x` of `f`
tend to `g x` as `N → ∞`. In fact, they are equal to `g x` for all `N ≠ 0`,
see `Function.IsFixedPt.birkhoffAverage_eq`.

TODO: add a version for a periodic orbit. -/
theorem Function.IsFixedPt.tendsto_birkhoffAverage
    (R : Type*) [DivisionSemiring R] [CharZero R]
    [AddCommMonoid E] [TopologicalSpace E] [Module R E]
    {f : α → α} {x : α} (h : f.IsFixedPt x) (g : α → E) :
    Tendsto (birkhoffAverage R f g · x) atTop (𝓝 (g x)) :=
  tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun _n hn ↦
    (h.birkhoffAverage_eq R g (Nat.cast_ne_zero.mpr hn)).symm

variable [NormedAddCommGroup E]

theorem dist_birkhoffSum_apply_birkhoffSum (f : α → α) (g : α → E) (n : ℕ) (x : α) :
    dist (birkhoffSum f g n (f x)) (birkhoffSum f g n x) = dist (g (f^[n] x)) (g x) := by
  simp only [dist_eq_norm, birkhoffSum_apply_sub_birkhoffSum]

theorem dist_birkhoffSum_birkhoffSum_le (f : α → α) (g : α → E) (n : ℕ) (x y : α) :
    dist (birkhoffSum f g n x) (birkhoffSum f g n y) ≤
      ∑ k ∈ Finset.range n, dist (g (f^[k] x)) (g (f^[k] y)) :=
  dist_sum_sum_le _ _ _

/-- The norm of a Birkhoff sum is bounded by the Birkhoff sum of the norm. -/
theorem norm_birkhoffSum_le (f : α → α) (g : α → E) (n : ℕ) (x : α) :
    ‖birkhoffSum f g n x‖ ≤ birkhoffSum f (‖g ·‖) n x :=
  norm_sum_le _ _

variable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]

theorem dist_birkhoffAverage_birkhoffAverage (f : α → α) (g : α → E) (n : ℕ) (x y : α) :
    dist (birkhoffAverage 𝕜 f g n x) (birkhoffAverage 𝕜 f g n y) =
      dist (birkhoffSum f g n x) (birkhoffSum f g n y) / n := by
  simp [birkhoffAverage, dist_smul₀, div_eq_inv_mul]

theorem dist_birkhoffAverage_birkhoffAverage_le (f : α → α) (g : α → E) (n : ℕ) (x y : α) :
    dist (birkhoffAverage 𝕜 f g n x) (birkhoffAverage 𝕜 f g n y) ≤
      (∑ k ∈ Finset.range n, dist (g (f^[k] x)) (g (f^[k] y))) / n :=
  (dist_birkhoffAverage_birkhoffAverage ..).trans_le <| by
    gcongr; apply dist_birkhoffSum_birkhoffSum_le

theorem dist_birkhoffAverage_apply_birkhoffAverage (f : α → α) (g : α → E) (n : ℕ) (x : α) :
    dist (birkhoffAverage 𝕜 f g n (f x)) (birkhoffAverage 𝕜 f g n x) =
      dist (g (f^[n] x)) (g x) / n := by
  simp [dist_birkhoffAverage_birkhoffAverage, dist_birkhoffSum_apply_birkhoffSum]

/-- The norm of a Birkhoff average is bounded by the Birkhoff average of the norm. -/
theorem norm_birkhoffAverage_le (f : α → α) (g : α → E) (n : ℕ) (x : α) :
    ‖birkhoffAverage 𝕜 f g n x‖ ≤ birkhoffAverage ℝ f (‖g ·‖) n x := by
  rw [birkhoffAverage, birkhoffAverage, norm_smul, smul_eq_mul, norm_inv, RCLike.norm_natCast]
  gcongr
  exact norm_birkhoffSum_le f g n x

/-- If a function `g` is bounded, then the difference between Birkhoff averages of `g`
along the orbit of `f x` and along the orbit of `x` tends to zero. Version where the point and the
time may depend on a parameter.

For the version where the time is `n` and the point is fixed, see also
`tendsto_birkhoffAverage_apply_sub_birkhoffAverage'`. -/
theorem tendsto_birkhoffAverage_apply_sub_birkhoffAverage
    {ι : Type*} {u : ι → ℕ} {F : Filter ι}
    (f : α → α) (x : ι → α) {g : α → E}
    (h : Bornology.IsBounded (range (fun (p : ℕ × ι) ↦ g (f^[p.1] (x p.2)))))
    (hu : Tendsto u F atTop) :
    Tendsto (fun n ↦ birkhoffAverage 𝕜 f g (u n) (f (x n)) - birkhoffAverage 𝕜 f g (u n) (x n))
      F (𝓝 0) := by
  rcases Metric.isBounded_range_iff.1 h with ⟨C, hC⟩
  have : Tendsto (fun n : ℕ ↦ C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm (fun n ↦ ?_) (this.comp hu)
  rw [← dist_eq_norm, dist_birkhoffAverage_apply_birkhoffAverage]
  simp only [comp_apply]
  gcongr
  exact hC (u n, n) (0, n)

/-- If a function `g` is bounded, then the difference between Birkhoff averages of `g`
along the orbit of `f x` and along the orbit of `x` tends to zero.

See also `tendsto_birkhoffAverage_apply_sub_birkhoffAverage`. -/
theorem tendsto_birkhoffAverage_apply_sub_birkhoffAverage' {g : α → E}
    (h : Bornology.IsBounded (range g)) (f : α → α) (x : α) :
    Tendsto (fun n ↦ birkhoffAverage 𝕜 f g n (f x) - birkhoffAverage 𝕜 f g n x) atTop (𝓝 0) :=
  tendsto_birkhoffAverage_apply_sub_birkhoffAverage _ _ _
    (h.subset (range_comp_subset_range _ _)) tendsto_id

section
variable [MeasurableSpace α] [NormedSpace ℝ E]

open MeasureTheory

theorem integral_birkhoffSum_measure (f : α → α) (g : α → E) (x : α) (μ : α → Measure α)
    {n : ℕ} (hg : ∀ k ∈ Finset.range n, Integrable g (μ (f^[k] x))) :
    ∫ y, g y ∂(birkhoffSum f μ n x) = birkhoffSum f (fun z ↦ ∫ y, g y ∂(μ z)) n x :=
  integral_finsetSum_measure hg

theorem integral_birkhoffAverage_measure (f : α → α) (g : α → E) (x : α) (μ : α → Measure α)
    {n : ℕ} (hg : ∀ k ∈ Finset.range n, Integrable g (μ (f^[k] x))) :
    ∫ y, g y ∂(birkhoffAverage NNReal f μ n x) =
      birkhoffAverage NNReal f (fun z ↦ ∫ y, g y ∂(μ z)) n x := by
  simp [birkhoffAverage, integral_birkhoffSum_measure f g x μ hg]

end

end

variable (𝕜 : Type*) {X E : Type*}
  [PseudoEMetricSpace X] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : X → X} {g : X → E} {l : X → E}

/-- If `f` is a non-strictly contracting map (i.e., it is Lipschitz with constant `1`)
and `g` is a uniformly continuous, then the Birkhoff averages of `g` along orbits of `f`
is a uniformly equicontinuous family of functions. -/
theorem uniformEquicontinuous_birkhoffAverage (hf : LipschitzWith 1 f) (hg : UniformContinuous g) :
    UniformEquicontinuous (birkhoffAverage 𝕜 f g) := by
  refine Metric.uniformity_basis_dist_le.uniformEquicontinuous_iff_right.2 fun ε hε ↦ ?_
  rcases (uniformity_basis_edist_le.uniformContinuous_iff Metric.uniformity_basis_dist_le).1 hg ε hε
    with ⟨δ, hδ₀, hδε⟩
  refine mem_uniformity_edist.2 ⟨δ, hδ₀, fun {x y} h n ↦ ?_⟩
  calc
    dist (birkhoffAverage 𝕜 f g n x) (birkhoffAverage 𝕜 f g n y)
      ≤ (∑ k ∈ Finset.range n, dist (g (f^[k] x)) (g (f^[k] y))) / n :=
      dist_birkhoffAverage_birkhoffAverage_le ..
    _ ≤ (∑ _k ∈ Finset.range n, ε) / n := by
      gcongr
      refine hδε _ _ ?_
      simpa using (hf.iterate _).edist_le_mul_of_le h.le
    _ = n * ε / n := by simp
    _ ≤ ε := by
      rcases eq_or_ne n 0 with hn | hn <;> simp [hn, hε.le, mul_div_cancel_left₀]

/-- If `f : X → X` is a non-strictly contracting map (i.e., it is Lipschitz with constant `1`),
`g : X → E` is a uniformly continuous, and `l : X → E` is a continuous function,
then the set of points `x`
such that the Birkhoff average of `g` along the orbit of `x` tends to `l x`
is a closed set. -/
theorem isClosed_setOfPred_tendsto_birkhoffAverage
    (hf : LipschitzWith 1 f) (hg : UniformContinuous g) (hl : Continuous l) :
    IsClosed {x | Tendsto (birkhoffAverage 𝕜 f g · x) atTop (𝓝 (l x))} :=
  (uniformEquicontinuous_birkhoffAverage 𝕜 hf hg).equicontinuous.isClosed_setOfPred_tendsto hl

@[deprecated (since := "2026-07-09")]
alias isClosed_setOf_tendsto_birkhoffAverage := isClosed_setOfPred_tendsto_birkhoffAverage
