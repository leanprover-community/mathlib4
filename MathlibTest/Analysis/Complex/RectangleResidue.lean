module

public import Mathlib.Analysis.Complex.RectangleResidue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Tests for `Mathlib.Analysis.Complex.RectangleResidue`. -/

open Complex Set Filter Topology
open scoped Real

/-- The square with corners `-1 - i` and `1 + i` contains `0` in its interior. -/
lemma zero_mem_square : (0 : ℂ) ∈ Ioo (-1 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 1 := by
  simp [mem_reProdIm]

/-! ### `∮ (s - p)⁻¹ = 2πi` -/

example :
    (∫ x : ℝ in (-1 : ℝ)..1, ((x : ℂ) + (-1 : ℝ) * I - 0)⁻¹) -
      (∫ x : ℝ in (-1 : ℝ)..1, ((x : ℂ) + (1 : ℝ) * I - 0)⁻¹) +
      I • (∫ y : ℝ in (-1 : ℝ)..1, (((1 : ℝ) : ℂ) + y * I - 0)⁻¹) -
      I • (∫ y : ℝ in (-1 : ℝ)..1, (((-1 : ℝ) : ℂ) + y * I - 0)⁻¹) = 2 * π * I :=
  integral_boundary_rect_sub_inv_eq_two_pi_I (z := ⟨-1, -1⟩) (w := ⟨1, 1⟩) zero_mem_square

/-! ### `∮ (s - p) ^ m = 0` for `m ≠ -1` -/

example (z w p : ℂ) (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, (x + z.im * I - p) ^ (-2 : ℤ)) -
      (∫ x : ℝ in z.re..w.re, (x + w.im * I - p) ^ (-2 : ℤ)) +
      I • (∫ y : ℝ in z.im..w.im, (re w + y * I - p) ^ (-2 : ℤ)) -
      I • (∫ y : ℝ in z.im..w.im, (re z + y * I - p) ^ (-2 : ℤ)) = 0 := by
  refine integral_boundary_rect_zpow_sub_eq_zero (by decide) fun h => h.2 ?_
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := mem_reProdIm.1 hp
  exact mem_reProdIm.2 ⟨⟨min_lt_of_left_lt h1, lt_max_of_lt_right h2⟩,
    ⟨min_lt_of_left_lt h3, lt_max_of_lt_right h4⟩⟩

/-- A pole outside the rectangle is allowed. -/
example :
    (∫ x : ℝ in (-1 : ℝ)..1, ((x : ℂ) + (-1 : ℝ) * I - 5) ^ (-3 : ℤ)) -
      (∫ x : ℝ in (-1 : ℝ)..1, ((x : ℂ) + (1 : ℝ) * I - 5) ^ (-3 : ℤ)) +
      I • (∫ y : ℝ in (-1 : ℝ)..1, (((1 : ℝ) : ℂ) + y * I - 5) ^ (-3 : ℤ)) -
      I • (∫ y : ℝ in (-1 : ℝ)..1, (((-1 : ℝ) : ℂ) + y * I - 5) ^ (-3 : ℤ)) = 0 := by
  refine integral_boundary_rect_zpow_sub_eq_zero (z := ⟨-1, -1⟩) (w := ⟨1, 1⟩) (by decide)
    fun h => ?_
  have := (mem_reProdIm.1 h.1).1
  norm_num at this

/-! ### A function with a primitive -/

example (z w : ℂ) :
    (∫ x : ℝ in z.re..w.re, (x + z.im * I) ^ 2) - (∫ x : ℝ in z.re..w.re, (x + w.im * I) ^ 2) +
      I • (∫ y : ℝ in z.im..w.im, (re w + y * I) ^ 2) -
      I • (∫ y : ℝ in z.im..w.im, (re z + y * I) ^ 2) = 0 :=
  integral_boundary_rect_eq_zero_of_hasDerivAt (f := fun s => s ^ 2) (F := fun s => s ^ 3 / 3)
    (fun s _ => by simpa using ((hasDerivAt_pow 3 s).div_const 3))
    (by fun_prop)

/-! ### Residue theorem with an explicit decomposition -/

/-- Two simple poles: the boundary integral is `2πi` times the sum of the residues. -/
example (z w p q : ℂ) (c : ℂ → ℂ) (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hq : q ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) (hpq : p ≠ q) :
    (∫ x : ℝ in z.re..w.re, ((0 : ℂ) + ∑ r ∈ {p, q}, (x + z.im * I - r)⁻¹ • c r)) -
      (∫ x : ℝ in z.re..w.re, ((0 : ℂ) + ∑ r ∈ {p, q}, (x + w.im * I - r)⁻¹ • c r)) +
      I • (∫ y : ℝ in z.im..w.im, ((0 : ℂ) + ∑ r ∈ {p, q}, (re w + y * I - r)⁻¹ • c r)) -
      I • (∫ y : ℝ in z.im..w.im, ((0 : ℂ) + ∑ r ∈ {p, q}, (re z + y * I - r)⁻¹ • c r)) =
      (2 * π * I) • (c p + c q) := by
  rw [integral_boundary_rect_add_sum_sub_inv_smul (g := fun _ => (0 : ℂ)) c (by simp [hp, hq])
    ∅ countable_empty continuousOn_const (fun _ _ => differentiableAt_const _),
    Finset.sum_pair hpq]

/-! ### Residue theorem for simple poles -/

/-- Cauchy's integral formula for `exp` on a rectangle, as a special case of the residue
theorem: `∮ exp s / (s - p) ds = 2πi exp p`. -/
example (z w p : ℂ) (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, exp (x + z.im * I) / (x + z.im * I - p)) -
      (∫ x : ℝ in z.re..w.re, exp (x + w.im * I) / (x + w.im * I - p)) +
      I • (∫ y : ℝ in z.im..w.im, exp (re w + y * I) / (re w + y * I - p)) -
      I • (∫ y : ℝ in z.im..w.im, exp (re z + y * I) / (re z + y * I - p)) =
      2 * π * I * exp p := by
  have := integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto (f := fun s => exp s / (s - p))
    (S := {p}) (c := fun _ => exp p) (by simpa using hp) ?_ ?_
  · simpa using this
  · intro s hs
    have hsp : s - p ≠ 0 := sub_ne_zero.2 fun h => hs.2 (by simp [h])
    exact ((differentiableAt_exp).div (differentiableAt_id.sub_const p) hsp).differentiableWithinAt
  · intro r hr
    rw [Finset.mem_singleton.1 hr]
    refine (continuous_exp.tendsto p).mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [smul_eq_mul, mul_div_cancel₀ _ (sub_ne_zero.2 hs)]

/-- The residue theorem allows removable singularities (here `c p = 0`). -/
example (z w p : ℂ) (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, (if x + z.im * I = p then 37 else 1 : ℂ)) -
      (∫ x : ℝ in z.re..w.re, (if x + w.im * I = p then 37 else 1 : ℂ)) +
      I • (∫ y : ℝ in z.im..w.im, (if re w + y * I = p then 37 else 1 : ℂ)) -
      I • (∫ y : ℝ in z.im..w.im, (if re z + y * I = p then 37 else 1 : ℂ)) = 0 := by
  have := integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto
    (f := fun s : ℂ => if s = p then (37 : ℂ) else 1) (S := {p}) (c := fun _ => (0 : ℂ))
    (by simpa using hp) ?_ ?_
  · simpa using this
  · intro s hs
    have hsp : s ≠ p := fun h => hs.2 (by simp [h])
    refine (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq ?_ |>.differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hsp] with t ht
    simp [ht]
  · intro r hr
    rw [Finset.mem_singleton.1 hr]
    have : Tendsto (fun s : ℂ => (s - p) • (1 : ℂ)) (𝓝[≠] p) (𝓝 0) := by
      simpa using ((continuous_sub_right p).tendsto' p 0 (by simp)).mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [show s ≠ p from hs]

