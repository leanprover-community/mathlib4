/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Complex Sine Modulus Bounds and Anisotropic Right-Half-Plane Phragmén–Lindelöf

This file establishes global lower and upper modulus bounds for `Complex.sin` together with
anisotropic right-half-plane and sector-to-strip Phragmén–Lindelöf estimates required for Carlson's
uniqueness theorem and Hardy's Ramanujan Master Theorem:

* `Complex.norm_sin_sq_eq_sin_sq_add_sinh_sq`, `Complex.abs_sinh_im_le_norm_sin`,
  `Complex.abs_sin_re_le_norm_sin`, `Complex.norm_sin_le_exp_abs_im`,
  `Complex.norm_sin_pi_half_add_mul_I`, and `Complex.sinLowerConst_le_norm_sin_pi`.
* `PhragmenLindelof.anisotropic_right_half_plane` and `Complex.IsCarlsonGrowth`.
* `PhragmenLindelof.superpolynomialDecay_of_sin_quotient`.
-/

public section

noncomputable section

open Set Filter Asymptotics Metric Complex
open scoped Topology Real

namespace Complex

/-- Exact Pythagorean decomposition of `‖Complex.sin z‖ ^ 2` into `sin²(Re z) + sinh²(Im z)`. -/
theorem norm_sin_sq_eq_sin_sq_add_sinh_sq (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hdecomp : Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hdecomp]
  simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im, zero_add]
  have hcosh : Real.cosh z.im ^ 2 = 1 + Real.sinh z.im ^ 2 := Real.cosh_sq' z.im
  have hsc : Real.sin z.re ^ 2 + Real.cos z.re ^ 2 = 1 := Real.sin_sq_add_cos_sq z.re
  calc
    Real.sin z.re * Real.cosh z.im * (Real.sin z.re * Real.cosh z.im) +
        Real.cos z.re * Real.sinh z.im * (Real.cos z.re * Real.sinh z.im)
      = Real.sin z.re ^ 2 * Real.cosh z.im ^ 2 + Real.cos z.re ^ 2 * Real.sinh z.im ^ 2 := by ring
    _ = Real.sin z.re ^ 2 * (1 + Real.sinh z.im ^ 2) +
        Real.cos z.re ^ 2 * Real.sinh z.im ^ 2 := by rw [hcosh]
    _ = Real.sin z.re ^ 2 + (Real.sin z.re ^ 2 + Real.cos z.re ^ 2) * Real.sinh z.im ^ 2 := by ring
    _ = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by rw [hsc, one_mul]

/-- Lower bound `|sinh (Im z)| ≤ ‖sin z‖` holding everywhere in `ℂ`. -/
theorem abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  have hsq : |Real.sinh z.im| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [sq_abs, norm_sin_sq_eq_sin_sq_add_sinh_sq]; linarith [sq_nonneg (Real.sin z.re)]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Lower bound `|sin (Re z)| ≤ ‖sin z‖` holding everywhere in `ℂ`. -/
theorem abs_sin_re_le_norm_sin (z : ℂ) : |Real.sin z.re| ≤ ‖Complex.sin z‖ := by
  have hsq : |Real.sin z.re| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [sq_abs, norm_sin_sq_eq_sin_sq_add_sinh_sq]; linarith [sq_nonneg (Real.sinh z.im)]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Global upper bound `‖sin z‖ ≤ exp |Im z|` holding everywhere in `ℂ`. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; simp only [neg_mul, neg_re, mul_I_re, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  have h2 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; simp only [mul_I_re]
    exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  calc
    ‖(Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2‖
      = ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ * ‖I‖ / 2 := by
          rw [norm_div, norm_mul, Complex.norm_ofNat]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) * 1 / 2 := by
          rw [Complex.norm_I]; gcongr; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = Real.exp |z.im| := by ring

/-- Exact modulus of `sin (π (1 / 2 + i y))` along the shifted vertical line `Re z = 1 / 2`. -/
theorem norm_sin_pi_half_add_mul_I (y : ℝ) :
    ‖Complex.sin (Real.pi * (1 / 2 + (y : ℂ) * I))‖ = Real.cosh (Real.pi * y) := by
  have hre : (Real.pi * (1 / 2 + (y : ℂ) * I)).re = Real.pi / 2 := by
    simp [mul_add, div_eq_mul_inv]
  have him : (Real.pi * (1 / 2 + (y : ℂ) * I)).im = Real.pi * y := by simp [mul_add]
  have hsq : ‖Complex.sin (Real.pi * (1 / 2 + (y : ℂ) * I))‖ ^ 2 =
      Real.cosh (Real.pi * y) ^ 2 := by
    rw [norm_sin_sq_eq_sin_sq_add_sinh_sq, hre, him, Real.sin_pi_div_two, one_pow, ← Real.cosh_sq']
  have hpos : 0 ≤ Real.cosh (Real.pi * y) := (Real.cosh_pos _).le
  nlinarith [norm_nonneg (Complex.sin (Real.pi * (1 / 2 + (y : ℂ) * I)))]

theorem sinh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem abs_sinh_eq (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sinh_nonneg_of_nonneg hx)]
  · have hneg : Real.sinh x = -Real.sinh (-x) := by rw [Real.sinh_neg, neg_neg]
    rw [abs_of_nonpos hx, hneg, abs_neg, abs_of_nonneg (sinh_nonneg_of_nonneg (neg_nonneg.mpr hx))]

theorem sinh_mono_nonneg {a b : ℝ} (hab : a ≤ b) : Real.sinh a ≤ Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Any root of `sin (π z)` in `{z : ℂ | 0 < z.re}` is a positive natural number `n ≥ 1`. -/
theorem sin_pi_mul_eq_zero_pos_re {z : ℂ} (hz : 0 < z.re)
    (hsin : Complex.sin ((Real.pi : ℂ) * z) = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ z = (n : ℂ) := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
  have hz_eq : z = (k : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hpi; rw [hk, mul_comm]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by simpa [hz_eq] using hz
  have hk1 : (1 : ℤ) ≤ k := by
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hk_pos
    omega
  lift k to ℕ using (by omega)
  exact ⟨k, by omega, by simpa using hz_eq⟩

/-- Explicit positive constant bounding `‖sin (π w)‖` below away from integer disks. -/
def sinLowerConst : ℝ := min (Real.sinh (Real.pi / 4)) (1 / 2)

theorem sinLowerConst_pos : 0 < sinLowerConst :=
  lt_min (sinh_pos_of_pos (by positivity)) (by norm_num)

/-- Uniform lower bound `sinLowerConst ≤ ‖sin (π w)‖` when `|Im w| ≥ 1 / 4` or
`1 / 4 ≤ |Re w - k| ≤ 1 / 2` for some integer `k`. -/
theorem sinLowerConst_le_norm_sin_pi {w : ℂ}
    (h : (1 / 4 : ℝ) ≤ |w.im| ∨ ∃ k : ℤ, (1 / 4 : ℝ) ≤ |w.re - k| ∧ |w.re - k| ≤ 1 / 2) :
    sinLowerConst ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  rcases h with him | ⟨k, hre_lo, hre_hi⟩
  · have h1 : |Real.sinh (Real.pi * w.im)| ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
      simpa using abs_sinh_im_le_norm_sin ((Real.pi : ℂ) * w)
    rw [abs_sinh_eq, abs_mul, abs_of_pos Real.pi_pos] at h1
    have h2 : Real.sinh (Real.pi / 4) ≤ Real.sinh (Real.pi * |w.im|) :=
      sinh_mono_nonneg (by nlinarith [Real.pi_pos])
    exact (min_le_left _ _).trans (h2.trans h1)
  · have h1 : |Real.sin (Real.pi * w.re)| ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
      simpa using abs_sin_re_le_norm_sin ((Real.pi : ℂ) * w)
    have hper : |Real.sin (Real.pi * w.re)| = Real.sin (Real.pi * |w.re - k|) := by
      have hsub : Real.pi * w.re = Real.pi * (w.re - k) + k * Real.pi := by ring
      rw [hsub, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rcases le_total 0 (w.re - k) with hd | hd
      · have hle : w.re - k ≤ 1 / 2 := by rwa [abs_of_nonneg hd] at hre_hi
        rw [abs_of_nonneg hd, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))]
      · have hle : -(w.re - k) ≤ 1 / 2 := by rwa [abs_of_nonpos hd] at hre_hi
        have hneg_sin : Real.sin (Real.pi * (w.re - k)) =
            -Real.sin (Real.pi * -(w.re - k)) := by rw [mul_neg, Real.sin_neg, neg_neg]
        rw [abs_of_nonpos hd, hneg_sin, abs_neg, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr hd)) (by nlinarith [Real.pi_pos]))]
    have hmono : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi * |w.re - k|) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hsin4 : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      linarith
    exact (min_le_right _ _).trans (hsin4.trans (hmono.trans (hper ▸ h1)))

/-- Carlson half-plane growth predicate: holomorphic on `{z : ℂ | 0 < z.re}`, continuous on
`{z : ℂ | 0 ≤ z.re}`, `O(exp (B ‖z‖))` on `0 ≤ Re z`, and `O(exp (A |y|))` with `A < π` on `i ℝ`. -/
structure IsCarlsonGrowth (f : ℂ → ℂ) : Prop where
  diffCont : DiffContOnCl ℂ f {z : ℂ | 0 < z.re}
  bound_right : ∃ B C : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * Real.exp (B * ‖z‖)
  bound_imag : ∃ A < Real.pi, ∃ C₀ : ℝ, ∀ y : ℝ, ‖f ((y : ℂ) * I)‖ ≤ C₀ * Real.exp (A * |y|)

/-- Alias `Complex.IsCarlsonClass` for `Complex.IsCarlsonGrowth`. -/
abbrev IsCarlsonClass (f : ℂ → ℂ) : Prop := IsCarlsonGrowth f

theorem IsCarlsonGrowth.sub {f g : ℂ → ℂ} (hf : IsCarlsonGrowth f) (hg : IsCarlsonGrowth g) :
    IsCarlsonGrowth (fun z => f z - g z) where
  diffCont := hf.diffCont.sub hg.diffCont
  bound_right := by
    rcases hf.bound_right with ⟨Bf, Cf, hBf⟩
    rcases hg.bound_right with ⟨Bg, Cg, hBg⟩
    refine ⟨max Bf Bg, max 0 Cf + max 0 Cg, fun z hz => ?_⟩
    have h1 : ‖f z‖ ≤ max 0 Cf * Real.exp (max Bf Bg * ‖z‖) :=
      (hBf z hz).trans <| (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          (le_max_left _ _))
    have h2 : ‖g z‖ ≤ max 0 Cg * Real.exp (max Bf Bg * ‖z‖) :=
      (hBg z hz).trans <| (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
          (le_max_left _ _))
    calc ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
      _ ≤ (max 0 Cf + max 0 Cg) * Real.exp (max Bf Bg * ‖z‖) := by linarith
  bound_imag := by
    rcases hf.bound_imag with ⟨Af, hAf, Cf, hBf⟩
    rcases hg.bound_imag with ⟨Ag, hAg, Cg, hBg⟩
    refine ⟨max Af Ag, max_lt hAf hAg, max 0 Cf + max 0 Cg, fun y => ?_⟩
    have h1 : ‖f ((y : ℂ) * I)‖ ≤ max 0 Cf * Real.exp (max Af Ag * |y|) :=
      (hBf y).trans <| (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
          (le_max_left _ _))
    have h2 : ‖g ((y : ℂ) * I)‖ ≤ max 0 Cg * Real.exp (max Af Ag * |y|) :=
      (hBg y).trans <| (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
          (le_max_left _ _))
    calc ‖f ((y : ℂ) * I) - g ((y : ℂ) * I)‖ ≤ ‖f ((y : ℂ) * I)‖ + ‖g ((y : ℂ) * I)‖ :=
        norm_sub_le _ _
      _ ≤ (max 0 Cf + max 0 Cg) * Real.exp (max Af Ag * |y|) := by linarith

end Complex

namespace PhragmenLindelof

/-- Anisotropic right-half-plane Phragmén–Lindelöf upgrade:
upgrades `‖f z‖ ≤ C₁ exp (B₀ ‖z‖)` on `0 ≤ Re z` and `‖f (i y)‖ ≤ C₀ exp (A₀ |y|)` (`A₀ < π`) into
`‖f z‖ ≤ M exp (B Re z + A |Im z|)` via `PhragmenLindelof.quadrant_I` and `quadrant_IV`. -/
theorem anisotropic_right_half_plane {f : ℂ → ℂ}
    (hd : DiffContOnCl ℂ f {z : ℂ | 0 < z.re})
    {A₀ B₀ C₁ C₀ : ℝ} (hA₀_lt : A₀ < Real.pi)
    (hB₀ : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C₁ * Real.exp (B₀ * ‖z‖))
    (hA₀ : ∀ y : ℝ, ‖f ((y : ℂ) * I)‖ ≤ C₀ * Real.exp (A₀ * |y|)) :
    ∃ A < Real.pi, ∃ B M : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < M ∧
      ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * Real.exp (B * z.re + A * |z.im|) := by
  let A : ℝ := max A₀ 0
  let B : ℝ := max B₀ 0
  let M : ℝ := max 1 (max C₁ C₀)
  have hA_lt : A < Real.pi := max_lt hA₀_lt Real.pi_pos
  have hA_nn : 0 ≤ A := le_max_right _ _
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCf : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * Real.exp (B * ‖z‖) := fun z hz =>
    (hB₀ z hz).trans <|
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        hM_pos.le)
  have hIf : ∀ y : ℝ, ‖f ((y : ℂ) * I)‖ ≤ M * Real.exp (A * |y|) := fun y =>
    (hA₀ y).trans <|
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
        hM_pos.le)
  refine ⟨A, hA_lt, B, M, hA_nn, hB_nn, hM_pos, fun z hz_re => ?_⟩
  rcases le_total 0 z.im with hz_im | hz_im
  · let c₁ : ℂ := (-(B : ℂ)) + (A : ℂ) * I
    let F₁ : ℂ → ℂ := fun w => Complex.exp (c₁ * w) • f w
    have hre_c₁ : ∀ w : ℂ, (c₁ * w).re = -(B * w.re + A * w.im) := fun w => by
      simp only [c₁, add_mul, neg_mul, add_re, neg_re, mul_re, mul_I_im, I_re, ofReal_re,
        ofReal_im, zero_mul, mul_zero, sub_zero]; ring
    have hd₁ : DiffContOnCl ℂ F₁ (Ioi 0 ×ℂ Ioi 0) :=
      ((differentiable_id.const_mul c₁).cexp.diffContOnCl).smul (hd.mono fun _ hw => hw.1)
    have hO₁ : ∃ c < (2 : ℝ), ∃ K,
        F₁ =O[Bornology.cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Ioi 0)] fun w => Real.exp (K * ‖w‖ ^ c) := by
      refine ⟨1, one_lt_two, ‖c₁‖ + B, .of_bound M ?_⟩
      refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
      rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        ‖F₁ w‖ = Real.exp (c₁ * w).re * ‖f w‖ := by rw [norm_smul, Complex.norm_exp]
        _ ≤ Real.exp (‖c₁‖ * ‖w‖) * (M * Real.exp (B * ‖w‖)) := by
          gcongr
          · exact (Complex.re_le_norm _).trans (norm_mul_le _ _)
          · exact hCf w hw.1.le
        _ = M * Real.exp ((‖c₁‖ + B) * ‖w‖) := by rw [add_mul, Real.exp_add]; ring
    have hbound : ‖F₁ z‖ ≤ M := by
      refine PhragmenLindelof.quadrant_I hd₁ hO₁ (fun x hx => ?_) (fun y hy => ?_) hz_re hz_im
      · have hnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
        have hfx : ‖f x‖ ≤ M * Real.exp (B * x) := by
          have h0 := hCf x (by simpa using hx); rwa [hnorm] at h0
        have hre_x : (c₁ * (x : ℂ)).re = -(B * x) := by rw [hre_c₁]; simp
        calc
          ‖F₁ x‖ = Real.exp (-(B * x)) * ‖f x‖ := by rw [norm_smul, Complex.norm_exp, hre_x]
          _ ≤ Real.exp (-(B * x)) * (M * Real.exp (B * x)) :=
            mul_le_mul_of_nonneg_left hfx (Real.exp_pos _).le
          _ = M * (Real.exp (-(B * x)) * Real.exp (B * x)) := by ring
          _ = M := by rw [← Real.exp_add]; simp
      · have hfy : ‖f ((y : ℂ) * I)‖ ≤ M * Real.exp (A * y) := by
          have h0 := hIf y; rwa [abs_of_nonneg hy] at h0
        have hre_y : (c₁ * ((y : ℂ) * I)).re = -(A * y) := by rw [hre_c₁]; simp
        calc
          ‖F₁ ((y : ℂ) * I)‖ = Real.exp (-(A * y)) * ‖f ((y : ℂ) * I)‖ := by
            rw [norm_smul, Complex.norm_exp, hre_y]
          _ ≤ Real.exp (-(A * y)) * (M * Real.exp (A * y)) :=
            mul_le_mul_of_nonneg_left hfy (Real.exp_pos _).le
          _ = M * (Real.exp (-(A * y)) * Real.exp (A * y)) := by ring
          _ = M := by rw [← Real.exp_add]; simp
    have hFz : ‖F₁ z‖ = Real.exp (-(B * z.re + A * z.im)) * ‖f z‖ := by
      rw [norm_smul, Complex.norm_exp, hre_c₁]
    rw [abs_of_nonneg hz_im]
    calc
      ‖f z‖ = Real.exp (B * z.re + A * z.im) * ‖F₁ z‖ := by
        rw [hFz, ← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (B * z.re + A * z.im) * M := by gcongr
      _ = M * Real.exp (B * z.re + A * z.im) := mul_comm _ _
  · let c₄ : ℂ := (-(B : ℂ)) - (A : ℂ) * I
    let F₄ : ℂ → ℂ := fun w => Complex.exp (c₄ * w) • f w
    have hre_c₄ : ∀ w : ℂ, (c₄ * w).re = -(B * w.re - A * w.im) := fun w => by
      simp only [c₄, sub_mul, neg_mul, sub_re, neg_re, mul_re, mul_I_im, I_re, ofReal_re,
        ofReal_im, zero_mul, mul_zero, sub_zero]; ring
    have hd₄ : DiffContOnCl ℂ F₄ (Ioi 0 ×ℂ Iio 0) :=
      ((differentiable_id.const_mul c₄).cexp.diffContOnCl).smul (hd.mono fun _ hw => hw.1)
    have hO₄ : ∃ c < (2 : ℝ), ∃ K,
        F₄ =O[Bornology.cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Iio 0)] fun w => Real.exp (K * ‖w‖ ^ c) := by
      refine ⟨1, one_lt_two, ‖c₄‖ + B, .of_bound M ?_⟩
      refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
      rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        ‖F₄ w‖ = Real.exp (c₄ * w).re * ‖f w‖ := by rw [norm_smul, Complex.norm_exp]
        _ ≤ Real.exp (‖c₄‖ * ‖w‖) * (M * Real.exp (B * ‖w‖)) := by
          gcongr
          · exact (Complex.re_le_norm _).trans (norm_mul_le _ _)
          · exact hCf w hw.1.le
        _ = M * Real.exp ((‖c₄‖ + B) * ‖w‖) := by rw [add_mul, Real.exp_add]; ring
    have hbound : ‖F₄ z‖ ≤ M := by
      refine PhragmenLindelof.quadrant_IV hd₄ hO₄ (fun x hx => ?_) (fun y hy => ?_) hz_re hz_im
      · have hnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
        have hfx : ‖f x‖ ≤ M * Real.exp (B * x) := by
          have h0 := hCf x (by simpa using hx); rwa [hnorm] at h0
        have hre_x : (c₄ * (x : ℂ)).re = -(B * x) := by rw [hre_c₄]; simp
        calc
          ‖F₄ x‖ = Real.exp (-(B * x)) * ‖f x‖ := by rw [norm_smul, Complex.norm_exp, hre_x]
          _ ≤ Real.exp (-(B * x)) * (M * Real.exp (B * x)) :=
            mul_le_mul_of_nonneg_left hfx (Real.exp_pos _).le
          _ = M * (Real.exp (-(B * x)) * Real.exp (B * x)) := by ring
          _ = M := by rw [← Real.exp_add]; simp
      · have hfy : ‖f ((y : ℂ) * I)‖ ≤ M * Real.exp (-(A * y)) := by
          have h0 := hIf y; rw [abs_of_nonpos hy, mul_neg] at h0; exact h0
        have hre_y : (c₄ * ((y : ℂ) * I)).re = A * y := by rw [hre_c₄]; simp
        calc
          ‖F₄ ((y : ℂ) * I)‖ = Real.exp (A * y) * ‖f ((y : ℂ) * I)‖ := by
            rw [norm_smul, Complex.norm_exp, hre_y]
          _ ≤ Real.exp (A * y) * (M * Real.exp (-(A * y))) :=
            mul_le_mul_of_nonneg_left hfy (Real.exp_pos _).le
          _ = M * (Real.exp (A * y) * Real.exp (-(A * y))) := by ring
          _ = M := by rw [← Real.exp_add]; simp
    have hFz : ‖F₄ z‖ = Real.exp (-(B * z.re - A * z.im)) * ‖f z‖ := by
      rw [norm_smul, Complex.norm_exp, hre_c₄]
    rw [abs_of_nonpos hz_im]
    calc
      ‖f z‖ = Real.exp (B * z.re - A * z.im) * ‖F₄ z‖ := by
        rw [hFz, ← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (B * z.re - A * z.im) * M := by gcongr
      _ = M * Real.exp (B * z.re + A * -z.im) := by rw [mul_comm]; congr 2; ring

/-- Sector-to-strip Phragmén–Lindelöf superexponential decay for shifted `sin(π (w + 1/2))`
quotients when `A < π`. -/
theorem superpolynomialDecay_of_sin_quotient {f g : ℂ → ℂ} {A B M Cg : ℝ}
    (hA_lt : A < Real.pi) (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hM_pos : 0 < M) (hCg_pos : 0 < Cg)
    (hg_diff_ext : DifferentiableOn ℂ g {w : ℂ | (-1 / 4 : ℝ) < w.re})
    (hg_bound : ∀ w : ℂ, 0 ≤ w.re → ‖g w‖ ≤ Cg * Real.exp ((B + A) * ‖w‖))
    (haniso : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * Real.exp (B * z.re + A * |z.im|))
    (hg_quot : ∀ w : ℂ, Complex.sin ((Real.pi : ℂ) * (w + 1 / 2)) ≠ 0 →
      g w = f (w + 1 / 2) / Complex.sin ((Real.pi : ℂ) * (w + 1 / 2))) :
    SuperpolynomialDecay atTop Real.exp fun x : ℝ => ‖g x‖ := by
  intro m
  let K : ℝ := (m : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  have hpsi_cont : Continuous fun θ : ℝ =>
      (Real.pi - A) * Real.sin θ - (K + B) * Real.cos θ := by fun_prop
  have hpsi_pos : 0 < (Real.pi - A) * Real.sin (Real.pi / 2) -
      (K + B) * Real.cos (Real.pi / 2) := by
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; linarith
  have hev : ∀ᶠ θ : ℝ in 𝓝 (Real.pi / 2),
      0 < (Real.pi - A) * Real.sin θ - (K + B) * Real.cos θ :=
    hpsi_cont.continuousAt.eventually (lt_mem_nhds hpsi_pos)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let θ : ℝ := Real.pi / 2 - min (ε / 2) (Real.pi / 4)
  have hθ_pos : 0 < θ := by
    have hmin : min (ε / 2) (Real.pi / 4) ≤ Real.pi / 4 := min_le_right _ _
    dsimp only [θ]; linarith [Real.pi_pos]
  have hθ_lt : θ < Real.pi / 2 := by
    have hmin : 0 < min (ε / 2) (Real.pi / 4) := lt_min (by positivity) (by positivity)
    dsimp only [θ]; linarith
  have hθ_ineq : (K + B) * Real.cos θ < (Real.pi - A) * Real.sin θ := by
    have hdist : dist θ (Real.pi / 2) < ε := by
      rw [Real.dist_eq]
      have hle1 : min (ε / 2) (Real.pi / 4) ≤ ε / 2 := min_le_left _ _
      have hpos1 : 0 < min (ε / 2) (Real.pi / 4) := lt_min (by positivity) (by positivity)
      have : θ - Real.pi / 2 = -min (ε / 2) (Real.pi / 4) := by dsimp only [θ]; ring
      rw [this, abs_neg, abs_of_pos hpos1]; linarith
    linarith [hε hdist]
  have hsinθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcosθ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  let G : ℂ → ℂ := fun ζ => Complex.exp ((K : ℂ) * Complex.exp ζ) • g (Complex.exp ζ)
  have hG_diffCont : DiffContOnCl ℂ G (Complex.im ⁻¹' Ioo (-θ) θ) := by
    have hcl : closure (Complex.im ⁻¹' Ioo (-θ) θ) ⊆ Complex.im ⁻¹' Icc (-θ) θ :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_im)
    have hmaps : MapsTo Complex.exp (Complex.im ⁻¹' Icc (-θ) θ)
        {w : ℂ | (-1 / 4 : ℝ) < w.re} := fun ζ hζ => by
      simp only [mem_preimage, mem_Icc, mem_ofPred_eq, exp_re] at hζ ⊢
      have hcos_pos : 0 < Real.cos ζ.im := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have : 0 < Real.exp ζ.re * Real.cos ζ.im := mul_pos (Real.exp_pos _) hcos_pos
      linarith
    have hG_diff_on : DifferentiableOn ℂ G (Complex.im ⁻¹' Icc (-θ) θ) :=
      (((differentiable_exp.const_mul (K : ℂ)).cexp).differentiableOn).smul
        (hg_diff_ext.comp differentiable_exp.differentiableOn hmaps)
    exact ⟨hG_diff_on.mono (preimage_mono Ioo_subset_Icc_self), hG_diff_on.continuousOn.mono hcl⟩
  have hG_strip_O : ∃ c < Real.pi / (θ - -θ), ∃ B₁,
      G =O[comap (_root_.abs ∘ Complex.re) atTop ⊓ 𝓟 (Complex.im ⁻¹' Ioo (-θ) θ)]
        fun ζ => Real.exp (B₁ * Real.exp (c * |ζ.re|)) := by
    have hc_lt : (1 : ℝ) < Real.pi / (θ - -θ) := by
      rw [sub_neg_eq_add, ← two_mul, one_lt_div (by positivity)]; linarith
    refine ⟨1, hc_lt, K + (B + A), .of_bound Cg ?_⟩
    refine eventually_inf_principal.mpr (Eventually.of_forall fun ζ hζ => ?_)
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_re_nn : 0 ≤ (Complex.exp ζ).re := by
      rw [Complex.exp_re]
      have hcos_nn : 0 ≤ Real.cos ζ.im :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hζ.1], by linarith [hζ.2]⟩).le
      positivity
    have hexp_re_le : (Complex.exp ζ).re ≤ Real.exp |ζ.re| :=
      (Complex.re_le_norm _).trans ((Complex.norm_exp ζ).le.trans
        (Real.exp_le_exp.mpr (le_abs_self _)))
    calc
      ‖G ζ‖ = Real.exp (K * (Complex.exp ζ).re) * ‖g (Complex.exp ζ)‖ := by
        dsimp only [G]; rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul]
      _ ≤ Real.exp (K * Real.exp |ζ.re|) * (Cg * Real.exp ((B + A) * ‖Complex.exp ζ‖)) := by
        gcongr; exact hg_bound _ hexp_re_nn
      _ ≤ Real.exp (K * Real.exp |ζ.re|) * (Cg * Real.exp ((B + A) * Real.exp |ζ.re|)) := by
        gcongr; rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_abs_self _)
      _ = Cg * (Real.exp (K * Real.exp |ζ.re|) * Real.exp ((B + A) * Real.exp |ζ.re|)) := by ring
      _ = Cg * Real.exp ((K + (B + A)) * Real.exp |ζ.re|) := by
        rw [← Real.exp_add]; congr 2; ring
  let R₀ : ℝ := 2 / (Real.pi * Real.sin θ)
  let C_ray : ℝ := max (Cg * Real.exp ((K + (B + A)) * R₀)) (4 * M * Real.exp (B / 2))
  have hG_ray : ∀ ζ : ℂ, ζ.im = -θ ∨ ζ.im = θ → ‖G ζ‖ ≤ C_ray := by
    intro ζ hζ_im
    let r : ℝ := Real.exp ζ.re
    have hr_pos : 0 < r := Real.exp_pos ζ.re
    have hcos_eq : Real.cos ζ.im = Real.cos θ := by
      rcases hζ_im with h | h <;> rw [h]; exact Real.cos_neg θ
    have habs_sin : |Real.sin ζ.im| = Real.sin θ := by
      rcases hζ_im with h | h <;> rw [h]
      · rw [Real.sin_neg, abs_neg, abs_of_pos hsinθ_pos]
      · exact abs_of_pos hsinθ_pos
    have hexp_re : (Complex.exp ζ).re = r * Real.cos θ := by rw [Complex.exp_re, hcos_eq]
    have hexp_abs_im : |(Complex.exp ζ).im| = r * Real.sin θ := by
      rw [Complex.exp_im, abs_mul, abs_of_pos hr_pos, habs_sin]
    rcases le_or_gt r R₀ with hr_le | hr_gt
    · have h1 : ‖G ζ‖ ≤ Cg * Real.exp ((K + (B + A)) * R₀) := by
        calc
          ‖G ζ‖ = Real.exp (K * (r * Real.cos θ)) * ‖g (Complex.exp ζ)‖ := by
            dsimp only [G]; rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, hexp_re]
          _ ≤ Real.exp (K * R₀) * (Cg * Real.exp ((B + A) * r)) := by
            gcongr
            · exact (mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hr_pos.le).trans (by linarith)
            · simpa [Complex.norm_exp] using hg_bound (Complex.exp ζ) (by rw [hexp_re]; positivity)
          _ ≤ Real.exp (K * R₀) * (Cg * Real.exp ((B + A) * R₀)) := by gcongr
          _ = Cg * (Real.exp (K * R₀) * Real.exp ((B + A) * R₀)) := by ring
          _ = Cg * Real.exp ((K + (B + A)) * R₀) := by rw [← Real.exp_add]; congr 2; ring
      exact h1.trans (le_max_left _ _)
    · have hu_gt : 2 < Real.pi * (r * Real.sin θ) := by
        have h0 := (div_lt_iff₀ (mul_pos Real.pi_pos hsinθ_pos)).mp hr_gt; linarith
      have hsinh_lb : Real.exp (Real.pi * (r * Real.sin θ)) / 4 ≤
          ‖Complex.sin ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2))‖ := by
        have him_shift : ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2)).im =
            Real.pi * (Complex.exp ζ).im := by simp [mul_add]
        have h1 := Complex.abs_sinh_im_le_norm_sin ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2))
        rw [him_shift, Complex.abs_sinh_eq, abs_mul, abs_of_pos Real.pi_pos, hexp_abs_im] at h1
        have hexp_u : (3 : ℝ) ≤ Real.exp (Real.pi * (r * Real.sin θ)) := by
          linarith [Real.add_one_le_exp (Real.pi * (r * Real.sin θ))]
        have hexp_neg_u : Real.exp (-(Real.pi * (r * Real.sin θ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have h2 : Real.exp (Real.pi * (r * Real.sin θ)) / 4 ≤
            Real.sinh (Real.pi * (r * Real.sin θ)) := by rw [Real.sinh_eq]; linarith
        exact h2.trans h1
      have hsin_ne : Complex.sin ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2)) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hsinh_lb
        linarith [Real.exp_pos (Real.pi * (r * Real.sin θ))]
      have hf_ub : ‖f (Complex.exp ζ + 1 / 2)‖ ≤
          M * Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ)) := by
        have hre_s : (Complex.exp ζ + (1 / 2 : ℂ)).re = r * Real.cos θ + 1 / 2 := by
          have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
          rw [add_re, hexp_re, hhalf_re]
        have him_s : |(Complex.exp ζ + (1 / 2 : ℂ)).im| = r * Real.sin θ := by
          have hhalf_im : (1 / 2 : ℂ).im = 0 := by norm_num
          rw [add_im, hhalf_im, add_zero, hexp_abs_im]
        have h := haniso (Complex.exp ζ + 1 / 2) (by rw [hre_s]; positivity)
        rw [hre_s, him_s] at h
        have hexp_eq : Real.exp (B * (r * Real.cos θ + 1 / 2) + A * (r * Real.sin θ)) =
            Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ)) := by congr 1; ring
        rwa [hexp_eq] at h
      have hG_eq : ‖G ζ‖ = Real.exp (K * (r * Real.cos θ)) *
          (‖f (Complex.exp ζ + 1 / 2)‖ /
            ‖Complex.sin ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2))‖) := by
        dsimp only [G]
        rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, hexp_re,
          hg_quot _ hsin_ne, norm_div]
      have h2 : ‖G ζ‖ ≤ 4 * M * Real.exp (B / 2) := by
        calc
          ‖G ζ‖ ≤ Real.exp (K * (r * Real.cos θ)) *
              ((M * Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ))) /
                (Real.exp (Real.pi * (r * Real.sin θ)) / 4)) := by
            rw [hG_eq]
            exact mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hf_ub (div_pos (Real.exp_pos _) (by norm_num)) hsinh_lb)
              (Real.exp_pos _).le
          _ = 4 * M * (Real.exp (K * (r * Real.cos θ)) *
              (Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ)) /
                Real.exp (Real.pi * (r * Real.sin θ)))) := by ring
          _ = 4 * M * Real.exp (B / 2) *
              Real.exp (((K + B) * Real.cos θ - (Real.pi - A) * Real.sin θ) * r) := by
            have hexp_alg : Real.exp (K * (r * Real.cos θ)) *
                (Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ)) /
                  Real.exp (Real.pi * (r * Real.sin θ))) =
                Real.exp (B / 2) *
                  Real.exp (((K + B) * Real.cos θ - (Real.pi - A) * Real.sin θ) * r) := by
              rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [hexp_alg]; ring
          _ ≤ 4 * M * Real.exp (B / 2) * 1 := by
            gcongr
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr_pos.le)
          _ = 4 * M * Real.exp (B / 2) := mul_one _
      exact h2.trans (le_max_right _ _)
  have hG_real : ∀ x : ℝ, 0 < x → Real.exp (K * x) * ‖g x‖ ≤ C_ray := by
    intro x hx
    let ζ : ℂ := (Real.log x : ℂ)
    have hζ_im : ζ.im = 0 := Complex.ofReal_im _
    have hbound := PhragmenLindelof.horizontal_strip hG_diffCont hG_strip_O
      (fun w hw => hG_ray w (Or.inl hw)) (fun w hw => hG_ray w (Or.inr hw))
      (by rw [hζ_im]; linarith) (by rw [hζ_im]; linarith)
    have hexp_ζ : Complex.exp ζ = (x : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hx]
    have hnorm_Gx : ‖G ζ‖ = Real.exp (K * x) * ‖g x‖ := by
      dsimp only [G]
      rw [hexp_ζ, norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.ofReal_re]
    rwa [← hnorm_Gx]
  have htend : Tendsto (fun x : ℝ => C_ray * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C_ray
  refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ htend
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpow : Real.exp x ^ m * ‖g x‖ = Real.exp (-x) * (Real.exp (K * x) * ‖g x‖) := by
    rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]; congr 2; dsimp only [K]; ring
  rw [hpow, mul_comm C_ray]
  exact mul_le_mul_of_nonneg_left (hG_real x hx) (Real.exp_pos _).le

end PhragmenLindelof

namespace Complex

/-- Bundled anisotropic upgrade for functions satisfying `Complex.IsCarlsonGrowth`. -/
theorem IsCarlsonGrowth.anisotropic_bound {f : ℂ → ℂ} (hf : IsCarlsonGrowth f) :
    ∃ A < Real.pi, ∃ B M : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < M ∧
      ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * Real.exp (B * z.re + A * |z.im|) := by
  rcases hf.bound_right with ⟨B₀, C₁, hB₀⟩
  rcases hf.bound_imag with ⟨A₀, hA₀_lt, C₀, hA₀⟩
  exact PhragmenLindelof.anisotropic_right_half_plane hf.diffCont hA₀_lt hB₀ hA₀

end Complex
