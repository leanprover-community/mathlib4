/-
Copyright (c) 2026 Loreto Parisi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Loreto Parisi
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Residue theorem for rectangles

Mathlib has the Cauchy–Goursat theorem for rectangles
(`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`). In this file we
extend it to functions with finitely many simple poles in the interior of the rectangle.

All boundary integrals are written in the form used by
`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`; when `z` is the
lower left corner and `w` is the upper right corner, this is the counterclockwise integral over
the boundary of the rectangle.

## Main statements

* `Complex.integral_boundary_rect_eq_zero_of_hasDerivAt`: if `f` has a primitive on a
  neighborhood of each point of the boundary of the rectangle, then its boundary integral
  vanishes.
* `Complex.integral_boundary_rect_zpow_sub_eq_zero`: for `m ≠ -1` and `p` not on the boundary,
  the boundary integral of `(s - p) ^ m` vanishes.
* `Complex.integral_boundary_rect_sub_inv_eq_two_pi_I`: if `p` is in the interior of the
  rectangle, then the boundary integral of `(s - p)⁻¹` is `2πi`.
* `Complex.integral_boundary_rect_add_sum_sub_inv_smul`: the boundary integral of
  `g s + ∑ p ∈ S, (s - p)⁻¹ • c p`, where `g` is holomorphic, is `2πi • ∑ p ∈ S, c p`.
* `Complex.integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto`: **residue theorem** for
  simple poles. If `f` is complex differentiable on the closed rectangle except at a finite set
  `S` of interior points, and `(s - p) • f s → c p` as `s → p` for each `p ∈ S`, then the
  boundary integral of `f` is `2πi • ∑ p ∈ S, c p`. The value `c p` is the residue of `f` at `p`
  (if `c p = 0`, the singularity at `p` is removable).

## Implementation notes

The integral of `(s - p)⁻¹` is computed edge by edge with the fundamental theorem of calculus,
using `log (s - p)` as a primitive on the bottom, top and right edges and `log (p - s)` on the
left edge. The general case is reduced to the Cauchy–Goursat theorem by subtracting the principal
parts and removing the resulting removable singularities.

An earlier draft of a residue theorem for rectangles is Mathlib PR #39232 by Jeremy Tan, which
uses a rotated logarithm for the left edge and bundles the hypotheses in a structure. This file
gives an independent, shorter development with unbundled hypotheses.

## References

* L. Ahlfors, *Complex Analysis* (3rd ed.), §4.5.

## Tags

residue theorem, rectangle, contour integral, Cauchy–Goursat
-/

public section

open Set Filter Topology MeasureTheory intervalIntegral Asymptotics
open scoped Interval Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Auxiliary definitions and lemmas -/

/-- The boundary integral of `f` over the rectangle with corners `z` and `w`. -/
private noncomputable def bdry (f : ℂ → E) (z w : ℂ) : E :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (re w + y * I)) -
    I • (∫ y : ℝ in z.im..w.im, f (re z + y * I))

/-- The boundary of the rectangle with corners `z` and `w`. -/
private def rbd (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ [[z.im, w.im]] \
    Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)

private lemma mem_rbd_hor {z w : ℂ} {x y : ℝ} (hx : x ∈ [[z.re, w.re]])
    (hy : y = z.im ∨ y = w.im) : (x + y * I : ℂ) ∈ rbd z w := by
  refine ⟨mem_reProdIm.2 ⟨by simpa using hx, ?_⟩, fun h => ?_⟩
  · rcases hy with rfl | rfl <;> simp
  · have := (mem_reProdIm.1 h).2
    simp only [ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, add_zero, add_im, mul_im,
      zero_add, mem_Ioo] at this
    rcases hy with rfl | rfl
    · rcases le_total z.im w.im with h' | h' <;> simp_all
    · rcases le_total z.im w.im with h' | h' <;> simp_all

private lemma mem_rbd_ver {z w : ℂ} {x y : ℝ} (hy : y ∈ [[z.im, w.im]])
    (hx : x = z.re ∨ x = w.re) : (x + y * I : ℂ) ∈ rbd z w := by
  refine ⟨mem_reProdIm.2 ⟨?_, by simpa using hy⟩, fun h => ?_⟩
  · rcases hx with rfl | rfl <;> simp
  · have := (mem_reProdIm.1 h).1
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, mem_Ioo] at this
    rcases hx with rfl | rfl
    · rcases le_total z.re w.re with h' | h' <;> simp_all
    · rcases le_total z.re w.re with h' | h' <;> simp_all

/-- The four interval integrals in `bdry f z w` exist. -/
private structure EdgeIntegrable (f : ℂ → E) (z w : ℂ) : Prop where
  bot : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re
  top : IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re
  right : IntervalIntegrable (fun y : ℝ => f (re w + y * I)) volume z.im w.im
  left : IntervalIntegrable (fun y : ℝ => f (re z + y * I)) volume z.im w.im

omit [NormedSpace ℂ E] in
private lemma edgeIntegrable_of_continuousOn {f : ℂ → E} {z w : ℂ}
    (hf : ContinuousOn f (rbd z w)) : EdgeIntegrable f z w := by
  have hh : ∀ y : ℝ, y = z.im ∨ y = w.im →
      IntervalIntegrable (fun x : ℝ => f (x + y * I)) volume z.re w.re := fun y hy =>
    (hf.comp (by fun_prop) fun x hx => mem_rbd_hor hx hy).intervalIntegrable
  have hv : ∀ x : ℝ, x = z.re ∨ x = w.re →
      IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume z.im w.im := fun x hx =>
    (hf.comp (by fun_prop) fun y hy => mem_rbd_ver hy hx).intervalIntegrable
  exact ⟨hh _ (.inl rfl), hh _ (.inr rfl), hv _ (.inr rfl), hv _ (.inl rfl)⟩

omit [NormedSpace ℂ E] in
private lemma EdgeIntegrable.add {f g : ℂ → E} {z w : ℂ} (hf : EdgeIntegrable f z w)
    (hg : EdgeIntegrable g z w) : EdgeIntegrable (fun s => f s + g s) z w :=
  ⟨hf.bot.add hg.bot, hf.top.add hg.top, hf.right.add hg.right, hf.left.add hg.left⟩

private lemma bdry_add {f g : ℂ → E} {z w : ℂ} (hf : EdgeIntegrable f z w)
    (hg : EdgeIntegrable g z w) : bdry (fun s => f s + g s) z w = bdry f z w + bdry g z w := by
  simp only [bdry, integral_add hf.bot hg.bot, integral_add hf.top hg.top,
    integral_add hf.right hg.right, integral_add hf.left hg.left, smul_add]
  abel

private lemma bdry_smul [CompleteSpace E] {f : ℂ → ℂ} {z w : ℂ} (c : E) :
    bdry (fun s => f s • c) z w = bdry f z w • c := by
  simp only [bdry, intervalIntegral.integral_smul_const, smul_assoc, sub_smul, add_smul]

omit [NormedSpace ℂ E] in
private lemma EdgeIntegrable.sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → E} {z w : ℂ}
    (hf : ∀ i ∈ S, EdgeIntegrable (f i) z w) : EdgeIntegrable (fun s => ∑ i ∈ S, f i s) z w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨intervalIntegrable_const, intervalIntegrable_const, intervalIntegrable_const,
      intervalIntegrable_const⟩
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma bdry_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → E} {z w : ℂ}
    (hf : ∀ i ∈ S, EdgeIntegrable (f i) z w) :
    bdry (fun s => ∑ i ∈ S, f i s) z w = ∑ i ∈ S, bdry (f i) z w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bdry]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [bdry_add (hf a (Finset.mem_insert_self a S))
      (EdgeIntegrable.sum S fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma bdry_congr {f g : ℂ → E} {z w : ℂ} (h : EqOn f g (rbd z w)) :
    bdry f z w = bdry g z w := by
  have hh : ∀ y : ℝ, y = z.im ∨ y = w.im →
      ∫ x : ℝ in z.re..w.re, f (x + y * I) = ∫ x : ℝ in z.re..w.re, g (x + y * I) :=
    fun y hy => integral_congr fun x hx => h (mem_rbd_hor hx hy)
  have hv : ∀ x : ℝ, x = z.re ∨ x = w.re →
      ∫ y : ℝ in z.im..w.im, f (x + y * I) = ∫ y : ℝ in z.im..w.im, g (x + y * I) :=
    fun x hx => integral_congr fun y hy => h (mem_rbd_ver hy hx)
  simp only [bdry, hh _ (.inl rfl), hh _ (.inr rfl), hv _ (.inl rfl), hv _ (.inr rfl)]

variable [CompleteSpace E]

/-- Fundamental theorem of calculus along a horizontal segment. -/
private lemma integral_hor_eq_sub {f F : ℂ → E} {a b y : ℝ}
    (hF : ∀ x ∈ [[a, b]], HasDerivAt F (f (x + y * I)) (x + y * I))
    (hf : IntervalIntegrable (fun x : ℝ => f (x + y * I)) volume a b) :
    ∫ x : ℝ in a..b, f (x + y * I) = F (b + y * I) - F (a + y * I) := by
  refine integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => F (x + y * I)) (fun x hx => ?_) hf
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + y * I) 1 x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).add_const (y * I : ℂ)
  simpa [Function.comp_def] using (hF x hx).scomp x h1

/-- Fundamental theorem of calculus along a vertical segment. -/
private lemma integral_ver_eq_sub {f F : ℂ → E} {a b x : ℝ}
    (hF : ∀ y ∈ [[a, b]], HasDerivAt F (f (x + y * I)) (x + y * I))
    (hf : IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume a b) :
    I • ∫ y : ℝ in a..b, f (x + y * I) = F (x + b * I) - F (x + a * I) := by
  rw [← intervalIntegral.integral_smul]
  refine integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => F (x + y * I)) (fun y hy => ?_)
    (hf.smul I)
  have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + t * I) I y := by
    simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  simpa [Function.comp_def] using (hF y hy).scomp y h1

private lemma bdry_eq_zero_of_hasDerivAt {f F : ℂ → E} {z w : ℂ}
    (hF : ∀ s ∈ rbd z w, HasDerivAt F (f s) s) (hf : EdgeIntegrable f z w) : bdry f z w = 0 := by
  rw [bdry, integral_hor_eq_sub (F := F) (fun x hx => hF _ (mem_rbd_hor hx (.inl rfl))) hf.bot,
    integral_hor_eq_sub (F := F) (fun x hx => hF _ (mem_rbd_hor hx (.inr rfl))) hf.top,
    integral_ver_eq_sub (F := F) (fun y hy => hF _ (mem_rbd_ver hy (.inr rfl))) hf.right,
    integral_ver_eq_sub (F := F) (fun y hy => hF _ (mem_rbd_ver hy (.inl rfl))) hf.left]
  abel

private lemma log_sub_log_neg_of_im_pos {u : ℂ} (hu : 0 < u.im) : log u - log (-u) = π * I := by
  apply ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos hu]

private lemma log_sub_log_neg_of_im_neg {u : ℂ} (hu : u.im < 0) :
    log u - log (-u) = -(π * I) := by
  apply ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg hu]

private lemma ne_of_mem_rbd {z w p s : ℂ} (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hs : s ∈ rbd z w) : s ≠ p := by
  rintro rfl
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := mem_reProdIm.1 hp
  exact hs.2 (mem_reProdIm.2 ⟨⟨min_lt_of_left_lt h1, lt_max_of_lt_right h2⟩,
    ⟨min_lt_of_left_lt h3, lt_max_of_lt_right h4⟩⟩)

private lemma bdry_sub_inv {z w p : ℂ} (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    bdry (fun s => (s - p)⁻¹) z w = 2 * π * I := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := mem_reProdIm.1 hp
  have hc : EdgeIntegrable (fun s => (s - p)⁻¹) z w := edgeIntegrable_of_continuousOn
    fun s hs => ((continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.2 (ne_of_mem_rbd hp hs))).continuousWithinAt
  -- `log (s - p)` is a primitive of `(s - p)⁻¹` on the bottom, top and right edges
  have hlog : ∀ s : ℂ, s - p ∈ slitPlane → HasDerivAt (fun s => log (s - p)) (s - p)⁻¹ s :=
    fun s hs => by simpa using ((hasDerivAt_id s).sub_const p).clog hs
  -- `log (p - s)` is a primitive of `(s - p)⁻¹` on the left edge
  have hlog' : ∀ s : ℂ, p - s ∈ slitPlane → HasDerivAt (fun s => log (p - s)) (s - p)⁻¹ s := by
    intro s hs
    convert ((hasDerivAt_const s p).sub (hasDerivAt_id' s)).clog hs using 1
    simp only [Pi.sub_apply]
    rw [zero_sub, neg_div, ← div_neg, neg_sub, one_div]
  have hb := integral_hor_eq_sub (f := fun s => (s - p)⁻¹) (F := fun s => log (s - p))
    (y := z.im) (fun x _ => hlog _ (mem_slitPlane_iff.2 (.inr (ne_of_lt (by simp; linarith)))))
    hc.bot
  have ht := integral_hor_eq_sub (f := fun s => (s - p)⁻¹) (F := fun s => log (s - p))
    (y := w.im) (fun x _ => hlog _ (mem_slitPlane_iff.2 (.inr (ne_of_gt (by simp; linarith)))))
    hc.top
  have hr := integral_ver_eq_sub (f := fun s => (s - p)⁻¹) (F := fun s => log (s - p))
    (x := w.re) (fun y _ => hlog _ (mem_slitPlane_iff.2 (.inl (by simp; linarith)))) hc.right
  have hl := integral_ver_eq_sub (f := fun s => (s - p)⁻¹) (F := fun s => log (p - s))
    (x := z.re) (fun y _ => hlog' _ (mem_slitPlane_iff.2 (.inl (by simp; linarith)))) hc.left
  rw [bdry, hb, ht, hr, hl]
  have e1 := log_sub_log_neg_of_im_pos (u := (z.re : ℂ) + w.im * I - p) (by simp; linarith)
  have e2 := log_sub_log_neg_of_im_neg (u := (z.re : ℂ) + z.im * I - p) (by simp; linarith)
  rw [neg_sub] at e1 e2
  linear_combination e1 - e2

/-! ### Main results -/

/-- If `f` has a primitive on a neighborhood of each point of the boundary of the rectangle with
corners `z` and `w`, and `f` is continuous on this boundary, then the integral of `f` over the
boundary vanishes. -/
theorem integral_boundary_rect_eq_zero_of_hasDerivAt {f F : ℂ → E} {z w : ℂ}
    (hF : ∀ s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]] \
      Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im),
      HasDerivAt F (f s) s)
    (hf : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]] \
      Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im))) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, f (re w + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, f (re z + y * I)) = 0 :=
  bdry_eq_zero_of_hasDerivAt hF (edgeIntegrable_of_continuousOn hf)

/-- If `m ≠ -1` and `p` is not on the boundary of the rectangle with corners `z` and `w`, then
the integral of `(s - p) ^ m` over the boundary of the rectangle vanishes. -/
theorem integral_boundary_rect_zpow_sub_eq_zero {z w p : ℂ} {m : ℤ} (hm : m ≠ -1)
    (hp : p ∉ [[z.re, w.re]] ×ℂ [[z.im, w.im]] \
      Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)) :
    (∫ x : ℝ in z.re..w.re, (x + z.im * I - p) ^ m) -
      (∫ x : ℝ in z.re..w.re, (x + w.im * I - p) ^ m) +
      I • (∫ y : ℝ in z.im..w.im, (re w + y * I - p) ^ m) -
      I • (∫ y : ℝ in z.im..w.im, (re z + y * I - p) ^ m) = 0 := by
  have hm' : ((m + 1 : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast fun h => hm (by omega)
  have hne : ∀ s ∈ rbd z w, s - p ≠ 0 := fun s hs h => hp (sub_eq_zero.1 h ▸ hs)
  refine integral_boundary_rect_eq_zero_of_hasDerivAt (f := fun s => (s - p) ^ m)
    (F := fun s => (s - p) ^ (m + 1) / ((m + 1 : ℤ) : ℂ)) (fun s hs => ?_) fun s hs => ?_
  · have h1 : HasDerivAt (fun s => (s - p) ^ (m + 1)) (((m + 1 : ℤ) : ℂ) * (s - p) ^ m) s := by
      simpa using (hasDerivAt_zpow (m + 1) (s - p) (.inl (hne s hs))).comp_sub_const s p
    convert h1.div_const ((m + 1 : ℤ) : ℂ) using 1
    rw [mul_div_cancel_left₀ _ hm']
  · exact ((continuousAt_id.sub continuousAt_const).zpow₀ m
      (.inl (hne s hs))).continuousWithinAt

/-- If `p` lies in the interior of the rectangle with lower left corner `z` and upper right
corner `w`, then the integral of `(s - p)⁻¹` over the boundary of the rectangle is `2πi`. -/
theorem integral_boundary_rect_sub_inv_eq_two_pi_I {z w p : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, (x + z.im * I - p)⁻¹) -
      (∫ x : ℝ in z.re..w.re, (x + w.im * I - p)⁻¹) +
      I • (∫ y : ℝ in z.im..w.im, (re w + y * I - p)⁻¹) -
      I • (∫ y : ℝ in z.im..w.im, (re z + y * I - p)⁻¹) = 2 * π * I :=
  bdry_sub_inv hp

/-- Let `S` be a finite set of points in the interior of the rectangle with lower left corner `z`
and upper right corner `w`. If `g` is continuous on the closed rectangle and complex
differentiable at all but countably many points of its interior, then the boundary integral of
`s ↦ g s + ∑ p ∈ S, (s - p)⁻¹ • c p` is `2πi • ∑ p ∈ S, c p`. -/
theorem integral_boundary_rect_add_sum_sub_inv_smul {g : ℂ → E} {z w : ℂ} {S : Finset ℂ}
    (c : ℂ → E) (hS : ∀ p ∈ S, p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) (t : Set ℂ)
    (ht : t.Countable) (hc : ContinuousOn g ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hd : ∀ x ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ t,
      DifferentiableAt ℂ g x) :
    (∫ x : ℝ in z.re..w.re, (g (x + z.im * I) + ∑ p ∈ S, (x + z.im * I - p)⁻¹ • c p)) -
      (∫ x : ℝ in z.re..w.re, (g (x + w.im * I) + ∑ p ∈ S, (x + w.im * I - p)⁻¹ • c p)) +
      I • (∫ y : ℝ in z.im..w.im, (g (re w + y * I) + ∑ p ∈ S, (re w + y * I - p)⁻¹ • c p)) -
      I • (∫ y : ℝ in z.im..w.im, (g (re z + y * I) + ∑ p ∈ S, (re z + y * I - p)⁻¹ • c p)) =
      (2 * π * I) • ∑ p ∈ S, c p := by
  have hpp : ∀ p ∈ S, EdgeIntegrable (fun s => (s - p)⁻¹ • c p) z w := fun p hp =>
    edgeIntegrable_of_continuousOn fun s hs =>
      (((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.2 (ne_of_mem_rbd (hS p hp) hs))).smul continuousAt_const).continuousWithinAt
  have hg : EdgeIntegrable g z w :=
    edgeIntegrable_of_continuousOn (hc.mono sdiff_subset)
  change bdry (fun s => g s + ∑ p ∈ S, (s - p)⁻¹ • c p) z w = _
  rw [bdry_add hg (EdgeIntegrable.sum S hpp), bdry_finset_sum S hpp,
    show bdry g z w = 0 from integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g z w t ht hc hd, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [bdry_smul, bdry_sub_inv (hS p hp)]

/-- **Residue theorem** for rectangles, simple poles. Let `S` be a finite set of points in the
interior of the rectangle with lower left corner `z` and upper right corner `w`. Suppose that `f`
is complex differentiable on the closed rectangle minus `S`, and that for each `p ∈ S`,
`(s - p) • f s` tends to `c p` as `s` tends to `p` (so `f` has at most a simple pole at `p`, with
residue `c p`). Then the integral of `f` over the boundary of the rectangle is
`2πi • ∑ p ∈ S, c p`. -/
theorem integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto {f : ℂ → E} {z w : ℂ}
    {S : Finset ℂ} {c : ℂ → E} (hS : ∀ p ∈ S, p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hf : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]] \ S))
    (hc : ∀ p ∈ S, Tendsto (fun s => (s - p) • f s) (𝓝[≠] p) (𝓝 (c p))) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, f (re w + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, f (re z + y * I)) = (2 * π * I) • ∑ p ∈ S, c p := by
  classical
  set R := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hR
  set U := Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) with hU
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hUR : U ⊆ R := reProdIm_subset_iff'.2 (.inl ⟨Ioo_subset_Icc_self, Ioo_subset_Icc_self⟩)
  have hSU : ∀ p ∈ S, p ∈ U := fun p hp => by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := mem_reProdIm.1 (hS p hp)
    exact mem_reProdIm.2 ⟨⟨min_lt_of_left_lt h1, lt_max_of_lt_right h2⟩,
      ⟨min_lt_of_left_lt h3, lt_max_of_lt_right h4⟩⟩
  -- the principal parts and the regular part `g`
  set P : ℂ → E := fun s => ∑ p ∈ S, (s - p)⁻¹ • c p with hP
  set g : ℂ → E := fun s => f s - P s with hg
  have hPd : ∀ s ∉ (S : Set ℂ), DifferentiableAt ℂ P s := fun s hs => by
    refine DifferentiableAt.fun_sum fun p hp => ?_
    exact ((differentiableAt_id.sub_const p).inv
      (sub_ne_zero.2 fun h => hs (by rw [show s = p from h]; exact hp))).smul_const (c p)
  have hgd : ∀ s ∈ U \ S, DifferentiableAt ℂ g s := fun s hs =>
    ((hf s ⟨hUR hs.1, hs.2⟩).differentiableAt
      (mem_of_superset ((hUo.sdiff S.finite_toSet.isClosed).mem_nhds hs)
        (sdiff_subset_sdiff_left hUR))).sub (hPd s hs.2)
  -- `g` has a removable singularity at each `p ∈ S`
  have hlim : ∀ p ∈ S, Tendsto g (𝓝[≠] p) (𝓝 (limUnder (𝓝[≠] p) g)) := by
    intro p hp
    have hev : ∀ᶠ s in 𝓝[≠] p, s ∈ U \ S := by
      have : U \ ↑(S.erase p) ∈ 𝓝 p :=
        (hUo.sdiff (S.erase p).finite_toSet.isClosed).mem_nhds ⟨hSU p hp, by simp⟩
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with s hs hsp
      exact ⟨hs.1, fun h => hs.2 (Finset.mem_erase.2 ⟨hsp, h⟩)⟩
    refine tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO
      (hev.mono fun s hs => hgd s hs) ?_
    -- `(s - p) • g s → 0`
    have h0 : Tendsto (fun s => (s - p) • g s) (𝓝[≠] p) (𝓝 0) := by
      have hq : ∀ q ∈ S.erase p,
          Tendsto (fun s => (s - p) • ((s - q)⁻¹ • c q)) (𝓝[≠] p) (𝓝 0) := by
        intro q hq
        have hqp : p - q ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hq).symm
        have : Tendsto (fun s => (s - p) • ((s - q)⁻¹ • c q)) (𝓝 p)
            (𝓝 ((p - p) • ((p - q)⁻¹ • c q))) :=
          ((continuous_id.sub continuous_const).tendsto p).smul
            ((((continuous_id.sub continuous_const).continuousAt).inv₀ hqp).smul
              continuousAt_const)
        simpa using this.mono_left nhdsWithin_le_nhds
      have hpp : Tendsto (fun s => (s - p) • ((s - p)⁻¹ • c p)) (𝓝[≠] p) (𝓝 (c p)) :=
        tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun s hs => by
          exact (smul_inv_smul₀ (sub_ne_zero.2 hs) (c p)).symm
      have hsum := tendsto_finsetSum (S.erase p) hq
      have := ((hc p hp).sub hpp).sub hsum
      simp only [sub_self, Finset.sum_const_zero] at this
      refine this.congr' (Eventually.of_forall fun s => ?_)
      change _ = (s - p) • (f s - ∑ q ∈ S, (s - q)⁻¹ • c q)
      rw [← Finset.add_sum_erase S _ hp, smul_sub, smul_add, Finset.smul_sum]
      abel
    have hsmall : g =o[𝓝[≠] p] fun s => (s - p)⁻¹ := by
      have h1 : (fun s => (s - p) • g s) =o[𝓝[≠] p] fun _ => (1 : ℂ) :=
        (isLittleO_one_iff ℂ).2 h0
      have h2 := (isBigO_refl (fun s : ℂ => (s - p)⁻¹) (𝓝[≠] p)).smul_isLittleO h1
      refine (h2.congr' ?_ (Eventually.of_forall fun s => by simp)).congr_left fun _ => rfl
      exact eventually_nhdsWithin_of_forall fun s hs => inv_smul_smul₀ (sub_ne_zero.2 hs) _
    refine hsmall.sub (isLittleO_const_left.2 (.inr ?_))
    have h1 : Tendsto (fun s => s - p) (𝓝[≠] p) (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto' p 0 (by simp)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s => s - p) (𝓝[≠] p) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
        (eventually_nhdsWithin_of_forall fun s hs => sub_ne_zero.2 hs)
    exact tendsto_norm_inv_nhdsNE_zero_atTop.comp h2
  -- the continuous extension `G` of `g`
  set G : ℂ → E := fun s => if s ∈ S then limUnder (𝓝[≠] s) g else g s with hG
  have hGg : ∀ s ∉ S, G =ᶠ[𝓝 s] g := fun s hs => by
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hs] with t ht
    simp [hG, show t ∉ S from ht]
  have hGc : ContinuousOn G R := by
    intro s hs
    by_cases hsS : s ∈ S
    · refine ContinuousAt.continuousWithinAt ?_
      rw [continuousAt_iff_punctured_nhds]
      simp only [hG, hsS, ite_true]
      refine (hlim s hsS).congr' ?_
      have := (S.erase s).finite_toSet.isClosed.isOpen_compl.mem_nhds
        (show s ∉ (S.erase s : Set ℂ) by simp)
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with t ht hts
      have : t ∉ S := fun h => ht (Finset.mem_erase.2 ⟨hts, h⟩)
      simp [this]
    · have hRS : R \ S ∈ 𝓝[R] s := mem_nhdsWithin.2 ⟨(S : Set ℂ)ᶜ,
        S.finite_toSet.isClosed.isOpen_compl, hsS, fun t ht => ⟨ht.2, ht.1⟩⟩
      have hgc : ContinuousWithinAt g R s :=
        ((hf s ⟨hs, hsS⟩).continuousWithinAt.sub
          (hPd s hsS).continuousAt.continuousWithinAt).mono_of_mem_nhdsWithin hRS
      exact hgc.congr_of_eventuallyEq (nhdsWithin_le_nhds (hGg s hsS)) (by simp [hG, hsS])
  have hGd : ∀ s ∈ U \ S, DifferentiableAt ℂ G s := fun s hs =>
    (hgd s hs).congr_of_eventuallyEq (hGg s hs.2)
  have key := integral_boundary_rect_add_sum_sub_inv_smul c hS S S.countable_toSet hGc hGd
  change bdry (fun s => G s + P s) z w = _ at key
  change bdry f z w = _
  rw [← key]
  refine bdry_congr fun s hs => ?_
  have hsS : s ∉ S := fun h => (ne_of_mem_rbd (hS s h) hs) rfl
  simp [hG, hg, hsS]

end Complex
