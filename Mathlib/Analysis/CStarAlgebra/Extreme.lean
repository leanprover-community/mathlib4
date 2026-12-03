/-
Copyright (c) 2026 Monica Omar, Jireh Loreaux, Jon Bannon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar, Jireh Loreaux, Jon Bannon
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Unitary.Maps
public import Mathlib.Analysis.Convex.Strict.Extreme

import Mathlib.Algebra.Star.Orthogonal
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric

/-! # Extreme points of the closed unit ball in C⋆-algebras

This file contains results on the extreme points of the closed unit ball in (unital) C⋆-algebras.

## Main results

* `CStarAlgebra.isUnital_iff`: a C⋆-algebra is unital iff the extreme points of the closed unit ball
  is nonempty.
* `isStarProjection_iff_mem_extremePoints_setOfPred_nonneg_inter_unitClosedBall`: the star
  projections in a C⋆-algebra are exactly the extreme points of the nonnegative closed unit ball.

## TODO

+ Prove that the conclusion of `eq_zero_of_mem_extremePoints_unitClosedBall` (private lemma) is
  in fact also sufficient to conclude that `x` is an extreme point of the closed unit ball.
  Consequently, this characterizes the extreme points of the closed unit ball in unital C⋆-algebra.

## References

[C⋆-algebras and W⋆-algebras][sakai1971] -/

public section

open Set Metric CStarAlgebra Unitization CFC ComplexOrder

variable {A : Type*} [NonUnitalCStarAlgebra A]

-- TODO: this should be phrased in terms of partial isometries once we have those
theorem star_self_conjugate_eq_self_of_mem_extremePoints_unitClosedBall {a : A}
    (ha : a ∈ extremePoints ℝ (closedBall 0 1)) : a * star a * a = a := by
  /- Suppose `a` is an extreme point of the closed unit ball. Then we want to show that
  `a * star a * a = a`. It suffices to show `a * |a| = a`. -/
  let := spectralOrder A
  have := spectralOrderedRing A
  suffices a * abs a = a by grind [abs_mul_abs]
  obtain ⟨ha, h⟩ := mem_extremePoints_iff_left.mp ha
  simp only [mem_closedBall, dist_zero_right] at ha h
  /- Using the extremality of `a`, it suffices to show that `2 • a - a * |a|` is in the
  closed unit ball since `2⁻¹ • (2 • a - a * |a|) + 2⁻¹ • (a * |a|) = a`
  (and clearly `a * |a|` is in the closed unit ball since `a` is). -/
  refine @h _ ?_ ((2 : ℝ) • a - a * abs a) ?_ ⟨2⁻¹, 2⁻¹, by simp [smul_sub, ← two_mul]⟩
  · grw [norm_mul_le, norm_abs, ha, one_mul, ha]
  · /- To show this inequality (i.e., `‖2 • a - a * |a|‖ ≤ 1`), we first
    show equality with `‖2 • |a| - |a| * |a|‖` (using the C⋆-identity), and then pass to the
    continuous functional calculus where we then use `norm_cfcₙ_le` to show the rest
    (using the fact that the elements in the quasispectrum of `|a|`
    are bounded between `0` and `1`). -/
    calc
      _ = ‖(2 : ℝ) • abs a - abs a * abs a‖ := by
        simp [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self,
          star_sub, star_smul, star_trivial, star_mul, abs_nonneg a |>.star_eq, mul_sub,
          mul_smul_comm, sub_mul, smul_mul_assoc, ← abs_mul_abs, mul_assoc, ← mul_assoc _ a]
      _ = ‖cfcₙ (fun x : ℝ ↦ 2 * x - x * x) (abs a)‖ := by
        rw [cfcₙ_sub _ _, cfcₙ_const_mul _ _, cfcₙ_mul _ _, cfcₙ_id' ℝ (abs a)]
      _ ≤ 1 := norm_cfcₙ_le fun x hx ↦ by
        have := x.le_norm_self.trans (by grw [quasispectrum.norm_le_norm_of_mem hx, norm_abs, ha])
        rw [Real.norm_of_nonneg] <;> nlinarith [quasispectrum_nonneg_of_nonneg _ (by simp) _ hx]

attribute [local grind .] IsSelfAdjoint.star_mul_self IsIdempotentElem IsSelfAdjoint.mul_star_self
  star_self_conjugate_eq_self_of_mem_extremePoints_unitClosedBall
attribute [local grind] IsStarProjection

-- TODO: remove once we have general API for partial isometries
/-- Every extreme point in the closed unit ball of a `NonUnitalCStarAlgebra` is a
partial isometry (in other words, `star a * a` is a projection). -/
theorem isStarProjection_star_mul_self_of_mem_extremePoints_unitClosedBall
    {a : A} (ha : a ∈ extremePoints ℝ (closedBall 0 1)) : IsStarProjection (star a * a) := by
  grind

-- TODO: remove once we have general API for partial isometries
/-- Every extreme point in the closed unit ball of a `NonUnitalCStarAlgebra` is a
partial isometry (in other words, `a * star a` is a projection). -/
theorem isStarProjection_self_mul_star_of_mem_extremePoints_unitClosedBall
    {a : A} (ha : a ∈ extremePoints ℝ (closedBall 0 1)) : IsStarProjection (a * star a) := by
  grind

/-- If `x` is an extreme point in the closed unit ball of a C⋆-algebra `A`,
with initial projection `p = star x * x` and final projection `q = x * star x`,
"`(1 - q) A (1 - p) = 0`". Note: This notation is an informal
shorthand used in paper proofs to make them more transparent, but it is
nonsense to refer to `1`, and the notation means that everything should be
considered as fully expanded. This is reflected in the statement below. -/
private theorem eq_zero_of_mem_extremePoints_unitClosedBall ⦃x : A⦄
    (hx : x ∈ extremePoints ℝ (closedBall 0 1)) (b : A) :
    b - b * (star x * x) - (x * star x) * b + (x * star x) * b * (star x * x) = 0 := by
  -- First reduce to the case where the left-hand side lies in the closed unit ball.
  wlog ha :
      b - b * (star x * x) - (x * star x) * b + (x * star x) * b * (star x * x) ∈ closedBall 0 1
  · have hb : ‖b - b * (star x * x) - (x * star x) * b + (x * star x) * b * (star x * x)‖ ≠ 0 := by
      grind [mem_closedBall_zero_iff, norm_eq_zero]
    simpa [← smul_sub, ← smul_add, mul_smul_comm, smul_mul_assoc, norm_smul, inv_mul_le_one] using
      this hx (‖b - b * (star x * x) - (x * star x) * b + (x * star x) * b * (star x * x)‖⁻¹ • b)
  set a := b - b * (star x * x) - (x * star x) * b + (x * star x) * b * (star x * x) with hb
  have hP := isStarProjection_star_mul_self_of_mem_extremePoints_unitClosedBall hx
  have hQ := isStarProjection_self_mul_star_of_mem_extremePoints_unitClosedBall hx
  set p := star x * x with hp
  /- Notice that `x = q * x * p`, and `star x = p * star x * q` formally yield
  `star x * (1 - q) * b * (1 - p) = 0` with the above abusive notation. By substituting for `a` in
  `‖star a * x * star x * a‖` and expanding, we obtain this, and its adjoint, rigorously. -/
  have hxa : star x * a = 0 := by
    rw [← norm_eq_zero, ← mul_self_eq_zero, ← CStarRing.norm_star_mul_self]
    simp [hb, mul_add, mul_sub, add_mul, sub_mul]
    grind
  have hax : star a * x = 0 := by simpa [star_mul] using congr(star $hxa)
  /- Similarly, guided by the formal `star a = (1 - p) * star b * (1 - q)`, we obtain
  the following by substitution and expansion. -/
  have hpa : p * (star a * a) = 0 := by
    simp only [hb, mul_add, mul_sub, star_add, star_sub, star_mul, add_mul, sub_mul]
    grind [star_star_mul x x]
  -- The facts `hxa` and `hax` yield that cross terms vanish.
  have : star (x + a) * (x + a) = p + star a * a := by simp [hp, mul_add, add_mul, hax, hxa]
  -- This, the C⋆-identity and `hpa` obtain
  have : ‖p + star a * a‖ = ‖x + a‖ * ‖x + a‖ := by rw [← this, CStarRing.norm_star_mul_self]
  /- Since `p` and `star a * a` are self-adjoint
  with product zero that the norm of their sum is the max of the norms of these contractions. -/
  have hmax : ‖p + star a * a‖ ≤ 1 := by
    rw [(IsSelfAdjoint.star_mul_self x |>.isStarOrtho_iff_mul_eq_zero
        (.star_mul_self a) |>.mpr hpa).norm_add, sup_le_iff]
    simp only [CStarRing.norm_star_mul_self]
    grw [mem_closedBall_zero_iff.mp hx.1, mem_closedBall_zero_iff.mp hx.1,
      mem_closedBall_zero_iff.mp ha, mem_closedBall_zero_iff.mp ha, one_mul, and_self]
  have : ‖x + a‖ ≤ 1 := sq_le_one_iff₀ (by positivity) |>.mp <| by grind
  /- Using `hxa` and `hax`, cross terms vanish and we have
  `‖x - a‖ * ‖x - a‖ = ‖p + star a * a‖ ≤ 1`. -/
  have : ‖x - a‖ ≤ 1 := sq_le_one_iff₀ (by positivity) |>.mp <| by
    simp [sq, ← CStarRing.norm_star_mul_self, sub_mul, mul_sub, hax, hxa, ← hp, hmax]
  rw [mem_extremePoints_iff_left] at hx
  exact add_eq_left.mp <| @hx.2 (x + a) (by simpa) (x - a) (by simpa)
    ⟨2⁻¹, 2⁻¹, by simp [smul_add, smul_sub, ← add_smul, ← one_div]⟩

open Filter Topology in
private theorem CStarAlgebra.right_identity_of_forall_eq_zero ⦃x : A⦄
    (hx : ∀ t, t - t * (star x * x) - x * star x * t + x * star x * t * (star x * x) = 0) (a : A) :
    a * (star x * x + x * star x - x * star x * (star x * x)) = a := by
  let := spectralOrder A
  have := spectralOrderedRing A
  let u := approximateUnit A
  have hu := increasingApproximateUnit A
  let f (t : A) : A := t - t * (star x * x) - x * star x * t + x * star x * t * (star x * x)
  replace hx : ∀ t, f t = 0 := hx
  have h_tendsto : Tendsto (fun t ↦ a * f t) u
      (𝓝 (a - a * (star x * x + x * star x - x * star x * (star x * x)))) := by
    conv => enter [1, t]; simp only [f]; rw [sub_add, sub_sub, add_sub, mul_sub]
    apply_rules [Tendsto.sub, Tendsto.add, hu.tendsto_mul_left, hu.tendsto_mul_right,
      Tendsto.mul_const, Tendsto.const_mul]
  simpa [hx, sub_eq_zero, eq_comm (a := (0 : A)), eq_comm (a := a)] using h_tendsto

/-- When `x` is an extreme point of the closed unit ball in an a priori non-unital C⋆-algebra,
then `star x * x + x * star x - x * star x * star x * x` is a right identity.
(See also `CStarAlgebra.left_identity_of_mem_extremePoints` for the left identity.) -/
theorem CStarAlgebra.right_identity_of_mem_extremePoints {x : A}
    (hx : x ∈ extremePoints ℝ (closedBall 0 1)) (a : A) :
    a * (star x * x + x * star x - x * star x * (star x * x)) = a :=
  right_identity_of_forall_eq_zero
    (eq_zero_of_mem_extremePoints_unitClosedBall hx) a

/-- When `x` is an extreme point of the closed unit ball in an a priori non-unital C⋆-algebra,
then `star x * x + x * star x - x * star x * star x * x` is a left identity.
(See also `CStarAlgebra.right_identity_of_mem_extremePoints` for the right identity.) -/
theorem CStarAlgebra.left_identity_of_mem_extremePoints {x : A}
    (hx : x ∈ extremePoints ℝ (closedBall 0 1)) (a : A) :
    (star x * x + x * star x - x * star x * (star x * x)) * a = a := by
  simpa [add_comm] using congr(star $(right_identity_of_mem_extremePoints (x := star x)
    (by simpa using star_mem_star.mpr hx) (star a)))

open scoped ComplexStarModule in
lemma CStarAlgebra.one_mem_extremePoints_unitClosedBall (A : Type*) [CStarAlgebra A] :
    1 ∈ extremePoints ℝ (closedBall (0 : A) 1) := by
  nontriviality A
  /- Suppose that `1` is a convex combination of `x` and `y`. Then, since `1` is self
  adjoint, it is also a combination of their real and imaginary parts, which we
  call `a` and `b`. Moreover, `b` is a linear polynomial in the variable `a`, so we
  may write it as the continuous functional calculus applied to the appropriate
  function of `a`. -/
  refine ⟨by simp, fun x hx y hy hxy ↦ ?_⟩
  let +nondep (eq := ha') a : A := ℜ x
  let +nondep (eq := hb') b : A := ℜ y
  simp only [mem_closedBall, dist_zero_right] at hx hy
  have ha : ‖a‖ ≤ 1 := by simpa [ha'] using realPart.norm_le _ |>.trans hx
  have hb : ‖b‖ ≤ 1 := by simpa [hb'] using realPart.norm_le _ |>.trans hy
  obtain ⟨c₁, hc₁, c₂, hc₂, hc, hcab⟩ := by simpa [openSegment] using hxy
  replace hcab : c₁ • a + c₂ • b = 1 := by simpa [ha', hb'] using congr((ℜ $hcab : A))
  have : b = c₂⁻¹ • 1 - c₂⁻¹ • c₁ • a := by
    simpa [inv_smul_smul₀ hc₂.ne', eq_sub_iff_add_eq'] using congr(c₂⁻¹ • $hcab)
  /- By passing to functions, we will show that `a = 1`. We proceed by establishing the constant
  function `1` on the `ℝ`-spectrum of `a` is a convex combination of functions (one of
  which is the identity) which are bounded in absolute value by `1`. Since `1 : ℝ` is
  extreme in `Icc (-1) 1`, we conclude that these functions must be `1` on the
  spectrum of `a`. -/
  obtain rfl : a = 1 := by
    refine CFC.eq_one_of_spectrum_subset_one (R := ℝ) a fun r hr ↦ show r = 1 from ?_
    have h1_mem : (1 : ℝ) ∈ openSegment ℝ r (c₂⁻¹ - c₂⁻¹ * c₁ * r) :=
      ⟨c₁, c₂, hc₁, hc₂, hc, by simp [mul_assoc, mul_sub, hc₂.ne']⟩
    have key : (1 : ℝ) ∈ extremePoints ℝ (Icc (-1) 1) := by simp
    refine mem_extremePoints_iff_left.mp key |>.2 _ ?_ _ ?_ h1_mem
    · simpa [abs_le] using (spectrum.norm_le_norm_of_mem hr).trans ha
    · suffices c₂⁻¹ - c₂⁻¹ * c₁ * r ∈ spectrum ℝ b by
        simpa [abs_le] using (spectrum.norm_le_norm_of_mem this).trans hb
      rwa [this, ← Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, sub_eq_add_neg,
        add_comm c₂⁻¹, spectrum.add_mem_add_iff, ← spectrum.neg_eq, Set.neg_mem_neg, smul_smul,
        spectrum.smul_eq_smul _ _ (nonempty_of_mem hr), ← smul_eq_mul _ r,
        Set.smul_mem_smul_set_iff₀ (by positivity)]
  clear this hb ha hcab hb' hc hc₂ hc₁ c₁ c₂ hy hxy y
  /- Since `ℜ x = 1`, the real and imaginary parts of `x` commute, so `x` is normal. It
  then suffices to show that `ℑ x = 0`. -/
  have hx' : IsStarNormal x := by simp [isStarNormal_iff_commute_realPart_imaginaryPart, ← ha']
  suffices (ℑ x : A) = 0 by rw [← realPart_add_I_smul_imaginaryPart x, ← ha', this]; simp
  let := spectralOrder A
  have := spectralOrderedRing A
  /- Note that `‖1 + (ℑ x) ^ 2‖ = ‖(ℜ x) ^ 2 + (ℑ x) ^ 2‖ = ‖star x * x‖ = ‖x‖ ^ 2 ≤ 1`.
  Therefore, `1 + (ℑ x) ^ 2 ≤ 1`, so `(ℑ x) ^ 2 ≤ 0`. Since `(ℑ x) ^ 2` is clearly nonnegative,
  we conclude that it is zero, and hence so also `ℑ x = 0`, as desired. -/
  rw [← sq_le_one_iff₀ (by positivity), sq, ← CStarRing.norm_star_mul_self,
    star_mul_self_eq_realPart_sq_add_imaginaryPart_sq, ← ha', mul_one, ← sq,
    norm_le_one_iff_of_nonneg _ (add_nonneg zero_le_one (ℑ x).property.sq_nonneg)] at hx
  rw [← norm_eq_zero, ← sq_eq_zero_iff, ← (ℑ x).property.norm_mul_self, ← sq, norm_eq_zero]
  exact le_antisymm (by simpa using hx) (ℑ x).prop.sq_nonneg

lemma unitary_subset_extremePoints_unitClosedBall (A : Type*) [CStarAlgebra A] :
    (unitary A : Set A) ⊆ extremePoints ℝ (closedBall 0 1) := by
  intro u hu
  rw [← map_zero (Unitary.mulLeft ℝ A ⟨u, hu⟩), ← LinearIsometryEquiv.image_closedBall,
    ← image_extremePoints]
  exact ⟨1 , ⟨one_mem_extremePoints_unitClosedBall A, by simp⟩⟩

/-- A C⋆-algebra is unital iff there exists an extreme point of the closed unit ball.

To upgrade a non-unital C⋆-algebra to a unital one, use `IsUnital.toCStarAlgebra`.

This is 1.6.1 from [sakai1971]. -/
theorem CStarAlgebra.isUnital_iff :
    IsUnital A ↔ (extremePoints ℝ (closedBall (0 : A) 1)).Nonempty := by
  rw [nonempty_def]
  refine ⟨fun h ↦ let := h.toCStarAlgebra; ⟨1, one_mem_extremePoints_unitClosedBall A⟩, ?_⟩
  exact fun ⟨x, hx⟩ ↦ ⟨_, fun y ↦
    ⟨left_identity_of_mem_extremePoints hx y, right_identity_of_mem_extremePoints hx y⟩⟩

theorem CStarAlgebra.isNotUnital_iff :
    IsNotUnital A ↔ extremePoints ℝ (closedBall (0 : A) 1) = ∅ := by
  simpa [not_nonempty_iff_eq_empty] using isUnital_iff.not

/-- The star projections in a non-unital C⋆-algebra are exactly the extreme points of
the nonnegative closed unit ball. -/
theorem isStarProjection_iff_mem_extremePoints_setOfPred_nonneg_inter_unitClosedBall
    [PartialOrder A] [StarOrderedRing A] {e : A} :
    IsStarProjection e ↔ e ∈ extremePoints ℝ ({x : A | 0 ≤ x} ∩ closedBall 0 1) := by
  simp only [mem_closedBall_zero_iff, mem_extremePoints_iff_left, mem_inter_iff,
    mem_ofPred_eq, and_imp]
  refine ⟨fun he ↦ ⟨⟨he.nonneg, he.norm_le⟩,
    fun a ha ha1 b hb hb1 ⟨t, s, h0t, h0s, hts, hlin⟩ ↦ ?_⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ?_⟩
  · /- Suppose `e` is a star projection, and `a` and `b` are in the nonnegative closed unit ball
    such that `t • a + s • b = e` where `t` and `s` are positive.
    Then we want to show `a = e`.
    As `t • a + s • b = e`, we have that in the unitization
    `t • (e * (1 - a) * e) + s • (e * (1 - b) * e) = 0`.
    And as `a` and `b` are in the nonnegative closed unit ball, we get `1 - a` and
    `1 - b` are nonnegative (and so are `e * (1 - a) * e` and `e * (1 - b) * e`).
    Then `t • (e * (1 - a) * e) ≤ t • (e * (1 - a) * e) + s • (e * (1 - b) * e) = 0`,
    and so `t • (e * (1 - a) * e) = 0`.
    Note that we also get `0 ≤ t • a ≤ t • a + s • b = e` and so `t • e * a * e = t • a` using
    `IsStarProjection.conjugate_of_nonneg_of_le`.
    And so the result then follows. -/
    have ⟨ha01, hb01⟩ : (a : A⁺¹) ∈ Icc 0 1 ∧ (b : A⁺¹) ∈ Icc 0 1 := by
      grind [inr_mem_Icc_iff_norm_le]
    suffices t • (e * (1 - a : A⁺¹) * e) = 0 by
      rw [← h0t.ne'.isUnit.smul_left_cancel, ← he.conjugate_of_nonneg_of_le
          (smul_nonneg h0t.le ha) ?hae]
      case hae => simpa [hlin] using le_add_of_nonneg_right (a := t • a) (by positivity : 0 ≤ s • b)
      apply inr_injective (R := ℂ) <| Eq.symm ?_
      simpa only [mul_one_sub_mul, he.inr.isIdempotentElem.eq, smul_sub, sub_eq_zero,
        smul_mul_assoc, mul_smul_comm, smul_sub, inr_mul, inr_smul]
    apply le_antisymm ?_ <| smul_nonneg h0t.le <| he.inr.isSelfAdjoint.conjugate_nonneg <| by
      simpa using ha01.2
    calc
      _ ≤ t • (e * (1 - a : A⁺¹) * e) + s • (e * (1 - b) * e) := by
        refine le_add_of_nonneg_right <| smul_nonneg h0s.le ?_
        simpa [mul_one_sub_mul] using he.inr.isSelfAdjoint.conjugate_le_conjugate <|
          norm_le_one_iff_of_nonneg (b : A⁺¹) (by simpa) |>.mp (by simpa [norm_inr])
      _ = e - e * (t • a + s • b) * e := by
        simp only [mul_one_sub_mul, he.inr.isIdempotentElem.eq, smul_sub, mul_add,
          Algebra.mul_smul_comm, add_mul, Algebra.smul_mul_assoc]
        match_scalars <;> grind
      _ = 0 := by simp [← inr_smul, ← inr_add, hlin, ← inr_mul, he.isIdempotentElem.eq]
  · /- Now suppose `e` is an extreme point of the nonnegative closed unit ball.
    So then it is self-adjoint, and so we only need to show `e * e = e`.
    Note that since `0 ≤ e ≤ 1` in the unitization, we also get `0 ≤ e * (2 - e) = 2 • e - e * e`,
    and `0 ≤ star (1 - e) * (1 - e) = 1 - 2 • e - e * e` which means `2 • e - e * e` is in the
    closed unit ball. So `2 • e - e * e` is in the nonnegative closed unit ball.
    Then using the extremity of `e`, we get `e * e = e` since `e * e` is obviously in the
    nonnegative closed unit ball, and `e = 2⁻¹ • e * e + 2⁻¹ • (2 • e - e * e)`. -/
    have : 0 ≤ (2 : ℝ) • e - e * e := by
      have : e * e ≤ e := le_of_inr (R := ℂ) <| by
        simpa using mul_self_le_of_nonneg_of_norm_le_one (h1.inr ℂ) (by simpa [norm_inr])
      simpa [two_smul] using le_add_of_nonneg_of_le h1 this
    refine ⟨h3 _ (Commute.mul_nonneg h1 h1 rfl) ?_ ((2 : ℝ) • e - e * e) this ?_
      ⟨2⁻¹, 2⁻¹, by simp [smul_sub, ← one_div, smul_smul]⟩, h1.isSelfAdjoint⟩
    · grw [norm_mul_le, h2, h2, one_mul]
    · rw [← norm_inr (𝕜 := ℂ), norm_le_one_iff_of_nonneg _ (this.inr ℂ), ← sub_nonneg]
      calc 0 ≤ star (1 - e : A⁺¹) * (1 - e) := star_mul_self_nonneg _
        _ = _ := by simp [LE.le.star_eq, h1, mul_sub, sub_mul, two_smul, sub_sub, add_sub]

@[deprecated (since := "2026-07-09")]
alias isStarProjection_iff_mem_extremePoints_setOf_nonneg_inter_unitClosedBall :=
  isStarProjection_iff_mem_extremePoints_setOfPred_nonneg_inter_unitClosedBall

private theorem isStarProjection_posPart_and_negPart_of_mem_extremePoints
    {e : A} (he : e ∈ extremePoints ℝ ({x | IsSelfAdjoint x} ∩ closedBall 0 1)) :
    IsStarProjection (e⁺ : A) ∧ IsStarProjection (e⁻ : A) := by
  let := spectralOrder A
  let := spectralOrderedRing A
  simp_rw [isStarProjection_iff_mem_extremePoints_setOfPred_nonneg_inter_unitClosedBall]
  simp only [mem_closedBall_zero_iff, mem_extremePoints_iff_left, mem_ofPred_eq,
    mem_inter_iff] at he ⊢
  refine ⟨⟨⟨posPart_nonneg e, ?_⟩, ?_⟩, ⟨⟨negPart_nonneg e, ?_⟩, ?_⟩⟩
  on_goal 2 4 => intro x hx y hy ⟨α, β, hα, hβ, hαβ, h⟩
  on_goal 1 => grw [norm_posPart_le, he.1.2]
  on_goal 2 => grw [norm_negPart_le, he.1.2]
  all_goals have hpn := by simpa [sub_eq_iff_eq_add] using posPart_sub_negPart e he.1.1
  on_goal 1 =>
    have (x) (hx : 0 ≤ x) (hx0 : ‖x‖ ≤ 1) : ‖x - e⁻‖ ≤ 1 := by
      grw [norm_sub_le_max_of_nonneg hx (negPart_nonneg e), norm_negPart_le]; simp [hx0, he]
    have := he.2 _ ⟨hx.1.isSelfAdjoint.sub (negPart_nonneg e).isSelfAdjoint, this x hx.1 hx.2⟩ _
      ⟨hy.1.isSelfAdjoint.sub (negPart_nonneg e).isSelfAdjoint, this y hy.1 hy.2⟩
    refine hpn ▸ sub_eq_iff_eq_add.mp <| this ⟨α, β, hα, hβ, hαβ, ?_⟩
  on_goal 2 =>
    rw [add_comm, ← sub_eq_iff_eq_add] at hpn
    have (x) (hx : 0 ≤ x) (hx0 : ‖x‖ ≤ 1) : ‖e⁺ - x‖ ≤ 1 := by
      grw [norm_sub_le_max_of_nonneg (posPart_nonneg e) hx, norm_posPart_le]; simp [hx0, he]
    have := he.2 _ ⟨(posPart_nonneg e).isSelfAdjoint.sub hx.1.isSelfAdjoint, this x hx.1 hx.2⟩ _
      ⟨(posPart_nonneg e).isSelfAdjoint.sub hy.1.isSelfAdjoint, this y hy.1 hy.2⟩
    rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_comm, hpn] at this
    refine this ⟨α, β, hα, hβ, hαβ, ?_⟩
  all_goals simp [smul_sub, sub_add_sub_comm, ← add_smul, hαβ, sub_eq_iff_eq_add, ← hpn, h]

theorem isStarProjection_posPart_of_mem_extremePoints_isSelfAdjoint_inter_unitClosedBall
    {e : A} (he : e ∈ Set.extremePoints ℝ ({x | IsSelfAdjoint x} ∩ closedBall 0 1)) :
    IsStarProjection (e⁺ : A) := isStarProjection_posPart_and_negPart_of_mem_extremePoints he |>.1

theorem isStarProjection_negPart_of_mem_extremePoints_isSelfAdjoint_inter_unitClosedBall
    {e : A} (he : e ∈ Set.extremePoints ℝ ({x | IsSelfAdjoint x} ∩ closedBall 0 1)) :
    IsStarProjection (e⁻ : A) := isStarProjection_posPart_and_negPart_of_mem_extremePoints he |>.2

/-- The extreme points of the self-adjoint closed unit ball is exactly the set of self-adjoint
unitaries. -/
theorem mem_extremePoints_isSelfAdjoint_inter_unitClosedBall_iff_isSelfAdjoint_and_mem_unitary
    {A : Type*} [CStarAlgebra A] {e : A} :
    e ∈ extremePoints ℝ ({x | IsSelfAdjoint x} ∩ closedBall 0 1) ↔
      IsSelfAdjoint e ∧ e ∈ unitary A := by
  refine ⟨fun he ↦ ⟨he.1.1, ?_⟩, fun he ↦ ?_⟩
  · have h1 := isStarProjection_negPart_of_mem_extremePoints_isSelfAdjoint_inter_unitClosedBall he
    have h2 := isStarProjection_posPart_of_mem_extremePoints_isSelfAdjoint_inter_unitClosedBall he
    simp only [mem_extremePoints_iff_left, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
      at he
    rw [Unitary.mem_iff, he.1.1, and_self, ← posPart_sub_negPart e he.1.1]
    simp only [mul_sub, sub_mul, h2.isIdempotentElem.eq, negPart_mul_posPart, sub_zero,
      posPart_mul_negPart, h1.isIdempotentElem.eq, zero_sub, sub_neg_eq_add]
    rw [eq_comm, ← sub_eq_zero]
    set x := 1 - (e⁺ + e⁻)
    have hx : IsStarProjection x := (h2.add h1 (by simp)).one_sub
    have : e * x = 0 := by
      rw [← posPart_sub_negPart e he.1.1]
      simp [x, mul_add, h1.isIdempotentElem.eq, h2.isIdempotentElem.eq, sub_eq_add_neg, add_mul]
    refine add_eq_left.mp <| he.2 _ ⟨he.1.1.add hx.isSelfAdjoint, ?_⟩ _
      ⟨he.1.1.sub hx.isSelfAdjoint, ?_⟩ ⟨2⁻¹, 2⁻¹, ?_⟩
    · grw [(he.1.1.isStarOrtho_iff_mul_eq_zero hx.isSelfAdjoint).mpr this |>.norm_add, he.1.2,
        hx.norm_le, max_self]
    · grw [(he.1.1.isStarOrtho_iff_mul_eq_zero hx.isSelfAdjoint).mpr this |>.norm_sub, he.1.2,
        hx.norm_le, max_self]
    simp [← one_div, smul_add, smul_sub, ← two_smul ℝ, smul_smul, mul_one_div_cancel]
  · refine inter_extremePoints_subset_extremePoints_of_subset inter_subset_right
      ⟨⟨he.1, ?_⟩, by simpa using unitary_subset_extremePoints_unitClosedBall _ he.2⟩
    nontriviality A
    simp [he, CStarRing.norm_of_mem_unitary]

/-- An alternate statement for
`mem_extremePoints_isSelfAdjoint_inter_unitClosedBall_iff_isSelfAdjoint_and_mem_unitary`. -/
theorem selfAdjoint.mem_extremePoints_unitClosedBall_iff_coe_mem_unitary
    {A : Type*} [CStarAlgebra A] {e : selfAdjoint A} :
    e ∈ extremePoints ℝ (closedBall 0 1) ↔ (e : A) ∈ unitary A := by
  rw [show (e : A) ∈ unitary A ↔ (IsSelfAdjoint (e : A) ∧ (e : A) ∈ unitary A) by simp,
    ← mem_extremePoints_isSelfAdjoint_inter_unitClosedBall_iff_isSelfAdjoint_and_mem_unitary]
  simp [mem_extremePoints, selfAdjoint.mem_iff, ← isSelfAdjoint_iff]
  simp [Subtype.ext_iff, openSegment]
