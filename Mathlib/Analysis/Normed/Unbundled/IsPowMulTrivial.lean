/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs

import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Triviality of power-multiplicative algebra norms

In this file, we prove triviality of power-multiplicative algebra norms over trivially normed rings.

## Main Results

* `AlgebraNorm.le_one_of_norm_le`: if `A` is a commutative normed ring with bounded norm,
  and `f` is a power-multiplicative algebra norm on an extension `B` of `A`, then `f` is bounded
  by `1` on integral elements of `B`.
* `AlgebraNorm.eq_one_of_norm_le`: if `K` is a commutative normed ring with bounded norm,
  and `f` is a power-multiplicative algebra norm on a division ring `L` integral over `K`, then `f`
  is trivial.
-/

public section

section Ring

variable {A B : Type*} [SeminormedCommRing A] [Ring B] [Algebra A B]

/-- If `A` is a commutative normed ring with bounded norm, and `f` is a power-multiplicative
algebra norm on an extension `B` of `A`, then `f` is bounded by `1` on integral elements of `B`. -/
theorem AlgebraNorm.le_one_of_norm_le {M : ℝ} (hK : ∀ x : A, ‖x‖ ≤ M)
    (f : AlgebraNorm A B) (hf : IsPowMul f) {x : B} (hx : IsIntegral A x) : f x ≤ 1 := by
  let S := Algebra.adjoin A {x}
  obtain ⟨s, hs⟩ : S.toSubmodule.FG := hx.fg_adjoin_singleton
  have h n (hn : 1 ≤ n) : f x ^ n ≤ M * ∑ a : s, f a := by
    obtain ⟨c, hc⟩ : ∃ c : s → A, ∑ a : s, c a • a.val = x ^ n := by
      rw [← Submodule.mem_span_finset', hs]
      exact S.pow_mem (Algebra.self_mem_adjoin_singleton A x) n
    grw [← hf x hn, ← hc, Finset.map_sum_le_sum, Finset.mul_sum]
    gcongr
    grw [map_smul_eq_mul, hK]
  contrapose! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M * ∑ a : s, f a) h
  by_cases! hn0 : n = 0
  · exact ⟨1, le_rfl, by grw [pow_one, hn, hn0, pow_zero, h]⟩
  · exact ⟨n, hn0.pos, hn⟩

@[deprecated (since := "2026-11-18")]
alias AlgebraNorm.le_one_of_norm_le_one := AlgebraNorm.le_one_of_norm_le

end Ring

section IsNonarchimedean

open Finset Polynomial in
/-- A nonarchimedean, power-multiplicative ring seminorm bounded by `1` on the base ring is
bounded by `1` on integral elements. -/
lemma IsNonarchimedean.apply_le_one_of_isIntegral_of_isPowMul {A B S F : Type*}
    [CommRing A] [Ring B] [Algebra A B] [Semiring S] [LinearOrder S] [IsStrictOrderedRing S]
    [FunLike F B S] [RingSeminormClass F B S] {f : F} (hf : IsNonarchimedean f)
    (hpow : IsPowMul f) (hR : ∀ r : A, f (algebraMap A B r) ≤ 1)
    {x : B} (hx : IsIntegral A x) : f x ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  by_contra! h
  have hxpos : 0 < f x := one_pos.trans h
  -- The base bound and submultiplicativity give the exponent-zero case.
  have hf_one : f (1 : B) = 1 := by
    refine le_antisymm (by simpa using hR 1) ((mul_le_mul_iff_left₀ hxpos).mp ?_)
    simpa using map_mul_le_mul f (1 : B) x
  have hxpow (n : ℕ) : f (x ^ n) = f x ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [pow_zero] using hf_one
    · exact hpow x hn
  let term (i : ℕ) := algebraMap A B (p.coeff i) * x ^ i
  -- If the leading term determines the value of the sum, then evaluating the monic
  -- polynomial at its root gives `0 = f x ^ p.natDegree`, contradicting positivity.
  suffices f (∑ i ∈ range (p.natDegree + 1), term i) = f (term p.natDegree) by
    refine (pow_pos hxpos p.natDegree).ne ?_
    simpa [term, ← eval₂_eq_sum_range, hpx, hp.coeff_natDegree, hxpow]
  -- Every lower term is bounded by the corresponding power of `f x`, since its
  -- coefficient has value at most `1`. These powers are strictly increasing.
  refine hf.apply_sum_eq_of_lt term (map_neg_eq_map f) (self_mem_range_succ p.natDegree)
    fun j hj hjn ↦ ?_
  simp only [term, hp.coeff_natDegree, map_one, one_mul, hxpow]
  calc f (algebraMap A B (p.coeff j) * x ^ j)
    _ ≤ f (algebraMap A B (p.coeff j)) * f x ^ j := by
      simpa only [hxpow] using map_mul_le_mul f (algebraMap A B (p.coeff j)) (x ^ j)
    _ ≤ f x ^ j := mul_le_of_le_one_left (pow_nonneg hxpos.le _) (hR _)
    _ < f x ^ p.natDegree := pow_lt_pow_right₀ h <| by lia [mem_range.mp hj]

/-- An element that is integral over a ring whose image lies in the closed unit ball of a
non-archimedean absolute value lies in the closed unit ball as well. -/
lemma IsNonarchimedean.apply_le_one_of_isIntegral {A B S : Type*} [CommRing A] [Ring B]
    [Algebra A B] [Semiring S] [LinearOrder S] [IsStrictOrderedRing S]
    {f : AbsoluteValue B S} (hf : IsNonarchimedean f) (hR : ∀ r, f (algebraMap A B r) ≤ 1)
    {x : B} (hx : IsIntegral A x) : f x ≤ 1 := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · simp [Subsingleton.elim x 0]
  let : RingSeminormClass (AbsoluteValue B S) B S := { AbsoluteValue.subadditiveHomClass with
    map_zero v := v.map_zero
    map_neg_eq_map v b := by
      simp only [← sq_eq_sq₀ (v.nonneg (-b)) (v.nonneg b), sq, ← map_mul, neg_mul_neg]
    map_mul_le_mul v a b := (v.map_mul a b).le }
  let : MonoidHomClass (AbsoluteValue B S) B S := { AbsoluteValue.mulHomClass with
    map_one v :=
      v.map_one_of_isLeftRegular (strictMono_mul_left_of_pos (v.pos one_ne_zero)).injective }
  exact hf.apply_le_one_of_isIntegral_of_isPowMul (IsPowMul.ofHom f) hR hx

end IsNonarchimedean

section DivisionRing

variable {K L : Type*} [SeminormedCommRing K] [DivisionRing L] [Algebra K L]
  [Algebra.IsIntegral K L]

/-- If `K` is a commutative normed ring with bounded norm, and `f` is a power-multiplicative
algebra norm on a division ring `L` integral over `K`, then `f` is trivial. -/
theorem AlgebraNorm.eq_one_of_norm_le
    {M : ℝ} (hK : ∀ x : K, ‖x‖ ≤ M) (f : AlgebraNorm K L) (hf : IsPowMul f)
    {x : L} (hx : x ≠ 0) : f x = 1 := by
  refine le_antisymm (f.le_one_of_norm_le hK hf (Algebra.IsIntegral.isIntegral x)) ?_
  grw [one_le_map_one f, ← inv_mul_cancel₀ hx, map_mul_le_mul, f.le_one_of_norm_le hK hf, one_mul]
  exact Algebra.IsIntegral.isIntegral x⁻¹

@[deprecated (since := "2026-11-18")]
alias AlgebraNorm.eq_one_of_norm_le_one := AlgebraNorm.eq_one_of_norm_le

end DivisionRing
