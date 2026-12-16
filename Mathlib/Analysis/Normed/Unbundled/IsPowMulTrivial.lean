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
# Bounded norms and integral extensions

In this file, we prove that power-multiplicative ring norms are bounded on integral elements.

## Main Results

* `IsPowMul.map_le_one_of_isIntegral`: if a power-multiplicative ring norm on an extension `B`
  of `A` is bounded on the image of `A`, then `f` is bounded by `1` on integral elements of `B`.
* `IsPowMul.map_eq_one_of_isIntegral`: if a power-multiplicative ring norm on an
  integral extension `L` of `K` is bounded on the image of `K`, then `f` is trivial.

When `f` is a seminorm, the assumption that `f` is bounded on the image of `A` (resp. `K`) is
equivalent to `A` (resp. `L`) having bounded (resp. trivial) norm.
-/

public section

variable {S F : Type*} [Semiring S] [LinearOrder S] [IsStrictOrderedRing S]
  [Archimedean S] [ExistsAddOfLE S]

section Ring

variable {A B : Type*} [CommRing A] [Ring B] [Algebra A B] [FunLike F B S] [RingSeminormClass F B S]

/-- If a power-multiplicative ring norm on an extension `B` of `A` is bounded
on the image of `A`, then `f` is bounded by `1` on integral elements of `B`. -/
theorem IsPowMul.map_le_one_of_isIntegral {f : F} (hf : IsPowMul f)
    {M : S} (hK : ∀ x, f (algebraMap A B x) ≤ M) {x : B} (hx : IsIntegral A x) : f x ≤ 1 := by
  let S := Algebra.adjoin A {x}
  obtain ⟨s, hs⟩ : S.toSubmodule.FG := hx.fg_adjoin_singleton
  have h n (hn : 1 ≤ n) : f x ^ n ≤ M * ∑ a : s, f a := by
    obtain ⟨c, hc⟩ : ∃ c : s → A, ∑ a : s, c a • a.val = x ^ n := by
      rw [← Submodule.mem_span_finset', hs]
      exact S.pow_mem (Algebra.self_mem_adjoin_singleton A x) n
    grw [← hf x hn, ← hc, Finset.map_sum_le_sum, Finset.mul_sum]
    gcongr
    grw [Algebra.smul_def, map_mul_le_mul, hK]
  contrapose! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M * ∑ a : s, f a) h
  by_cases! hn0 : n = 0
  · exact ⟨1, le_rfl, by grw [pow_one, hn, hn0, pow_zero, h]⟩
  · exact ⟨n, hn0.pos, hn⟩

/-- If `A` is a commutative normed ring with bounded norm, and `f` is a power-multiplicative
algebra norm on an extension `B` of `A`, then `f` is bounded by `1` on integral elements of `B`. -/
@[deprecated IsPowMul.map_le_one_of_isIntegral +typeChanged (since := "2026-12-10")]
theorem AlgebraNorm.le_one_of_norm_le
    {A B : Type*} [SeminormedCommRing A] [Ring B] [Algebra A B] {M : ℝ} (hK : ∀ x : A, ‖x‖ ≤ M)
    (f : AlgebraNorm A B) (hf : IsPowMul f) {x : B} (hx : IsIntegral A x) : f x ≤ 1 := by
  replace hK x : f (algebraMap A B x) ≤ M * f 1 := by
    grw [Algebra.algebraMap_eq_smul_one, map_smul_eq_mul, hK]
  exact hf.map_le_one_of_isIntegral hK hx

set_option linter.deprecated.deprecatedTarget false in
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
  apply_fun f at hpx
  contrapose! hpx with h
  have hxpos : 0 < f x := one_pos.trans h
  have hxpow (n : ℕ) : f (x ^ n) = f x ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_antisymm (by simpa using hR 1) (by simpa [hxpos] using map_mul_le_mul f 1 x)
    · exact hpow x hn
  rw [eval₂_eq_sum_range, hf.apply_sum_eq_of_lt _ (map_neg_eq_map f) (self_mem_range_succ _)]
  · simpa [hp.coeff_natDegree, hxpow] using (pow_pos hxpos p.natDegree).ne'
  · intro j hj hjn
    grw [hp.coeff_natDegree, map_one, one_mul, hxpow, map_mul_le_mul, hR, one_mul, hxpow,
      show j < p.natDegree by grind]

/-- An element that is integral over a ring whose image lies in the closed unit ball of a
non-archimedean absolute value lies in the closed unit ball as well. -/
lemma IsNonarchimedean.apply_le_one_of_isIntegral {A B S : Type*} [CommRing A] [Ring B]
    [Algebra A B] [Semiring S] [LinearOrder S] [IsStrictOrderedRing S]
    {f : AbsoluteValue B S} (hf : IsNonarchimedean f) (hR : ∀ r, f (algebraMap A B r) ≤ 1)
    {x : B} (hx : IsIntegral A x) : f x ≤ 1 := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · simp [Subsingleton.elim x 0]
  · exact hf.apply_le_one_of_isIntegral_of_isPowMul (IsPowMul.ofHom f) hR hx

end IsNonarchimedean

section DivisionRing

variable {K L : Type*} [CommRing K] [DivisionRing L] [Algebra K L] [Algebra.IsIntegral K L]
  [FunLike F L S] [RingNormClass F L S]

/-- If a power-multiplicative ring norm on an integral extension
`L` of `K` is bounded on the image of `K`, then `f` is trivial. -/
theorem IsPowMul.map_eq_one_of_isIntegral {f : F} (hf : IsPowMul f)
    {M : S} (hK : ∀ x, f (algebraMap K L x) ≤ M) {x : L} (hx : x ≠ 0) : f x = 1 := by
  refine le_antisymm (hf.map_le_one_of_isIntegral hK (Algebra.IsIntegral.isIntegral x)) ?_
  grw [← hf.map_one, ← inv_mul_cancel₀ hx, map_mul_le_mul, hf.map_le_one_of_isIntegral hK, one_mul]
  exact Algebra.IsIntegral.isIntegral x⁻¹

/-- If `K` is a commutative normed ring with bounded norm, and `f` is a power-multiplicative
algebra norm on a division ring `L` integral over `K`, then `f` is trivial. -/
@[deprecated IsPowMul.map_eq_one_of_isIntegral +typeChanged (since := "2026-12-10")]
theorem AlgebraNorm.eq_one_of_norm_le {K L : Type*} [SeminormedCommRing K] [DivisionRing L]
    [Algebra K L] [Algebra.IsIntegral K L]
    {M : ℝ} (hK : ∀ x : K, ‖x‖ ≤ M) (f : AlgebraNorm K L) (hf : IsPowMul f)
    {x : L} (hx : x ≠ 0) : f x = 1 := by
  replace hK x : f (algebraMap K L x) ≤ M * f 1 := by
    grw [Algebra.algebraMap_eq_smul_one, map_smul_eq_mul, hK]
  exact hf.map_eq_one_of_isIntegral hK hx

set_option linter.deprecated.deprecatedTarget false in
@[deprecated (since := "2026-11-18")]
alias AlgebraNorm.eq_one_of_norm_le_one := AlgebraNorm.eq_one_of_norm_le

end DivisionRing
