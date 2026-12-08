/-
Copyright (c) 2026 Tomaz Mascarenhas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomaz Mascarenhas, Pedro Saccomani, Sarah Pereira
-/
module

public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Analysis.Polynomial.CauchyIndex
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Data.List.SignVariations

import Mathlib.Basic.Sign.Basic

/-!
# Sturm's theorem and the Sturm–Tarski theorem

Sturm's theorem counts the distinct real roots of a polynomial `p` in an interval `(a, b)`: their
number is the number of sign variations of the Sturm sequence of `p` and `p'` at `a` minus the
number at `b`. The Sturm–Tarski theorem generalises this to the *Tarski query* of a second
polynomial `q`, the sum of the signs of `q` at the roots of `p` in `(a, b)`, using the Sturm
sequence of `p` and `p' * q`.

## Main results

* `Polynomial.signVariations_sturmSeq_sub_eq_cauchyIndex`: the number of sign variations of the
  Sturm sequence of `p` and `q` at `a` minus the number at `b` is the Cauchy index of `q / p` on
  `(a, b)`.
* `Polynomial.sturm_tarski`: the Sturm–Tarski theorem on a bounded interval.
* `Polynomial.sturm`: Sturm's theorem on a bounded interval.

## Implementation notes

Both theorems only require that `p` does not vanish at `a` and `b`. In particular `p` need not be
squarefree, and roots are counted without multiplicity.

The results involving a Cauchy index on an interval are stated over `ℝ`, like the lemmas of
`Mathlib/Analysis/Polynomial/CauchyIndex.lean` they rely on. They should generalise to real closed
fields.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu2006]
* [W. Li, *The Sturm–Tarski Theorem*, Archive of Formal Proofs][li2014]
-/

open List RatFunc Set SignType Topology
open scoped Finset

public noncomputable section

namespace Polynomial

variable {K : Type*} [Field K] [LinearOrder K]

/-! ### Sign variations of a Sturm sequence -/

/-- Auxiliary statement for `signVariations_sturmSeq_congr`, with an extra nonzero entry in front
of the sequence so that it can be proved by induction along the sequence: the extra entry stands
for the previous entry of a longer sequence. -/
private theorem signVariations_cons_sturmSeq_congr [IsStrictOrderedRing K] {p q : K[X]} {x y : K}
    (hy : ∀ s ∈ sturmSeq p q, s.eval y ≠ 0)
    (hsign : ∀ s ∈ sturmSeq p q, s.eval x ≠ 0 → sign (s.eval x) = sign (s.eval y))
    {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (hcc' : sign c = sign c')
    (h0 : p.eval x = 0 → sign (q.eval x) = -sign c) :
    signVariations (c :: (sturmSeq p q).map (eval x)) =
      signVariations (c' :: (sturmSeq p q).map (eval y)) := by
  induction p, q using sturmSeq.induct generalizing c c' with
  | case1 q => simp
  | case2 p q hp ih =>
    rw [sturmSeq_cons hp] at hy hsign ⊢
    have hpy : p.eval y ≠ 0 := hy p mem_cons_self
    have ih' {d d' : K} := ih (fun s hs => hy s (mem_cons_of_mem _ hs))
      (fun s hs => hsign s (mem_cons_of_mem _ hs)) (c := d) (c' := d')
    simp only [map_cons]
    by_cases hpx : p.eval x = 0
    · -- `p` vanishes at `x`, so `c` and `q.eval x` have opposite signs
      have hq : sign (q.eval x) = -sign c := h0 hpx
      have hqx : q.eval x ≠ 0 := by
        rwa [← sign_ne_zero, hq, Ne, SignType.neg_eq_zero_iff, sign_eq_zero_iff]
      have hq0 : q ≠ 0 := by rintro rfl; simp at hqx
      rw [sturmSeq_cons hq0] at hy hsign ih' ⊢
      have hqy : q.eval y ≠ 0 := hy q (mem_cons_of_mem _ mem_cons_self)
      have hqxy : sign (q.eval x) = sign (q.eval y) :=
        hsign q (mem_cons_of_mem _ mem_cons_self) hqx
      -- the induction hypothesis, with `q` itself as the extra entry
      have key := ih' hqx hqy hqxy fun h => absurd h hqx
      simp only [map_cons] at key ⊢
      rw [signVariations_cons_cons_of_ne_zero _ hqx hqx,
        signVariations_cons_cons_of_ne_zero _ hqy hqy, ite_eq_left rfl, ite_eq_left rfl, add_zero,
        add_zero] at key
      -- `c` and `q` differ in sign, and exactly one of the pairs `(c', p)`, `(p, q)` does
      have h1 : (if sign c = sign (q.eval x) then 0 else 1) = 1 := by
        rw [hq, ite_eq_right (SignType.self_eq_neg_iff.not.mpr (sign_ne_zero.mpr hc))]
      have h2 : (if sign c' = sign (p.eval y) then 0 else 1) +
          (if sign (p.eval y) = sign (q.eval y) then 0 else 1) = 1 := by
        rw [← hqxy, hq, hcc']
        have signType_ite_add (s t : SignType) (hs : s ≠ 0) (ht : t ≠ 0) :
            (if s = t then (0 : ℕ) else 1) + (if t = -s then 0 else 1) = 1 := by
          revert hs ht s t; decide
        exact signType_ite_add _ _ (sign_ne_zero.mpr hc') (sign_ne_zero.mpr hpy)
      rw [hpx, signVariations_cons_zero_cons, signVariations_cons_cons_of_ne_zero _ hc hqx,
        signVariations_cons_cons_of_ne_zero _ hc' hpy,
        signVariations_cons_cons_of_ne_zero _ hpy hqy, key, h1, add_assoc, add_comm _ (ite _ _ _),
        h2]
    · -- `p` does not vanish at `x`: compare `c` with `p`, and continue with `p` as extra entry
      rw [signVariations_cons_cons_of_ne_zero _ hc hpx,
        signVariations_cons_cons_of_ne_zero _ hc' hpy, ← hsign p mem_cons_self hpx, ← hcc',
        ih' hpx hpy (hsign p mem_cons_self hpx) fun hqx =>
          by rw [neg_mod, eval_neg, eval_mod_eq_self_of_root hqx, Right.sign_neg]]

/-- Moving from `x` to `y` does not change the number of sign variations of the Sturm sequence
of `p` and `q`, if `p` does not vanish at `x`, no entry vanishes at `y`, and every entry that does
not vanish at `x` has the same sign at `x` and `y`. The other entries may vanish at `x`: their
neighbours then have opposite signs. -/
theorem signVariations_sturmSeq_congr [IsStrictOrderedRing K] {p q : K[X]} {x y : K}
    (hpx : p.eval x ≠ 0) (hy : ∀ s ∈ sturmSeq p q, s.eval y ≠ 0)
    (hsign : ∀ s ∈ sturmSeq p q, s.eval x ≠ 0 → sign (s.eval x) = sign (s.eval y)) :
    signVariations ((sturmSeq p q).map (eval x)) =
      signVariations ((sturmSeq p q).map (eval y)) := by
  have hp : p ≠ 0 := by rintro rfl; simp at hpx
  have hp_mem : p ∈ sturmSeq p q := mem_sturmSeq_self hp
  have hpy : p.eval y ≠ 0 := hy p hp_mem
  have hpxy : sign (p.eval x) = sign (p.eval y) := hsign p hp_mem hpx
  -- use `p` itself as the extra entry
  have key := signVariations_cons_sturmSeq_congr hy hsign hpx hpy hpxy fun h => absurd h hpx
  rw [sturmSeq_cons hp] at key ⊢
  simp only [map_cons] at key ⊢
  rwa [signVariations_cons_cons_of_ne_zero _ hpx hpx,
    signVariations_cons_cons_of_ne_zero _ hpy hpy, ite_eq_left rfl, ite_eq_left rfl, add_zero,
    add_zero] at key

/-- If no entry of the Sturm sequence of `p` and `q` vanishes at `a` or `b`, the difference of
its numbers of sign variations at `a` and `b` is the Cauchy index of `q / p` on `(a, b)`. -/
private theorem signVariations_sturmSeq_sub_eq_cauchyIndex_of_forall_ne_zero {p q : ℝ[X]} {a b : ℝ}
    (hab : a ≤ b) (h : ∀ s ∈ sturmSeq p q, s.eval a ≠ 0 ∧ s.eval b ≠ 0) :
    (signVariations ((sturmSeq p q).map (eval a)) : ℤ) -
        signVariations ((sturmSeq p q).map (eval b)) =
      cauchyIndex (q.toRatFunc / p.toRatFunc) a b := by
  induction p, q using sturmSeq.induct with
  | case1 q => simp
  | case2 p q hp ih =>
    rw [sturmSeq_cons hp] at h ⊢
    obtain ⟨hpa, hpb⟩ := h p mem_cons_self
    have ih' := ih fun s hs => h s (mem_cons_of_mem _ hs)
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    rw [sturmSeq_cons hq] at h ih' ⊢
    obtain ⟨hqa, hqb⟩ := h q (mem_cons_of_mem _ mem_cons_self)
    -- the Cauchy index of `(-p % q) / q` is minus that of `p / q`
    have hmod : cauchyIndex ((-p % q).toRatFunc / q.toRatFunc) a b =
        -cauchyIndex (p.toRatFunc / q.toRatFunc) a b := by
      rw [← cauchyIndex_div_mod, toRatFunc, map_neg, neg_div, cauchyIndex_neg]
      rfl
    have hinv := two_mul_cauchyIndex_div_add_cauchyIndex_div hab hpa hqa hpb hqb
    have hsign {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
        2 * (if sign x = sign y then 0 else 1 : ℤ) = 1 - sign (x * y) := by
      rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy <;>
        simp [sign_mul, sign_neg, sign_pos, hx, hy]
    have ha := hsign hpa hqa
    have hb := hsign hpb hqb
    simp only [map_cons, eval_mul] at ih' hinv ⊢
    rw [signVariations_cons_cons_of_ne_zero _ hpa hqa,
      signVariations_cons_cons_of_ne_zero _ hpb hqb]
    push_cast
    linarith

/-- The number of sign variations of the Sturm sequence of `p` and `q` at `a` minus the number at
`b` is the Cauchy index of `q / p` on `(a, b)`, provided `p` does not vanish at `a` and `b`. -/
theorem signVariations_sturmSeq_sub_eq_cauchyIndex {p q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hpa : p.eval a ≠ 0) (hpb : p.eval b ≠ 0) :
    (signVariations ((sturmSeq p q).map (eval a)) : ℤ) -
        signVariations ((sturmSeq p q).map (eval b)) =
      cauchyIndex (q.toRatFunc / p.toRatFunc) a b := by
  have hp : p ≠ 0 := by rintro rfl; simp at hpa
  -- the product of the sequence has no root near `a` and `b`, hence neither does any entry
  have hprod : (sturmSeq p q).prod ≠ 0 := List.prod_ne_zero (zero_notMem_sturmSeq p q)
  have hroot {s : ℝ[X]} (hs : s ∈ sturmSeq p q) {x : ℝ}
      (hx : (sturmSeq p q).prod.eval x ≠ 0) : s.eval x ≠ 0 := fun h =>
    hx (eval_eq_zero_of_dvd_of_eval_eq_zero (List.dvd_prod hs) h)
  have hne (c : ℝ) : ∀ᶠ x in 𝓝[≠] c, (sturmSeq p q).prod.eval x ≠ 0 :=
    (eventually_eval_ne_zero_codiscrete hprod).filter_mono (nhdsNE_le_codiscrete c)
  -- shrink `(a, b)` to `(a', b')`, with no root of the sequence in `(a, a']` and `[b', b)`
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  obtain ⟨a', haa', hIoc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Filter.inter_mem (Ioo_mem_nhdsGT ham) ((hne a).filter_mono (nhdsGT_le_nhdsNE a)))
  obtain ⟨b', hb'b, hIco⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (Filter.inter_mem (Ioo_mem_nhdsLT hmb) ((hne b).filter_mono (nhdsLT_le_nhdsNE b)))
  have hab' : a' < b' := (hIoc ⟨haa', le_rfl⟩).1.2.trans (hIco ⟨le_rfl, hb'b⟩).1.1
  have ha' (s) (hs : s ∈ sturmSeq p q) : s.eval a' ≠ 0 := hroot hs (hIoc ⟨haa', le_rfl⟩).2
  have hb' (s) (hs : s ∈ sturmSeq p q) : s.eval b' ≠ 0 := hroot hs (hIco ⟨le_rfl, hb'b⟩).2
  -- the sign variations at `a` and `a'` agree, and so do those at `b` and `b'`
  have hVa := signVariations_sturmSeq_congr hpa ha' fun s hs hsa =>
    sign_eval_eq_of_forall_ne_zero fun x hx => by
      rw [uIcc_of_le haa'.le] at hx
      rcases hx.1.eq_or_lt with rfl | hax
      exacts [hsa, hroot hs (hIoc ⟨hax, hx.2⟩).2]
  have hVb := signVariations_sturmSeq_congr hpb hb' fun s hs hsb =>
    sign_eval_eq_of_forall_ne_zero fun x hx => by
      rw [uIcc_of_ge hb'b.le] at hx
      rcases hx.2.eq_or_lt with rfl | hxb
      exacts [hsb, hroot hs (hIco ⟨hx.1, hxb⟩).2]
  -- and so do the Cauchy indices, since the poles of `q / p` are roots of `p`
  have hden {x : ℝ} (hx : p.eval x ≠ 0) : (q.toRatFunc / p.toRatFunc).denom.eval x ≠ 0 := fun h =>
    hx (eval_eq_zero_of_dvd_of_eval_eq_zero (denom_div_dvd q p) h)
  have hp_mem : p ∈ sturmSeq p q := mem_sturmSeq_self hp
  rw [hVa, hVb, cauchyIndex_congr_of_eval_denom_ne_zero (Ioo_subset_Ioo haa'.le hb'b.le)
    (fun x hx => hden (hroot hp_mem (hIoc hx).2)) fun x hx => hden (hroot hp_mem (hIco hx).2)]
  exact signVariations_sturmSeq_sub_eq_cauchyIndex_of_forall_ne_zero hab'.le fun s hs =>
    ⟨ha' s hs, hb' s hs⟩

/-- **Sturm–Tarski theorem**: if `p` does not vanish at `a` and `b`, the sum of the signs of `q`
at the roots of `p` in `(a, b)` is the number of sign variations of the Sturm sequence of `p` and
`p' * q` at `a` minus the number at `b`. -/
theorem sturm_tarski {a b : ℝ} {p q : ℝ[X]} (hab : a < b) (hpa : p.eval a ≠ 0)
    (hpb : p.eval b ≠ 0) :
    ∑ x ∈ p.roots.toFinset with x ∈ Ioo a b, (sign (q.eval x) : ℤ) =
      (signVariations ((sturmSeq p (derivative p * q)).map (eval a)) : ℤ) -
        signVariations ((sturmSeq p (derivative p * q)).map (eval b)) := by
  rw [signVariations_sturmSeq_sub_eq_cauchyIndex hab hpa hpb, sum_sign_eval_eq_cauchyIndex]

/-- **Sturm's theorem**: if `p` does not vanish at `a` and `b`, the number of distinct roots of `p`
in `(a, b)` is the number of sign variations of the Sturm sequence of `p` and `p'` at `a` minus
the number at `b`. -/
theorem sturm {a b : ℝ} {p : ℝ[X]} (hab : a < b) (hpa : p.eval a ≠ 0) (hpb : p.eval b ≠ 0) :
    #{ x ∈ p.roots.toFinset | x ∈ Ioo a b } =
      (signVariations ((sturmSeq p (derivative p)).map (eval a)) : ℤ) -
        signVariations ((sturmSeq p (derivative p)).map (eval b)) := by
  simpa using sturm_tarski (q := 1) hab hpa hpb

end Polynomial
