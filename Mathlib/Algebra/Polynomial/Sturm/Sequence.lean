/-
Copyright (c) 2026 Tomaz Mascarenhas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomaz Mascarenhas, Pedro Saccomani, Sarah Pereira
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.List.SignVariations

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Sturm sequences

This file defines the _Sturm sequence_ (signed remainder sequence) of two polynomials `p` and `q`
over a field: the list `[p, q, -(p % q), …]` in which every entry from the third on is the negated
remainder of the division of the two previous entries, stopping at the last nonzero remainder.
It is the sequence produced by the Euclidean algorithm, up to signs.

For `q = derivative p` this is the sequence of Sturm's theorem, which counts the distinct real
roots of `p` in an interval as the difference of the numbers of sign variations
(`List.signVariations`) of the sequence evaluated at the endpoints. For `q = derivative p * g` it
is the sequence of the Sturm–Tarski theorem, which computes the sum of the signs of `g` at the
roots of `p`. This file only contains the algebraic properties of the sequence, which hold over any
field.

## Main definitions

* `Polynomial.sturmSeq p q`: the Sturm sequence of `p` and `q`, as a list of polynomials.

## Main results

* `Polynomial.sturmSeq_cons`: the unfolding equation
  `sturmSeq p q = p :: sturmSeq q (-p % q)` for `p ≠ 0`.
* `Polynomial.sturmSeq_zero_left`, `Polynomial.sturmSeq_zero_right`,
  `Polynomial.sturmSeq_eq_nil_iff`: the degenerate cases.
* `Polynomial.zero_notMem_sturmSeq`: no entry of a Sturm sequence is the zero polynomial.
* `Polynomial.dvd_of_mem_sturmSeq`: every common divisor of `p` and `q` divides every entry of
  `sturmSeq p q`.
* `Polynomial.sturmSeq_mul_left`: `sturmSeq (r * p) (r * q) = (sturmSeq p q).map (r * ·)` for
  `r ≠ 0`.
* `Polynomial.signVariations_sturmSeq_congr`: the sign variations of the Sturm sequence don't
  change between `x` and `y`, as long as `p` does not vanish on `x`, no entry vanishes at `y`,
  and every entry that does not vanish at `x` has the same sign at `x` and `y`.

## Implementation notes

The definition is by well-founded recursion on the measure
`if p = 0 then 0 else if q = 0 then 1 else 2 + q.natDegree`. At every step the second argument goes
from `q` to `-p % q`, which is either `0` or of smaller degree than `q`; if `q = 0` the next call
is `sturmSeq 0 (-p)`, which is the base case. The two special values of the measure correspond to
these two terminal cases.
Proofs about `sturmSeq` should go through `sturmSeq_cons` and the functional induction principle
`sturmSeq.induct` and never unfold the definition.

## References

* {cite "basu2006"}[S. Basu, R. Pollack, M.-F. Roy, _Algorithms in Real Algebraic Geometry_], §2.2.2
* {cite "li2014"}[W. Li, _The Sturm–Tarski Theorem_, Archive of Formal Proofs]
-/

@[expose] public section

namespace Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The Sturm sequence of `p` and `q`: the list `[p, q, -(p % q), …]` of successive negated
remainders, ending at the last nonzero one. -/
noncomputable def sturmSeq (p q : K[X]) : List K[X] :=
  if p = 0 then
    []
  else
    p :: (sturmSeq q (-p % q))
  termination_by if p = 0 then 0 else if q = 0 then 1 else 2 + natDegree q
  decreasing_by
    have hdeg := fun (h : -p % q ≠ 0) (hq : q ≠ 0) =>
      natDegree_lt_natDegree h (degree_mod_lt (-p) hq)
    grind

/-- The Sturm sequence of `0` and `q` is the empty sequence. -/
@[simp]
lemma sturmSeq_zero_left (q : K[X]) :
    sturmSeq 0 q = [] := by simp [sturmSeq]

/-- If `p` is not `0`, the Sturm sequence of `p` and `q` is `p` followed by the Sturm sequence of
`q` and `-p % q`. -/
lemma sturmSeq_cons {p q : K[X]} (hp : p ≠ 0) :
    sturmSeq p q = p :: sturmSeq q (-p % q) := by
  rw [sturmSeq, ite_eq_right hp]

@[simp]
lemma sturmSeq_eq_nil_iff {p q : K[X]} :
    sturmSeq p q = [] ↔ p = 0 := by
  constructor
  · intro hs
    by_contra hp
    rw [sturmSeq_cons hp] at hs
    exact List.cons_ne_nil _ _ hs
  · rintro rfl
    exact sturmSeq_zero_left q

@[simp]
lemma sturmSeq_zero_right (p : K[X]) :
    sturmSeq p 0 = if p = 0 then [] else [p] := by
  split_ifs with hp
  · exact sturmSeq_eq_nil_iff.mpr hp
  · rw [sturmSeq_cons hp, sturmSeq_zero_left]

lemma mem_sturmSeq_self {p q : K[X]} (hp : p ≠ 0) :
    p ∈ sturmSeq p q := by
  rw [sturmSeq_cons hp]; exact List.mem_cons_self

lemma zero_notMem_sturmSeq (p q : K[X]) : 0 ∉ sturmSeq p q := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    rw [sturmSeq_cons hp]
    simp [Ne.symm hp, ih]

lemma ne_zero_of_mem_sturmSeq {p q s : K[X]} (hs : s ∈ sturmSeq p q) : s ≠ 0 :=
  ne_of_mem_of_not_mem hs (zero_notMem_sturmSeq p q)

/-- The first entry of the Sturm sequence of a nonzero polynomial is the polynomial itself. -/
@[simp]
lemma head?_sturmSeq {p q : K[X]} (hp : p ≠ 0) :
    (sturmSeq p q).head? = some p := by
  rw [sturmSeq_cons hp, List.head?_cons]

/-- Every common divisor of `p` and `q` divides every entry of their Sturm sequence. In
particular this holds for `gcd p q`. -/
lemma dvd_of_mem_sturmSeq {d p q s : K[X]} (hp : d ∣ p) (hq : d ∣ q)
    (hs : s ∈ sturmSeq p q) : d ∣ s := by
  induction p, q using sturmSeq.induct
  next q => simp at hs
  next p q hp0 ih =>
    rw [sturmSeq_cons hp0, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hp
    · exact ih hq ((EuclideanDomain.dvd_mod_iff hq).mpr (dvd_neg.mpr hp)) hs

/-- Multiplying both arguments by a nonzero polynomial multiplies every entry of the Sturm
sequence by it. -/
lemma sturmSeq_mul_left {r : K[X]} (hr : r ≠ 0) (p q : K[X]) :
    sturmSeq (r * p) (r * q) = (sturmSeq p q).map (r * ·) := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    rw [sturmSeq_cons (mul_ne_zero hr hp), sturmSeq_cons hp, List.map_cons, neg_mod,
      mul_mod_mul_left, ← mul_neg, ← neg_mod, ih]

@[simp]
theorem sturmSeq_comp_neg_X (p q : K[X]) :
    sturmSeq (p.comp (-X)) (q.comp (-X)) = (sturmSeq p q).map (·.comp (-X)) := by
  induction p, q using sturmSeq.induct with
  | case1 q => simp
  | case2 p q hp ih =>
    rw [sturmSeq_cons hp, sturmSeq_cons (comp_neg_X_eq_zero_iff.not.mpr hp), List.map_cons, ← ih,
      mod_comp_neg_X, neg_comp]

noncomputable section SignVariations

open List SignType

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The number of sign variations in the Sturm sequence generated by `p` and `q`,
according to `s`. -/
abbrev sturmSignVariations (p q : K[X]) (s : K[X] → SignType) : ℤ :=
  signVariations <| (sturmSeq p q).map s

/-- The sum of the sign of `q(x)` for each `x` that is a root of `p` in `s`. -/
abbrev tarskiQueryOn (p q : K[X]) (s : Set K) [DecidablePred (· ∈ s)] : ℤ :=
  ∑ x ∈ p.roots.toFinset with x ∈ s, (sign (q.eval x) : ℤ)

/-- Auxiliary statement for `signVariations_sturmSeq_congr`, with an extra nonzero entry in front
of the sequence so that it can be proved by induction along the sequence: the extra entry stands
for the previous entry of a longer sequence. -/
private theorem signVariations_cons_sturmSeq_congr {p q : K[X]} {x y : K}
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
theorem signVariations_sturmSeq_congr {p q : K[X]} {x y : K}
    (hpx : p.eval x ≠ 0) (hy : ∀ s ∈ sturmSeq p q, s.eval y ≠ 0)
    (hsign : ∀ s ∈ sturmSeq p q, s.eval x ≠ 0 → sign (s.eval x) = sign (s.eval y)) :
    sturmSignVariations p q (sign ∘ eval x) =
      sturmSignVariations p q (sign ∘ eval y) := by
  have hp : p ≠ 0 := by rintro rfl; simp at hpx
  have hp_mem : p ∈ sturmSeq p q := mem_sturmSeq_self hp
  have hpy : p.eval y ≠ 0 := hy p hp_mem
  have hpxy : sign (p.eval x) = sign (p.eval y) := hsign p hp_mem hpx
  -- use `p` itself as the extra entry
  have key := signVariations_cons_sturmSeq_congr hy hsign hpx hpy hpxy fun h => absurd h hpx
  rw [sturmSeq_cons hp] at key
  simp only [map_cons] at key
  rw [signVariations_cons_cons_of_ne_zero _ hpx hpx,
    signVariations_cons_cons_of_ne_zero _ hpy hpy, ite_eq_left rfl, ite_eq_left rfl, add_zero,
    add_zero, ← map_cons, ← map_cons, ← sturmSeq_cons hp] at key
  -- the sign variations of the signs of a list are those of the list
  rw [sturmSignVariations, sturmSignVariations, ← List.map_map, ← List.map_map,
    signVariations_map_sign, signVariations_map_sign, key]

@[simp]
theorem tarskiQueryOn_comp_neg_X_Ioi (p q : K[X]) (b : K) :
    tarskiQueryOn (p.comp (-X)) (q.comp (-X)) (Set.Ioi (-b)) = tarskiQueryOn p q (Set.Iio b) := by
  rw [tarskiQueryOn, tarskiQueryOn, roots_comp_neg_X]
  refine Finset.sum_nbij' (-·) (-·) ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [neg_lt]

end SignVariations

end Polynomial
