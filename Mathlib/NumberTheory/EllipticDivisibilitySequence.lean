/-
Copyright (c) 2024 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata, Junyan Xu
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.DvdSequence
public import Mathlib.Data.Nat.EvenOddRec
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Elliptic divisibility sequences

This file defines the predicates for a sequence to be an elliptic net or an elliptic divisibility
sequence, as well as the canonical example of a normalised elliptic divisibility sequence.

## Mathematical background

Let `R` be a commutative ring, and let `W` be a sequence of elements in `R` indexed by `ℤ`. The
_elliptic relator_ `ER(p, q, r, s) ∈ R` associated to `W` is given for all `p, q, r, s ∈ ℤ` by
`ER(p, q, r, s) := W(p+q+s)W(p-q)W(r+s)W(r) - W(p+r+s)W(p-r)W(q+s)W(q) + W(q+r+s)W(q-r)W(p+s)W(p)`.
Call `W` an _elliptic net_ if it satisfies the _elliptic relation_ `ER(p, q, r, s) = 0` for all
`p, q, r, s ∈ ℤ`. By a change of variables, `ER` is related to the symmetric relation `ERₐ` (see
`IsEllipticNet.rel_eq` and `IsEllipticNet.atomRel_eq`), where `ERₐ(a, b, c, d) ∈ R` is given for all
`a, b, c, d ∈ ℤ` by `ERₐ(a, b, c, d) := Wₐ(a, b)Wₐ(c, d) - Wₐ(a, c)Wₐ(b, d) + Wₐ(a, d)Wₐ(b, c)`
defined in terms of _elliptic atoms_ `Wₐ(a, b) := W((a + b) / 2)W((a - b) / 2)`.

As a special case, `W` is an _elliptic sequence_ if it satisfies `ER(p, q, r, 0) = 0` for all
`p, q, r ∈ ℤ`. It is a _divisibility sequence_ if it satisfies `W(k) ∣ W(n * k)` for all `k, n ∈ ℤ`,
and an _elliptic divisibility sequence_ (EDS) if it is a divisibility sequence that is elliptic. If
`W` is an EDS, then `x • W` is also an EDS for any `x ∈ R`. It turns out that any EDS `W` can be
normalised such that `W(1) = 1`, in which case it can be characterised completely by

* the _even relations_ `ER(m + 1, m - 1, 1, 0) = 0` for all `m ∈ ℤ`, or in other words that
  `W(2m)W(2) = W(m - 1)²W(m)W(m + 2) - W(m - 2)W(m)W(m + 1)²` for all `m ∈ ℤ`, and
* the _odd relations_ `ER(m + 1, m, 1, 0) = 0` for all `m ∈ ℤ`, or in other words that
  `W(2m + 1) = W(m + 2)W(m)³ - W(m - 1)W(m + 1)³` for all `m ∈ ℤ`,

with initial values `W(0) = 0`, `W(1) = 1`, `W(2) = b`, `W(3) = c`, and `W(4) = d * b` for some
`b, c, d ∈ R`. This will be called the _canonical example of a normalised EDS_ in this file.

An elliptic net `W` is a *Somos-4 sequence*, defined by the relation `ER(n, 2, 1, 0) = 0` for all
`n ∈ ℤ`. By induction, the expression `N(n) / D(n)` is an invariant of `n ∈ ℤ`, where the
*invariant numerator* is `N(n) := W(n)³W(2)² + W(n - 1)²W(n + 2)W(1)² + W(n - 2)W(n + 1)²W(1)²` and
the *invariant denominator* is `D(n) := W(n - 1)W(n)W(n + 1)`. When `W` is the canonical normalised
EDS, by considering `n` modulo `2` and `3`, clearly `N(n)` is divisible by `W(2)` and `D(n)` is
divisible by `W(2)W(3)`. In this context, the *invariant numerator* and the *invariant denominator*
will instead refer to their quotients `N(n) / W(2)` and `D(n) / W(2)W(3)` respectively.

Some examples of EDSs include

* the identity sequence,
* certain terms of Lucas sequences, and
* division polynomials of elliptic curves.

## Main definitions

* `IsEllipticNet.atom`: the elliptic atom `Wₐ(a, b)` indexed by `ℤ`.
* `IsEllipticNet.atomRel`: the elliptic relator `ERₐ(a, b, c, d)` indexed by `ℤ`.
* `IsEllipticNet.rel`: the elliptic relator `ER(p, q, r, s)` indexed by `ℤ`.
* `IsEllipticNet.invariantNum`: the invariant numerator `N(n)` indexed by `ℤ`.
* `IsEllipticNet.invariantDen`: the invariant denominator `D(n)` indexed by `ℤ`.
* `IsEllipticNet`: a sequence indexed by `ℤ` is an elliptic net.
* `IsEllipticSequence`: a sequence indexed by `ℤ` is an elliptic sequence.
* `IsEllipticDvdSequence`: a sequence indexed by `ℤ` is an EDS.
* `preNormEDS'`: the auxiliary sequence for a normalised EDS indexed by `ℕ`.
* `preNormEDS`: the auxiliary sequence for a normalised EDS indexed by `ℤ`.
* `preComplEDS₂`: the auxiliary sequence for the 2-complement sequence indexed by `ℤ`.
* `complEDS₂`: the 2-complement sequence for a normalised EDS indexed by `ℤ`.
* `normEDS`: the canonical example of a normalised EDS indexed by `ℤ`.
* `complEDS'`: the complement sequence for a normalised EDS indexed by `ℕ`.
* `complEDS`: the complement sequence for a normalised EDS indexed by `ℤ`.
* `EllipticSequence.invariantNum`: the invariant numerator for a normalised EDS indexed by `ℤ`.
* `EllipticSequence.invariantDen`: the invariant denominator for a normalised EDS indexed by `ℤ`.

## Main statements

* `IsEllipticNet.invariant_eq`: a sequence satisfying `IsEllipticSequence` has an invariant.
* `IsEllipticDvdSequence.normEDS`: `normEDS` satisfies `IsEllipticDvdSequence`.
* `IsEllipticDvdSequence.eq_smul_normEDS`: a sequence satisfying `IsEllipticDvdSequence` is a
  scalar multiple of `normEDS`.
* `EllipticSequence.invariant_eq`: `normEDS` has an invariant.

## Implementation notes

The elliptic relator is identical to the elliptic net recurrence defined by Stange, except that the
final term in the latter is negated. This unifies the definitions of Stange's elliptic nets and
Ward's elliptic sequences without requiring the sequence to be an odd function.

The normalised EDS `normEDS b c d n` is defined in terms of the auxiliary sequence
`preNormEDS (b ^ 4) c d n`, which are equal when `n` is odd, and which differ by a factor of `b`
when `n` is even. This coincides with the definition in the references since both agree for
`normEDS b c d 2` and for `normEDS b c d 4`, and the correct factors of `b` are removed in
`normEDS b c d (2 * (m + 2) + 1)` and in `normEDS b c d (2 * (m + 3))`.

One reason is to avoid the necessity for ring division by `b` in the inductive definition of
`normEDS b c d (2 * (m + 3))`. The idea is that it can be shown that `normEDS b c d (2 * (m + 3))`
always contains a factor of `b`, so it is possible to remove a factor of `b` _a posteriori_, but
stating this lemma requires first defining `normEDS b c d (2 * (m + 3))`, which requires having this
factor of `b` _a priori_. Another reason is to allow the definition of univariate `n`-division
polynomials of elliptic curves, omitting a factor of the bivariate `2`-division polynomial.

## References

* {cite "stange2011"}[K Stange, _Elliptic Nets and Elliptic Curves_]
* {cite "ward1948"}[M Ward, _Memoir on Elliptic Divisibility Sequences_]
* {cite "xu2026"}[J Xu, _On Elliptic Sequences over Commutative Rings_]

## Tags

elliptic net, elliptic divisibility sequence
-/

@[expose] public section

open scoped nonZeroDivisors

variable {R S : Type*} [CommRing R] [CommRing S] (W : ℤ → R) {F : Type*} [FunLike F R S]
  [RingHomClass F R S] (f : F)

namespace IsEllipticNet

/-- The elliptic atom `Wₐ(a, b)` that defines an elliptic net. Note that this is defined in terms of
truncated integer division, and hence should only be used when `a` and `b` have the same parity. -/
def atom (a b : ℤ) : R :=
  W ((a + b).tdiv 2) * W ((a - b).tdiv 2)

@[simp]
lemma atom_same (a : ℤ) : atom W a a = W a * W 0 := by
  rw [atom, ← two_mul, Int.mul_tdiv_cancel_left _ two_ne_zero, sub_self, Int.zero_tdiv]

variable {W} in
@[simp]
lemma neg_atom (neg : W.Odd) (a b : ℤ) : -atom W a b = atom W b a := by
  rw [atom, atom, add_comm, ← neg_sub a, Int.neg_tdiv, neg, mul_neg]

variable {W} in
lemma atom_mul_atom (neg : W.Odd) (a b c d : ℤ) :
    atom W a b * atom W c d = atom W b a * atom W d c := by
  rw [← neg_atom neg a b, ← neg_atom neg c d, neg_mul_neg]

variable {W} in
@[simp]
lemma atom_neg_left (neg : W.Odd) (a b : ℤ) : atom W (-a) b = atom W a b := by
  rw [atom, atom, neg_add_eq_sub, ← neg_sub a, ← neg_add', Int.neg_tdiv, neg, Int.neg_tdiv, neg,
    neg_mul_neg, mul_comm]

@[simp]
lemma atom_neg_right (a b : ℤ) : atom W a (-b) = atom W a b := by
  simp_rw [atom, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]

variable {W} in
@[simp]
lemma atom_abs_left (neg : W.Odd) (a b : ℤ) : atom W |a| b = atom W a b := by
  rcases abs_choice a with h | h <;> simp only [h, atom_neg_left neg]

@[simp]
lemma atom_abs_right (a b : ℤ) : atom W a |b| = atom W a b := by
  rcases abs_choice b with h | h <;> simp only [h, atom_neg_right]

lemma atom_even (a b : ℤ) : atom W (2 * a) (2 * b) = W (a + b) * W (a - b) := by
  simp_rw [atom, ← mul_add, ← mul_sub, Int.mul_tdiv_cancel_left _ two_ne_zero]

lemma atom_odd (a b : ℤ) : atom W (2 * a + 1) (2 * b + 1) = W (a + b + 1) * W (a - b) := by
  simp_rw [atom, add_add_add_comm _ (1 : ℤ), ← two_mul, ← mul_add, add_sub_add_comm, sub_self,
    add_zero, ← mul_sub, Int.mul_tdiv_cancel_left _ two_ne_zero]

lemma map_atom (a b : ℤ) : f (atom W a b) = atom (f ∘ W) a b := by
  simp_rw [atom, map_mul, Function.comp]

/-- The elliptic relator `ERₐ(a, b, c, d)` obtained by a change of variables in `ER(p, q, r, s)`
(see `IsEllipticNet.rel_eq` and `IsEllipticNet.atomRel_eq`). Note that this is defined in terms of
elliptic atoms, and hence should only be used when `a`, `b`, `c`, and `d` have the same parity. -/
def atomRel (a b c d : ℤ) : R :=
  atom W a b * atom W c d - atom W a c * atom W b d + atom W a d * atom W b c

@[simp]
lemma atomRel_same₁₂ (a b c : ℤ) : atomRel W a a b c = W a * W 0 * atom W b c := by
  grind only [atomRel, atom_same]

variable {W} in
@[simp]
lemma atomRel_same₁₃ (neg : W.Odd) (a b c : ℤ) : atomRel W a b a c = W a * W 0 * atom W c b := by
  grind only [atomRel, atom_same, neg_atom]

variable {W} in
@[simp]
lemma atomRel_same₁₄ (neg : W.Odd) (a b c : ℤ) : atomRel W a b c a = W a * W 0 * atom W b c := by
  grind only [atomRel, atom_same, neg_atom]

@[simp]
lemma atomRel_same₂₃ (a b c : ℤ) : atomRel W a b b c = W b * W 0 * atom W a c := by
  grind only [atomRel, atom_same, neg_atom]

variable {W} in
@[simp]
lemma atomRel_same₂₄ (neg : W.Odd) (a b c : ℤ) : atomRel W a b c b = W b * W 0 * atom W c a := by
  grind only [atomRel, atom_same, neg_atom]

@[simp]
lemma atomRel_same₃₄ (a b c : ℤ) : atomRel W a b c c = W c * W 0 * atom W a b := by
  grind only [atomRel, atom_same]

variable {W} in
lemma neg_atomRel₁₂ (neg : W.Odd) (a b c d : ℤ) : -atomRel W a b c d = atomRel W b a c d := by
  grind only [atomRel, neg_atom]

variable {W} in
lemma neg_atomRel₂₃ (neg : W.Odd) (a b c d : ℤ) : -atomRel W a b c d = atomRel W a c b d := by
  grind only [atomRel, neg_atom]

variable {W} in
lemma neg_atomRel₃₄ (neg : W.Odd) (a b c d : ℤ) : -atomRel W a b c d = atomRel W a b d c := by
  grind only [atomRel, neg_atom]

variable {W} in
@[simp]
lemma atomRel_neg₁ (neg : W.Odd) (a b c d : ℤ) : atomRel W (-a) b c d = atomRel W a b c d := by
  simp_rw [atomRel, atom_neg_left neg]

variable {W} in
@[simp]
lemma atomRel_neg₂ (neg : W.Odd) (a b c d : ℤ) : atomRel W a (-b) c d = atomRel W a b c d := by
  simp_rw [atomRel, atom_neg_left neg, atom_neg_right]

variable {W} in
@[simp]
lemma atomRel_neg₃ (neg : W.Odd) (a b c d : ℤ) : atomRel W a b (-c) d = atomRel W a b c d := by
  simp_rw [atomRel, atom_neg_left neg, atom_neg_right]

@[simp]
lemma atomRel_neg₄ (a b c d : ℤ) : atomRel W a b c (-d) = atomRel W a b c d := by
  simp_rw [atomRel, atom_neg_right]

variable {W} in
lemma atomRel_neg (neg : W.Odd) (a b c d : ℤ) :
    atomRel W (-a) (-b) (-c) (-d) = atomRel W a b c d := by
  rw [atomRel_neg₁ neg, atomRel_neg₂ neg, atomRel_neg₃ neg, atomRel_neg₄]

variable {W} in
@[simp]
lemma atomRel_abs₁ (neg : W.Odd) (a b c d : ℤ) : atomRel W |a| b c d = atomRel W a b c d := by
  simp_rw [atomRel, atom_abs_left neg]

variable {W} in
@[simp]
lemma atomRel_abs₂ (neg : W.Odd) (a b c d : ℤ) : atomRel W a |b| c d = atomRel W a b c d := by
  simp_rw [atomRel, atom_abs_left neg, atom_abs_right]

variable {W} in
@[simp]
lemma atomRel_abs₃ (neg : W.Odd) (a b c d : ℤ) : atomRel W a b |c| d = atomRel W a b c d := by
  simp_rw [atomRel, atom_abs_left neg, atom_abs_right]

@[simp]
lemma atomRel_abs₄ (a b c d : ℤ) : atomRel W a b c |d| = atomRel W a b c d := by
  simp_rw [atomRel, atom_abs_right]

variable {W} in
lemma atomRel_abs (neg : W.Odd) (a b c d : ℤ) : atomRel W |a| |b| |c| |d| = atomRel W a b c d := by
  rw [atomRel_abs₁ neg, atomRel_abs₂ neg, atomRel_abs₃ neg, atomRel_abs₄]

lemma atomRel_avg_sub {a b c d : ℤ} (parity : [a, b, c, d].Pairwise (· % 2 = · % 2)) :
    atomRel W ((a + b + c + d) / 2 - d) ((a + b + c + d) / 2 - c) ((a + b + c + d) / 2 - b)
      ((a + b + c + d) / 2 - a) = atomRel W a b c d := by
  simp_rw [add_assoc <| a + b, atomRel, atom, sub_add_sub_comm, ← two_mul]
  repeat rw [Int.mul_ediv_cancel'] <;> grind

/-- The even elliptic relator `ERₐ(2 * m + 2, 2 * m - 2, 2, 0)` for all `m ∈ ℤ`. -/
lemma atomRel_even (m : ℤ) : atomRel W (2 * m + 2) (2 * m - 2) 2 0 = W (2 * m) * W 2 * W 1 ^ 2 -
    W (m - 1) ^ 2 * W m * W (m + 2) + W (m - 2) * W m * W (m + 1) ^ 2 := by
  grind only [atomRel, atom]

/-- The odd elliptic relator `ERₐ(2 * m + 2, 2 * m, 2, 0)` for all `m ∈ ℤ`. -/
lemma atomRel_odd (m : ℤ) : atomRel W (2 * m + 2) (2 * m) 2 0 =
    W (2 * m + 1) * W 1 ^ 3 - W (m + 2) * W m ^ 3 + W (m - 1) * W (m + 1) ^ 3 := by
  grind only [atomRel, atom]

lemma atom_mul_atomRel (a b c d e f : ℤ) {u v w x y z : R} (h : u + v + w + x + y + z = 0) :
    (u + v) * atom W a b * atomRel W c d e f - (u + w) * atom W a c * atomRel W b d e f +
    (u + x) * atom W a d * atomRel W b c e f - (u + y) * atom W a e * atomRel W b c d f +
    (u + z) * atom W a f * atomRel W b c d e + (v + w) * atom W b c * atomRel W a d e f -
    (v + x) * atom W b d * atomRel W a c e f + (v + y) * atom W b e * atomRel W a c d f -
    (v + z) * atom W b f * atomRel W a c d e + (w + x) * atom W c d * atomRel W a b e f -
    (w + y) * atom W c e * atomRel W a b d f + (w + z) * atom W c f * atomRel W a b d e +
    (x + y) * atom W d e * atomRel W a b c f - (x + z) * atom W d f * atomRel W a b c e +
    (y + z) * atom W e f * atomRel W a b c d = 0 := by
  simp only [atomRel]
  grind only

variable {W} in
lemma atomRel_perm (odd : W.Odd) (σ : Equiv.Perm <| Fin 4) (a b c d : ℤ) :
    σ.sign • atomRel W (![a, b, c, d] <| σ 0) (![a, b, c, d] <| σ 1) (![a, b, c, d] <| σ 2)
      (![a, b, c, d] <| σ 3) = atomRel W a b c d := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ x y _ _ => fin_cases x <;> fin_cases y <;> simp [Equiv.swap_apply_def] <;>
      grind only [neg_atomRel₁₂, neg_atomRel₂₃, neg_atomRel₃₄, smul_neg]

variable {W} in
lemma atomRel_of_even_odd (neg : W.Odd) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (even : ∀ m : ℤ, atomRel W (2 * m + 2) (2 * m - 2) 2 0 = 0)
    (odd : ∀ m : ℤ, atomRel W (2 * m + 2) (2 * m) 2 0 = 0) {a b c d : ℤ}
    (parity : [a, b, c, d].Pairwise (· % 2 = · % 2)) : atomRel W a b c d = 0 := by
  wlog _ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d generalizing a b c d with h
  · exact atomRel_abs neg .. ▸ h (parity.map _ <| by grind) <| by simp
  wlog _ : d ≤ c ∧ c ≤ b ∧ b ≤ a generalizing a b c d with h
  · rw [← atomRel_perm neg (Tuple.sortDesc ![a, b, c, d]) a b c d, smul_eq_zero_iff_eq]
    refine h (parity.perm (Equiv.Perm.ofFn_comp_perm _ ![a, b, c, d]).symm .symm) ?_ ?_
    · split_ands <;> apply (fun i ↦ by fin_cases i <;> simp <;> omega : 0 ≤ ![a, b, c, d])
    · split_ands <;> exact Tuple.antitone_sortDesc _ <| by decide
  wlog _ : d < c ∧ c < b ∧ b < a
  · rcases (by omega : a = b ∨ b = c ∨ c = d) with rfl | rfl | rfl <;>
      simp [pow_mem two 3 |>.right (W 0) <| by grind only [atomRel_same₂₃, atom, odd 1]]
  replace parity : a % 2 = b % 2 ∧ b % 2 = c % 2 ∧ c % 2 = d % 2 := by grind
  induction hn : 4 * a + b + c + d using @Int.strongRec 0 generalizing a b c d with
  | lt => omega
  | ge _ _ ih =>
    replace ih (a b c d : ℤ) := (@ih (4 * a + b + c + d) · a b c d)
    wlog _ : c = a % 2 + 2
    · have ha : atom W (a % 2 + 2) (a % 2) ∈ R⁰ := by grind only [atom, mul_mem]
      exact ha.left _ <| by grind (genLocal := 0) [atom_same, atomRel_same₃₄,
        atomRel.eq_def W a b c, @atom_mul_atomRel R _ W a b c (max d <| a % 2 + 2)
          (min d <| a % 2 + 2) (a % 2) 0 0 0 (-1) 0 1 <| by norm_num1, = (ih)]
    wlog _ : a = b + 2
    · grind (genLocal := 0) [=_ atomRel_neg₄, @atomRel_avg_sub R _ W a b c d <| by grind, = (ih)]
    grind [odd (b / 2), atomRel_neg₄ W a b c d, atomRel_avg_sub W (by simp) |>.trans (even (a / 2))]

lemma map_atomRel (a b c d : ℤ) : f (atomRel W a b c d) = atomRel (f ∘ W) a b c d := by
  simp_rw [atomRel, map_add, map_sub, map_mul, map_atom]

/-- The elliptic relator `ER(p, q, r, s)` that defines an elliptic net. -/
def rel (p q r s : ℤ) : R :=
  W (p + q + s) * W (p - q) * W (r + s) * W r - W (p + r + s) * W (p - r) * W (q + s) * W q +
    W (q + r + s) * W (q - r) * W (p + s) * W p

lemma rel_eq (p q r s : ℤ) : rel W p q r s = atomRel W (2 * p + s) (2 * q + s) (2 * r + s) s := by
  simp_rw [rel, atomRel, atom, add_add_add_comm _ s, add_assoc _ s, ← two_mul, ← mul_add,
    add_sub_add_comm, add_sub_assoc, sub_self, add_zero, ← mul_sub,
    Int.mul_tdiv_cancel_left _ two_ne_zero, mul_comm <| _ * W p, mul_assoc]

lemma atomRel_two_mul (a b c d : ℤ) :
    atomRel W (2 * a) (2 * b) (2 * c) (2 * d) = rel W (a - d) (b - d) (c - d) (2 * d) := by
  simp_rw [rel_eq, mul_sub, sub_add_cancel]

lemma atomRel_eq {a b c d : ℤ} (parity : [a, b, c, d].Pairwise (· % 2 = · % 2)) :
    atomRel W a b c d = rel W ((a - d) / 2) ((b - d) / 2) ((c - d) / 2) d := by
  grind [rel_eq]

variable {W} in
@[simp]
lemma rel_neg (neg : W.Odd) (p q r s : ℤ) : rel W (-p) (-q) (-r) (-s) = rel W p q r s := by
  simp_rw [rel_eq, mul_neg, ← neg_add, atomRel_neg neg]

/-- The even elliptic relator `ER(m + 1, m - 1, 1, 0)` for all `m ∈ ℤ`. -/
lemma rel_even (m : ℤ) : rel W (m + 1) (m - 1) 1 0 = W (2 * m) * W 2 * W 1 ^ 2 -
    W (m - 1) ^ 2 * W m * W (m + 2) + W (m - 2) * W m * W (m + 1) ^ 2 := by
  grind only [rel]

/-- The odd elliptic relator `ER(m + 1, m, 1, 0)` for all `m ∈ ℤ`. -/
lemma rel_odd (m : ℤ) : rel W (m + 1) m 1 0 =
    W (2 * m + 1) * W 1 ^ 3 - W (m + 2) * W m ^ 3 + W (m - 1) * W (m + 1) ^ 3 := by
  grind only [rel]

lemma map_rel (p q r s : ℤ) : f (rel W p q r s) = rel (f ∘ W) p q r s := by
  simp_rw [rel, map_add, map_sub, map_mul, Function.comp]

/-- The invariant numerator `N(n)` of an elliptic net. -/
def invariantNum (n : ℤ) : R :=
  W n ^ 3 * W 2 ^ 2 + W (n - 1) ^ 2 * W (n + 2) * W 1 ^ 2 + W (n - 2) * W (n + 1) ^ 2 * W 1 ^ 2

variable {W} in
@[simp]
lemma invariantNum_neg (neg : W.Odd) (n : ℤ) : invariantNum W (-n) = -invariantNum W n := by
  grind only [invariantNum, Function.Odd]

lemma map_invariantNum (n : ℤ) : f (invariantNum W n) = invariantNum (f ∘ W) n := by
  simp [invariantNum]

/-- The invariant denominator `D(n)` of an elliptic net. -/
def invariantDen (n : ℤ) : R :=
  W (n - 1) * W n * W (n + 1)

variable {W} in
@[simp]
lemma invariantDen_neg (neg : W.Odd) (n : ℤ) : invariantDen W (-n) = -invariantDen W n := by
  grind only [invariantDen, Function.Odd]

lemma map_invariantDen (n : ℤ) : f (invariantDen W n) = invariantDen (f ∘ W) n := by
  simp [invariantDen]

end IsEllipticNet

/-- The proposition that a sequence indexed by `ℤ` is an elliptic net. -/
def IsEllipticNet : Prop :=
  ∀ p q r s : ℤ, IsEllipticNet.rel W p q r s = 0

/-- The proposition that a sequence indexed by `ℤ` is an elliptic sequence. -/
def IsEllipticSequence : Prop :=
  ∀ p q r : ℤ, IsEllipticNet.rel W p q r 0 = 0

@[deprecated (since := "2026-07-01")] alias IsEllSequence := IsEllipticSequence

/-- The proposition that a sequence indexed by `ℤ` is an EDS. -/
def IsEllipticDvdSequence : Prop :=
  IsEllipticSequence W ∧ IsDvdSequence W

@[deprecated (since := "2026-06-30")] alias IsEllDivSequence := IsEllipticDvdSequence

namespace IsEllipticNet

variable {W}

lemma isEllipticSequence (h : IsEllipticNet W) : IsEllipticSequence W :=
  (h · · · 0)

protected lemma id : IsEllipticNet (id : ℤ → ℤ) :=
  fun _ _ _ _ ↦ by simp_rw [rel, id_eq]; ring1

protected lemma smul (h : IsEllipticNet W) (x : R) : IsEllipticNet <| x • W :=
  fun p q r s ↦ by grind [rel, h p q r s, Pi.smul_apply, smul_eq_mul]

protected lemma comp (h : IsEllipticNet W) (f : F) : IsEllipticNet <| f ∘ W :=
  fun _ _ _ _ ↦ by rw [← map_rel, h, map_zero]

/-- If a sequence satisfies the even and odd elliptic relations, then it is an elliptic net. -/
theorem of_even_odd (neg : W.Odd) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (even : ∀ m : ℤ, rel W (m + 1) (m - 1) 1 0 = 0) (odd : ∀ m : ℤ, rel W (m + 1) m 1 0 = 0) :
    IsEllipticNet W := fun _ _ _ _ ↦ by
  simp_rw [rel_eq] at *
  apply atomRel_of_even_odd <;> grind

lemma invariant_eq (h : IsEllipticNet W) (m n : ℤ) :
    invariantNum W m * invariantDen W n = invariantDen W m * invariantNum W n := by
  simp_rw [invariantNum, invariantDen]
  grind (ringSteps := 1000000) only [rel, h n m 1 0, h n m 1 1, h (n - 1) (m - 1) 1 1,
    h (m + 1) m (m - 1) (n - m)]

end IsEllipticNet

namespace IsEllipticSequence

open IsEllipticNet

variable {W}

protected lemma id : IsEllipticSequence (id : ℤ → ℤ) :=
  IsEllipticNet.id.isEllipticSequence

protected lemma smul (h : IsEllipticSequence W) (x : R) : IsEllipticSequence <| x • W :=
  fun p q r ↦ by grind [rel, h p q r, Pi.smul_apply, smul_eq_mul]

protected lemma comp (h : IsEllipticSequence W) (f : F) : IsEllipticSequence <| f ∘ W :=
  fun _ _ _ ↦ by rw [← IsEllipticNet.map_rel, h, map_zero]

protected lemma zero (h : IsEllipticSequence W) (two : W 2 ∈ R⁰) : W 0 = 0 :=
  pow_mem two 3 |>.right _ <| by grind only [rel, h 1 1 2]

/-- An elliptic sequence is an odd function. -/
protected lemma neg (h : IsEllipticSequence W) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰) : W.Odd := by
  refine fun n ↦ eq_neg_of_add_eq_zero_left ?_
  rcases n.even_or_odd' with ⟨m, rfl | rfl⟩ <;> apply pow_mem (mul_mem one two) 3 |>.right <;>
  grind only [rel, h (1 - m) (1 + m) 2, h (1 + m) (1 - m) 2, h (-m) (m + 1) 1, h (1 + m) (-m) 1]

lemma isEllipticNet (h : IsEllipticSequence W) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰) :
    IsEllipticNet W :=
  of_even_odd (h.neg one two) one two (fun _ ↦ h ..) (fun _ ↦ h ..)

/-- If a sequence satisfies the even and odd elliptic relations, then it is an elliptic sequence. -/
theorem of_even_odd (neg : W.Odd) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (even : ∀ m : ℤ, rel W (m + 1) (m - 1) 1 0 = 0) (odd : ∀ m : ℤ, rel W (m + 1) m 1 0 = 0) :
    IsEllipticSequence W :=
  IsEllipticNet.of_even_odd neg one two even odd |>.isEllipticSequence

end IsEllipticSequence

@[deprecated (since := "2026-07-01")] alias isEllSequence_id := IsEllipticSequence.id
@[deprecated (since := "2026-07-01")] alias IsEllSequence.smul := IsEllipticSequence.smul

namespace IsEllipticDvdSequence

variable {W}

/-- The identity sequence is an EDS. -/
protected theorem id : IsEllipticDvdSequence (id : ℤ → ℤ) :=
  ⟨IsEllipticSequence.id, .id ℤ⟩

protected lemma smul (h : IsEllipticDvdSequence W) (x : R) : IsEllipticDvdSequence <| x • W :=
  ⟨h.left.smul x, h.right.smul x⟩

protected lemma comp (h : IsEllipticDvdSequence W) (f : F) : IsEllipticDvdSequence <| f ∘ W :=
  ⟨h.left.comp f, h.right.comp fun _ _ ↦ map_dvd _⟩

end IsEllipticDvdSequence

@[deprecated (since := "2026-06-30")] alias isEllDivSequence_id := IsEllipticDvdSequence.id
@[deprecated (since := "2026-06-30")] alias IsEllDivSequence.smul := IsEllipticDvdSequence.smul

variable (b c d : R)

section PreNormEDS

/-- The auxiliary sequence for a normalised EDS `W : ℕ → R`, with initial values
`W(0) = 0`, `W(1) = 1`, `W(2) = 1`, `W(3) = c`, and `W(4) = d` and extra parameter `b`. -/
def preNormEDS' : ℕ → R
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => c
  | 4 => d
  | (n + 5) => let m := n / 2
    if hn : Even n then
      preNormEDS' (m + 4) * preNormEDS' (m + 2) ^ 3 * (if Even m then b else 1) -
        preNormEDS' (m + 1) * preNormEDS' (m + 3) ^ 3 * (if Even m then 1 else b)
    else
      have : m + 5 < n + 5 := by grind
      preNormEDS' (m + 2) ^ 2 * preNormEDS' (m + 3) * preNormEDS' (m + 5) -
        preNormEDS' (m + 1) * preNormEDS' (m + 3) * preNormEDS' (m + 4) ^ 2

@[simp]
lemma preNormEDS'_zero : preNormEDS' b c d 0 = 0 := by
  rw [preNormEDS']

@[simp]
lemma preNormEDS'_one : preNormEDS' b c d 1 = 1 := by
  rw [preNormEDS']

@[simp]
lemma preNormEDS'_two : preNormEDS' b c d 2 = 1 := by
  rw [preNormEDS']

@[simp]
lemma preNormEDS'_three : preNormEDS' b c d 3 = c := by
  rw [preNormEDS']

@[simp]
lemma preNormEDS'_four : preNormEDS' b c d 4 = d := by
  rw [preNormEDS']

lemma preNormEDS'_even (m : ℕ) : preNormEDS' b c d (2 * (m + 3)) =
    preNormEDS' b c d (m + 2) ^ 2 * preNormEDS' b c d (m + 3) * preNormEDS' b c d (m + 5) -
      preNormEDS' b c d (m + 1) * preNormEDS' b c d (m + 3) * preNormEDS' b c d (m + 4) ^ 2 := by
  rw [show 2 * (m + 3) = 2 * m + 1 + 5 by rfl, preNormEDS',
    dite_eq_right m.not_even_two_mul_add_one]
  simp [Nat.mul_add_div two_pos]

lemma preNormEDS'_odd (m : ℕ) : preNormEDS' b c d (2 * (m + 2) + 1) =
    preNormEDS' b c d (m + 4) * preNormEDS' b c d (m + 2) ^ 3 * (if Even m then b else 1) -
      preNormEDS' b c d (m + 1) * preNormEDS' b c d (m + 3) ^ 3 * (if Even m then 1 else b) := by
  rw [show 2 * (m + 2) + 1 = 2 * m + 5 by rfl, preNormEDS', dite_eq_left <| even_two_mul m,
    m.mul_div_cancel_left two_pos]

/--
The auxiliary sequence for a normalised EDS `W : ℤ → R`, with initial values `W(0) = 0`, `W(1) = 1`,
`W(2) = 1`, `W(3) = c`, and `W(4) = d` and extra parameter `b`.

This extends `preNormEDS'` by defining its values at negative integers.
-/
def preNormEDS (n : ℤ) : R :=
  n.sign * preNormEDS' b c d n.natAbs

@[simp]
lemma preNormEDS_ofNat (n : ℕ) : preNormEDS b c d n = preNormEDS' b c d n := by
  by_cases hn : n = 0
  · simp [hn, preNormEDS]
  · simp [preNormEDS, Int.sign_natCast_of_ne_zero hn]

@[simp]
lemma preNormEDS_zero : preNormEDS b c d 0 = 0 := by
  simp [preNormEDS]

@[simp]
lemma preNormEDS_one : preNormEDS b c d 1 = 1 := by
  simp [preNormEDS]

@[simp]
lemma preNormEDS_two : preNormEDS b c d 2 = 1 := by
  simp [preNormEDS, Int.sign_eq_one_of_pos]

@[simp]
lemma preNormEDS_three : preNormEDS b c d 3 = c := by
  simp [preNormEDS, Int.sign_eq_one_of_pos]

@[simp]
lemma preNormEDS_four : preNormEDS b c d 4 = d := by
  simp [preNormEDS, Int.sign_eq_one_of_pos]

@[simp]
lemma preNormEDS_neg (n : ℤ) : preNormEDS b c d (-n) = -preNormEDS b c d n := by
  simp [preNormEDS]

lemma preNormEDS_even (m : ℤ) : preNormEDS b c d (2 * m) =
    preNormEDS b c d (m - 1) ^ 2 * preNormEDS b c d m * preNormEDS b c d (m + 2) -
      preNormEDS b c d (m - 2) * preNormEDS b c d m * preNormEDS b c d (m + 1) ^ 2 := by
  induction m using Int.negInduction with
  | nat m =>
    rcases m with _ | _ | _ | m
    on_goal 1 2 3 => simp
    simp_rw [Nat.cast_succ, Int.add_sub_cancel, show (m : ℤ) + 1 + 1 + 1 = m + 1 + 2 by rfl,
      Int.add_sub_cancel]
    norm_cast
    simpa only [preNormEDS_ofNat] using preNormEDS'_even ..
  | neg ih m =>
    simp_rw [mul_neg, ← sub_neg_eq_add, ← neg_sub', ← neg_add', preNormEDS_neg, ih]
    ring1

lemma preNormEDS_odd (m : ℤ) : preNormEDS b c d (2 * m + 1) =
    preNormEDS b c d (m + 2) * preNormEDS b c d m ^ 3 * (if Even m then b else 1) -
      preNormEDS b c d (m - 1) * preNormEDS b c d (m + 1) ^ 3 * (if Even m then 1 else b) := by
  induction m using Int.negInduction with
  | nat m =>
    rcases m with _ | _ | _
    on_goal 1 2 => simp
    simp_rw [Nat.cast_succ, Int.add_sub_cancel, Int.even_add_one, not_not, Int.even_natCast]
    norm_cast
    simpa only [preNormEDS_ofNat] using preNormEDS'_odd ..
  | neg ih m =>
    rcases m with _ | m
    · simp
    simp_rw [Nat.cast_succ, show 2 * -(m + 1 : ℤ) + 1 = -(2 * m + 1) by rfl,
      show -(m + 1 : ℤ) + 2 = -(m - 1) by ring1, show -(m + 1 : ℤ) - 1 = -(m + 2) by rfl,
      show -(m + 1 : ℤ) + 1 = -m by ring1, preNormEDS_neg, even_neg, Int.even_add_one, ite_not, ih]
    ring1

/--
The auxiliary sequence for the 2-complement sequence `Wᶜ₂ : ℤ → R` for a normalised EDS `W : ℤ → R`,
with initial values `W(0) = 0`, `W(1) = 1`, `W(2) = b`, `W(3) = c`, and `W(4) = d * b`. Note that
this is defined in terms of `preNormEDS`.
-/
def preComplEDS₂ (k : ℤ) : R :=
  preNormEDS (b ^ 4) c d (k - 1) ^ 2 * preNormEDS (b ^ 4) c d (k + 2) * if Even k then 1 else b

@[simp]
lemma preComplEDS₂_zero : preComplEDS₂ b c d 0 = 1 := by
  simp [preComplEDS₂]

@[simp]
lemma preComplEDS₂_one : preComplEDS₂ b c d 1 = 0 := by
  simp [preComplEDS₂]

@[simp]
lemma preComplEDS₂_two : preComplEDS₂ b c d 2 = d := by
  simp [preComplEDS₂]

@[simp]
lemma preComplEDS₂_three : preComplEDS₂ b c d 3 = preNormEDS (b ^ 4) c d 5 * b := by
  simp [preComplEDS₂, Int.odd_iff]

@[simp]
lemma preComplEDS₂_four : preComplEDS₂ b c d 4 = c ^ 2 * preNormEDS (b ^ 4) c d 6 := by
  simp [preComplEDS₂, Int.odd_iff]

@[simp]
lemma preComplEDS₂_neg (k : ℤ) : preComplEDS₂ b c d (-k) = -preNormEDS (b ^ 4) c d (k - 2) *
    preNormEDS (b ^ 4) c d (k + 1) ^ 2 * if Even k then 1 else b := by
  grind [preComplEDS₂, preNormEDS_neg (b ^ 4) c d <| -_]

/--
The 2-complement sequence `Wᶜ₂ : ℤ → R` for a normalised EDS `W : ℤ → R` that witnesses
`W(k) ∣ W(2 * k)`. In other words, `W(k) * Wᶜ₂(k) = W(2 * k)` for all `k ∈ ℤ`.

This is defined in terms of `preComplEDS₂`.
-/
def complEDS₂ (k : ℤ) : R :=
  preComplEDS₂ b c d k + preComplEDS₂ b c d (-k)

@[simp]
lemma complEDS₂_zero : complEDS₂ b c d 0 = 2 := by
  simp [complEDS₂, one_add_one_eq_two]

@[simp]
lemma complEDS₂_one : complEDS₂ b c d 1 = b := by
  simp [complEDS₂]

@[simp]
lemma complEDS₂_two : complEDS₂ b c d 2 = d := by
  simp [complEDS₂]

@[simp]
lemma complEDS₂_three : complEDS₂ b c d 3 = preNormEDS (b ^ 4) c d 5 * b - d ^ 2 * b := by
  simp [complEDS₂, sub_eq_add_neg, Int.odd_iff]

@[simp]
lemma complEDS₂_four : complEDS₂ b c d 4 =
    c ^ 2 * preNormEDS (b ^ 4) c d 6 - preNormEDS (b ^ 4) c d 5 ^ 2 := by
  simp [complEDS₂, sub_eq_add_neg, Int.odd_iff]

@[simp]
lemma complEDS₂_neg (k : ℤ) : complEDS₂ b c d (-k) = complEDS₂ b c d k := by
  grind only [complEDS₂]

lemma preNormEDS_mul_complEDS₂ (k : ℤ) : preNormEDS (b ^ 4) c d k * complEDS₂ b c d k =
    preNormEDS (b ^ 4) c d (2 * k) * if Even k then 1 else b := by
  grind only [complEDS₂, preComplEDS₂, preComplEDS₂_neg, preNormEDS_even]

end PreNormEDS

section NormEDS

/--
The canonical example of a normalised EDS `W : ℤ → R`, with initial values `W(0) = 0`, `W(1) = 1`,
`W(2) = b`, `W(3) = c`, and `W(4) = d * b`.

This is defined in terms of `preNormEDS` whose even terms differ by a factor of `b`.
-/
def normEDS (n : ℤ) : R :=
  preNormEDS (b ^ 4) c d n * if Even n then b else 1

@[simp]
lemma normEDS_ofNat (n : ℕ) :
    normEDS b c d n = preNormEDS' (b ^ 4) c d n * if Even n then b else 1 := by
  simp [normEDS]

@[simp]
lemma normEDS_zero : normEDS b c d 0 = 0 := by
  simp [normEDS]

@[simp]
lemma normEDS_one : normEDS b c d 1 = 1 := by
  simp [normEDS]

@[simp]
lemma normEDS_two : normEDS b c d 2 = b := by
  simp [normEDS]

@[simp]
lemma normEDS_three : normEDS b c d 3 = c := by
  simp [normEDS, Int.odd_iff]

@[simp]
lemma normEDS_four : normEDS b c d 4 = d * b := by
  simp [normEDS, Int.odd_iff]

@[simp]
lemma normEDS_neg (n : ℤ) : normEDS b c d (-n) = -normEDS b c d n := by
  simp_rw [normEDS, preNormEDS_neg, even_neg, neg_mul]

lemma normEDS_mul_complEDS₂ (k : ℤ) :
    normEDS b c d k * complEDS₂ b c d k = normEDS b c d (2 * k) := by
  simp_rw [normEDS, mul_right_comm, preNormEDS_mul_complEDS₂, mul_assoc, apply_ite₂, one_mul,
    mul_one, ite_self, ite_eq_left <| even_two_mul k]

lemma normEDS_dvd_normEDS_two_mul (k : ℤ) : normEDS b c d k ∣ normEDS b c d (2 * k) :=
  ⟨complEDS₂ .., (normEDS_mul_complEDS₂ ..).symm⟩

lemma preComplEDS₂_mul_b (k : ℤ) :
    preComplEDS₂ b c d k * b = normEDS b c d (k - 1) ^ 2 * normEDS b c d (k + 2) := by
  grind [preComplEDS₂, normEDS]

lemma complEDS₂_mul_b (k : ℤ) : complEDS₂ b c d k * b =
    normEDS b c d (k - 1) ^ 2 * normEDS b c d (k + 2) -
      normEDS b c d (k - 2) * normEDS b c d (k + 1) ^ 2 := by
  grind only [complEDS₂, preComplEDS₂_mul_b, normEDS_neg b c d <| -_]

lemma normEDS_even (m : ℤ) : normEDS b c d (2 * m) * b =
    normEDS b c d (m - 1) ^ 2 * normEDS b c d m * normEDS b c d (m + 2) -
      normEDS b c d (m - 2) * normEDS b c d m * normEDS b c d (m + 1) ^ 2 := by
  grind [normEDS, preNormEDS_even]

lemma normEDS_odd (m : ℤ) : normEDS b c d (2 * m + 1) =
    normEDS b c d (m + 2) * normEDS b c d m ^ 3 -
      normEDS b c d (m - 1) * normEDS b c d (m + 1) ^ 3 := by
  grind [normEDS, preNormEDS_odd]

lemma normEDS_atomRel_even (m : ℤ) :
    IsEllipticNet.atomRel (normEDS b c d) (2 * m + 2) (2 * m - 2) 2 0 = 0 := by
  simp [IsEllipticNet.atomRel_even, normEDS_even]

lemma normEDS_atomRel_odd (m : ℤ) :
    IsEllipticNet.atomRel (normEDS b c d) (2 * m + 2) (2 * m) 2 0 = 0 := by
  simp [IsEllipticNet.atomRel_odd, normEDS_odd]

lemma normEDS_rel_even (m : ℤ) : IsEllipticNet.rel (normEDS b c d) (m + 1) (m - 1) 1 0 = 0 := by
  simp [IsEllipticNet.rel_even, normEDS_even]

lemma normEDS_rel_odd (m : ℤ) : IsEllipticNet.rel (normEDS b c d) (m + 1) m 1 0 = 0 := by
  simp [IsEllipticNet.rel_odd, normEDS_odd]

/--
Strong recursion principle for a normalised EDS: if we have

* `P 0`, `P 1`, `P 2`, `P 3`, and `P 4`,
* for all `m : ℕ` we can prove `P (2 * (m + 3))` from `P k` for all `k < 2 * (m + 3)`, and
* for all `m : ℕ` we can prove `P (2 * (m + 2) + 1)` from `P k` for all `k < 2 * (m + 2) + 1`,

then we have `P n` for all `n : ℕ`.
-/
@[elab_as_elim]
noncomputable def normEDSRec' {P : ℕ → Sort*}
    (zero : P 0) (one : P 1) (two : P 2) (three : P 3) (four : P 4)
    (even : ∀ m : ℕ, (∀ k < 2 * (m + 3), P k) → P (2 * (m + 3)))
    (odd : ∀ m : ℕ, (∀ k < 2 * (m + 2) + 1, P k) → P (2 * (m + 2) + 1)) (n : ℕ) : P n :=
  n.evenOddStrongRec (by rintro (_ | _ | _ | _) h; exacts [zero, two, four, even _ h])
    (by rintro (_ | _ | _) h; exacts [one, three, odd _ h])

/-- Recursion principle for a normalised EDS: if we have
* `P 0`, `P 1`, `P 2`, `P 3`, and `P 4`,
* for all `m : ℕ` we can prove `P (2 * (m + 3))` from `P (m + 1)`, `P (m + 2)`, `P (m + 3)`,
  `P (m + 4)`, and `P (m + 5)`, and
* for all `m : ℕ` we can prove `P (2 * (m + 2) + 1)` from `P (m + 1)`, `P (m + 2)`, `P (m + 3)`,
  and `P (m + 4)`,

then we have `P n` for all `n : ℕ`. -/
@[elab_as_elim]
noncomputable def normEDSRec {P : ℕ → Sort*}
    (zero : P 0) (one : P 1) (two : P 2) (three : P 3) (four : P 4)
    (even : ∀ m : ℕ, P (m + 1) → P (m + 2) → P (m + 3) → P (m + 4) → P (m + 5) → P (2 * (m + 3)))
    (odd : ∀ m : ℕ, P (m + 1) → P (m + 2) → P (m + 3) → P (m + 4) → P (2 * (m + 2) + 1)) (n : ℕ) :
    P n :=
  normEDSRec' zero one two three four (fun _ ih ↦ by apply even <;> exact ih _ <| by linarith only)
    (fun _ ih ↦ by apply odd <;> exact ih _ <| by linarith only) n

end NormEDS

section ComplEDS

variable (k : ℤ)

/--
The complement sequence `Wᶜ : ℤ × ℕ → R` for a normalised EDS `W : ℤ → R` that witnesses
`W(k) ∣ W(n * k)`. In other words, `W(k) * Wᶜ(k, n) = W(n * k)` for all `k, n ∈ ℤ`.

This is defined in terms of `normEDS` and agrees with `complEDS₂` when `n = 2`.
-/
def complEDS' : ℕ → R
  | 0 => 0
  | 1 => 1
  | (n + 2) => let m := n / 2 + 1
    if hn : Even n then complEDS' m * complEDS₂ b c d (m * k) else
      have : m + 1 < n + 2 := by grind
      complEDS' m ^ 2 * normEDS b c d ((m + 1) * k - 1) * normEDS b c d ((m + 1) * k + 1) -
        complEDS' (m + 1) ^ 2 * normEDS b c d (m * k - 1) * normEDS b c d (m * k + 1)

@[simp]
lemma complEDS'_zero : complEDS' b c d k 0 = 0 := by
  rw [complEDS']

@[simp]
lemma complEDS'_one : complEDS' b c d k 1 = 1 := by
  rw [complEDS']

lemma complEDS'_even (m : ℕ) : complEDS' b c d k (2 * (m + 1)) =
    complEDS' b c d k (m + 1) * complEDS₂ b c d ((m + 1) * k) := by
  rw [show 2 * (m + 1) = 2 * m + 2 by rfl, complEDS', dite_eq_left <| even_two_mul m,
    m.mul_div_cancel_left two_pos, Nat.cast_succ]

lemma complEDS'_odd (m : ℕ) : complEDS' b c d k (2 * (m + 1) + 1) =
    complEDS' b c d k (m + 1) ^ 2 *
        normEDS b c d ((m + 2) * k - 1) * normEDS b c d ((m + 2) * k + 1) -
      complEDS' b c d k (m + 2) ^ 2 *
        normEDS b c d ((m + 1) * k - 1) * normEDS b c d ((m + 1) * k + 1) := by
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by rfl, complEDS', dite_eq_right m.not_even_two_mul_add_one]
  simp [Nat.mul_add_div two_pos, add_assoc]

/--
The complement sequence `Wᶜ : ℤ × ℤ → R` for a normalised EDS `W : ℤ → R` that witnesses
`W(k) ∣ W(n * k)`. In other words, `W(k) * Wᶜ(k, n) = W(n * k)` for all `k, n ∈ ℤ`.

This extends `complEDS'` by defining its values at negative integers.
-/
def complEDS (n : ℤ) : R :=
  n.sign * complEDS' b c d k n.natAbs

@[simp]
lemma complEDS_ofNat (n : ℕ) : complEDS b c d k n = complEDS' b c d k n := by
  by_cases hn : n = 0
  · simp [hn, complEDS]
  · simp [complEDS, Int.sign_natCast_of_ne_zero hn]

@[simp]
lemma complEDS_zero : complEDS b c d k 0 = 0 := by
  simp [complEDS]

@[simp]
lemma complEDS_one : complEDS b c d k 1 = 1 := by
  simp [complEDS]

@[simp]
lemma complEDS_neg (n : ℤ) : complEDS b c d k (-n) = -complEDS b c d k n := by
  simp [complEDS]

lemma complEDS_even (m : ℤ) :
    complEDS b c d k (2 * m) = complEDS b c d k m * complEDS₂ b c d (m * k) := by
  induction m using Int.negInduction with
  | nat m =>
    rcases m with _ | _
    · simp
    norm_cast
    simpa only [complEDS_ofNat] using! complEDS'_even ..
  | neg ih => simp_rw [mul_neg, complEDS_neg, ih, neg_mul, complEDS₂_neg]

lemma complEDS_odd (m : ℤ) : complEDS b c d k (2 * m + 1) =
    complEDS b c d k m ^ 2 * normEDS b c d ((m + 1) * k - 1) * normEDS b c d ((m + 1) * k + 1) -
      complEDS b c d k (m + 1) ^ 2 * normEDS b c d (m * k - 1) * normEDS b c d (m * k + 1) := by
  induction m using Int.negInduction with
  | nat m =>
    rcases m with _ | _
    · simp
    norm_cast
    simpa only [complEDS_ofNat] using! complEDS'_odd ..
  | neg ih m =>
    rcases m with _ | m
    · simp
    simp_rw [Nat.cast_succ, show 2 * -(m + 1 : ℤ) + 1 = -(2 * m + 1) by rfl,
      show (-(m + 1 : ℤ) + 1) = -m by ring1, neg_mul, ← sub_neg_eq_add, ← neg_sub', sub_neg_eq_add,
      ← neg_add', complEDS_neg, normEDS_neg, ih]
    ring1

/-- Strong recursion principle for the complement sequence for a normalised EDS: if we have
* `P 0`, `P 1`,
* for all `m : ℕ` we can prove `P (2 * (m + 3))` from `P k` for all `k < 2 * (m + 3)`, and
* for all `m : ℕ` we can prove `P (2 * (m + 2) + 1)` from `P k` for all `k < 2 * (m + 2) + 1`,

then we have `P n` for all `n : ℕ`. -/
@[elab_as_elim]
noncomputable def complEDSRec' {P : ℕ → Sort*} (zero : P 0) (one : P 1)
    (even : ∀ m : ℕ, (∀ k < 2 * (m + 1), P k) → P (2 * (m + 1)))
    (odd : ∀ m : ℕ, (∀ k < 2 * (m + 1) + 1, P k) → P (2 * (m + 1) + 1)) (n : ℕ) : P n :=
  n.evenOddStrongRec (by rintro (_ | _) h; exacts [zero, even _ h])
    (by rintro (_ | _) h; exacts [one, odd _ h])

/-- Recursion principle for the complement sequence for a normalised EDS: if we have
* `P 0`, `P 1`,
* for all `m : ℕ` we can prove `P (2 * (m + 3))` from `P (m + 1)`, `P (m + 2)`, `P (m + 3)`,
  `P (m + 4)`, and `P (m + 5)`, and
* for all `m : ℕ` we can prove `P (2 * (m + 2) + 1)` from `P (m + 1)`, `P (m + 2)`, `P (m + 3)`,
  and `P (m + 4)`,

then we have `P n` for all `n : ℕ`. -/
@[elab_as_elim]
noncomputable def complEDSRec {P : ℕ → Sort*} (zero : P 0) (one : P 1)
    (even : ∀ m : ℕ, P (m + 1) → P (2 * (m + 1)))
    (odd : ∀ m : ℕ, P (m + 1) → P (m + 2) → P (2 * (m + 1) + 1)) (n : ℕ) : P n :=
  complEDSRec' zero one (fun _ ih ↦ even _ <| ih _ <| by linarith only)
    (fun _ ih ↦ odd _ (ih _ <| by linarith only) <| ih _ <| by linarith only) n

end ComplEDS

section Map

@[simp]
lemma map_preNormEDS' (n : ℕ) : f (preNormEDS' b c d n) = preNormEDS' (f b) (f c) (f d) n := by
  induction n using normEDSRec' with
  | zero => simp
  | one => simp
  | two => simp
  | three => simp
  | four => simp
  | _ _ ih =>
    simp only [preNormEDS'_even, preNormEDS'_odd, apply_ite f, map_pow, map_mul, map_sub, map_one]
    repeat rw [ih _ <| by linarith only]

@[simp]
lemma map_preNormEDS (n : ℤ) : f (preNormEDS b c d n) = preNormEDS (f b) (f c) (f d) n := by
  simp [preNormEDS]

@[simp]
lemma map_preComplEDS₂ (k : ℤ) : f (preComplEDS₂ b c d k) = preComplEDS₂ (f b) (f c) (f d) k := by
  simp [preComplEDS₂, apply_ite f]

@[simp]
lemma map_complEDS₂ (k : ℤ) : f (complEDS₂ b c d k) = complEDS₂ (f b) (f c) (f d) k := by
  simp [complEDS₂, apply_ite f]

@[simp]
lemma map_normEDS (n : ℤ) : f (normEDS b c d n) = normEDS (f b) (f c) (f d) n := by
  simp [normEDS, apply_ite f]

@[simp]
lemma map_complEDS' (k : ℤ) (n : ℕ) :
    f (complEDS' b c d k n) = complEDS' (f b) (f c) (f d) k n := by
  induction n using complEDSRec' with
  | zero => simp
  | one => simp
  | _ _ ih =>
    simp only [complEDS'_even, complEDS'_odd, map_normEDS, map_complEDS₂, map_pow, map_mul, map_sub]
    repeat rw [ih _ <| by linarith only]

@[simp]
lemma map_complEDS (k n : ℤ) : f (complEDS b c d k n) = complEDS (f b) (f c) (f d) k n := by
  simp [complEDS]

end Map

variable {W} in
protected lemma IsEllipticSequence.ext {V : ℤ → R} (hW : IsEllipticSequence W)
    (hV : IsEllipticSequence V) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰) (h1 : W 1 = V 1) (h2 : W 2 = V 2)
    (h3 : W 3 = V 3) (h4 : W 4 = V 4) : W = V :=
  funext fun n ↦ by induction n using Int.negInduction with
  | nat n =>
    refine normEDSRec (by grind [hW.zero, hV.zero]) h1 h2 h3 h4 (fun m ↦ ?_) (fun m ↦ ?_) n <;>
      intros <;> refine sub_eq_zero.mp <| pow_mem (mul_mem one two) 3 |>.right _ ?_ <;>
        grind only [IsEllipticNet.rel, hW (m + 4) (m + 2) 1, hV (m + 4) (m + 2) 1,
          hW (m + 3) (m + 2) 1, hV (m + 3) (m + 2) 1]
  | neg hn n => rw [hW.neg one two, hV.neg (h1 ▸ one) (h2 ▸ two), hn]

open Polynomial in
/-- The canonical normalised EDS is an elliptic net. -/
theorem IsEllipticNet.normEDS : IsEllipticNet <| normEDS b c d := by
  suffices h : IsEllipticNet <| _root_.normEDS (X : R[X]) (C c) (C d) by
    convert h.comp <| evalRingHom b
    simp_rw [Function.comp_def, map_normEDS, coe_evalRingHom, eval_X, eval_C]
  exact of_even_odd (normEDS_neg X _ _) (by simp) (by simp [X_mem_nonZeroDivisors])
    (normEDS_rel_even _ _ _) (normEDS_rel_odd _ _ _)

/-- The canonical normalised EDS is an elliptic sequence. -/
theorem IsEllipticSequence.normEDS : IsEllipticSequence <| normEDS b c d :=
  IsEllipticNet.normEDS b c d |>.isEllipticSequence

variable {W} in
/-- An elliptic divisibility sequence is a scalar multiple of the canonical normalised EDS. -/
theorem IsEllipticDvdSequence.eq_smul_normEDS (h : IsEllipticDvdSequence W) (two : W 2 ∈ R⁰) :
    ∃ b c d : R, W = (W 1 • normEDS b c d ·) := by
  rcases h.right 1 2 ⟨2, by norm_num1⟩, h.right 1 3 ⟨3, by norm_num1⟩, h.right 2 4 ⟨2, by norm_num1⟩
    with ⟨⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  exact ⟨b, c, d, h.left.ext (IsEllipticSequence.normEDS b c d |>.smul _)
    (mul_mem_nonZeroDivisors.mp <| hb ▸ two).left two (by simp) (by simp [hb]) (by simp [hc])
    (by rw [hd, hb, normEDS_four]; ring1)⟩

@[simp]
lemma normEDS_two_three_two (n : ℤ) : normEDS 2 3 2 n = n :=
  congrFun (g := id) (by apply IsEllipticSequence.ext <;>
    simp [IsEllipticSequence.normEDS, IsEllipticSequence.id]) n

@[simp]
lemma complEDS₂_two_three_two (k : ℤ) : complEDS₂ (2 : ℤ) 3 2 k = 2 := by
  grind only [complEDS₂_mul_b (2 : ℤ) 3 2 k, normEDS_two_three_two]

@[simp]
lemma complEDS'_two_three_two (k : ℤ) (n : ℕ) : complEDS' (2 : ℤ) 3 2 k n = n := by
  induction n using complEDSRec <;> simp <;>
    grind only [complEDS'_even, complEDS'_odd, complEDS₂_two_three_two, normEDS_two_three_two]

@[simp]
lemma complEDS_two_three_two (k n : ℤ) : complEDS 2 3 2 k n = n := by
  simpa [complEDS] using n.sign_mul_natAbs

open MvPolynomial in
lemma normEDS_mul_complEDS (k n : ℤ) :
    normEDS b c d k * complEDS b c d k n = normEDS b c d (n * k) := by
  let N (n : ℤ) : MvPolynomial (Fin 3) ℤ := normEDS (X 0) (X 1) (X 2) n
  suffices hN : N k * complEDS (X 0) (X 1) (X 2) k n = N (n * k) by
    simpa [N] using congr(aeval ![b, c, d] $hN)
  by_cases hk : k = 0
  · simp [N, hk]
  induction n using Int.negInduction with
  | nat n => induction n using complEDSRec with
    | zero | one => simp [N]
    | even => rw [Nat.cast_mul, Nat.cast_ofNat, complEDS_even]; grind only [normEDS_mul_complEDS₂]
    | odd m ih₁ ih₂ =>
      apply mul_left_cancel₀ (a := N k) fun h ↦ hk <| by simpa [N] using congr(eval ![2, 3, 2] $h)
      grind [complEDS_odd _ _ _ k <| m + 1, normEDS_one, IsEllipticNet.rel,
        IsEllipticSequence.normEDS (@X ℤ _ _ (0 : Fin 3)) (X 1) (X 2) ((m + 2) * k) ((m + 1) * k) 1]
  | neg h n => simpa [N] using h n

/-- The canonical normalised EDS is a divisibility sequence. -/
theorem IsDvdSequence.normEDS : IsDvdSequence <| normEDS b c d :=
  fun _ _ ⟨_, h⟩ ↦ h ▸ ⟨complEDS .., by rw [normEDS_mul_complEDS, mul_comm]⟩

/-- The canonical normalised EDS is an elliptic divisibility sequence. -/
theorem IsEllipticDvdSequence.normEDS : IsEllipticDvdSequence <| normEDS b c d :=
  ⟨IsEllipticSequence.normEDS b c d, IsDvdSequence.normEDS b c d⟩

namespace EllipticSequence

/-- The invariant numerator `(W(n)^3 * b^2 + W(n - 1)^2 * W(n + 2) + W(n - 2) * W(n + 1)^2) / b`
of a normalised EDS `W` with initial values `W(0) = 0`, `W(1) = 1`, `W(2) = b`, `W(3) = c`, and
`W(4) = d * b`. Note that this is defined in terms of `normEDS` and `preComplEDS₂`. -/
def invariantNum (n : ℤ) : R :=
  normEDS b c d n ^ 3 * b + preComplEDS₂ b c d n - preComplEDS₂ b c d (-n)

@[simp]
lemma invariantNum_zero : invariantNum b c d 0 = 0 := by
  simp [invariantNum]

@[simp]
lemma invariantNum_one : invariantNum b c d 1 = 0 := by
  simp [invariantNum]

@[simp]
lemma invariantNum_two : invariantNum b c d 2 = b ^ 4 + d := by
  simp [invariantNum, pow_succ]

@[simp]
lemma invariantNum_neg (n : ℤ) : invariantNum b c d (-n) = -invariantNum b c d n := by
  grind only [invariantNum, normEDS_neg]

@[simp]
lemma map_invariantNum (n : ℤ) : f (invariantNum b c d n) = invariantNum (f b) (f c) (f d) n := by
  simp [invariantNum, apply_ite f]

lemma invariantNum_mul_b (n : ℤ) :
    invariantNum b c d n * b = IsEllipticNet.invariantNum (normEDS b c d) n := by
  grind only [invariantNum, IsEllipticNet.invariantNum, preComplEDS₂_mul_b, normEDS_one,
    normEDS_two, normEDS_neg b c d <| -_]

/-- The invariant denominator `W(n - 1) * W(n) * W(n + 1) / (b * c)` of a normalised EDS `W` with
initial values `W(0) = 0`, `W(1) = 1`, `W(2) = b`, `W(3) = c`, and `W(4) = d * b`. Note that this is
defined in terms of `complEDS`. -/
def invariantDen (n : ℤ) : R :=
  letI W (m : ℤ) : R := complEDS b c d (m.gcd 6) (m / m.gcd 6) *
    if 6 ∣ m then complEDS b c d 1 5 - d ^ 2 else 1
  W (n - 1) * W n * W (n + 1) * if Even n then 1 else b

@[simp]
lemma invariantDen_zero : invariantDen b c d 0 = 0 := by
  simp [invariantDen]

@[simp]
lemma invariantDen_one : invariantDen b c d 1 = 0 := by
  simp [invariantDen]

@[simp]
lemma invariantDen_two : invariantDen b c d 2 = 1 := by
  simp [invariantDen, Int.gcd_eq_natAbs_gcd_natAbs]

@[simp]
lemma invariantDen_neg (n : ℤ) : invariantDen b c d (-n) = -invariantDen b c d n := by
  grind [invariantDen, Int.neg_gcd.symm, Int.gcd_dvd_left, Int.neg_ediv, complEDS_neg b c d _ <| -_]

@[simp]
lemma map_invariantDen (n : ℤ) : f (invariantDen b c d n) = invariantDen (f b) (f c) (f d) n := by
  simp [invariantDen, apply_ite f]

lemma invariantDen_mul_b_mul_c (n : ℤ) :
    invariantDen b c d n * b * c = IsEllipticNet.invariantDen (normEDS b c d) n := by
  induction n using Int.negInduction with
  | nat n =>
    rw [invariantDen, IsEllipticNet.invariantDen, ← n.div_add_mod 6]
    rcases h : n % 6 with _ | _ | _ | _ | _ | _ | _ <;> grind only [normEDS, normEDS_one b c d,
      normEDS_two b c d, normEDS_three b c d, normEDS_mul_complEDS₂ (k := 3), normEDS_mul_complEDS,
      complEDS₂_three, Int.gcd_add_left_left_of_dvd, Int.gcd_mul_right_left, Int.even_iff]
  | neg ih => simp [ih, IsEllipticNet.invariantDen_neg <| normEDS_neg b c d]

open MvPolynomial in
lemma invariantDen_mul_c (n : ℤ) : invariantDen b c d n * c = preNormEDS (b ^ 4) c d (n - 1) *
    preNormEDS (b ^ 4) c d n * preNormEDS (b ^ 4) c d (n + 1) * if Even n then 1 else b := by
  let N (n : ℤ) : MvPolynomial (Fin 3) ℤ := preNormEDS (X 0 ^ 4) (X 1) (X 2) n
  suffices h : invariantDen (X 0) (X 1) (X 2) n * X 1 =
      N (n - 1) * N n * N (n + 1) * if Even n then 1 else X 0 by
    simpa [N, apply_ite] using congr(aeval ![b, c, d] $h)
  exact mul_right_cancel₀ (b := X 0) (by simp) <| by
    grind only [invariantDen_mul_b_mul_c, IsEllipticNet.invariantDen, normEDS, Int.even_iff]

open MvPolynomial in
lemma invariant_eq (n : ℤ) : invariantNum b c d n = invariantDen b c d n * (b ^ 4 + d) := by
  let N (n : ℤ) : MvPolynomial (Fin 3) ℤ := invariantNum (X 0) (X 1) (X 2) n
  let D (n : ℤ) : MvPolynomial (Fin 3) ℤ := invariantDen (X 0) (X 1) (X 2) n
  suffices h : N n * D 2 = D n * N 2 by simpa [N, D] using congr(aeval ![b, c, d] $h)
  exact mul_right_cancel₀ (b := X 0 * X 1 * X 0) (by simp) <| by grind only
    [invariantNum_mul_b, invariantDen_mul_b_mul_c, IsEllipticNet.normEDS _ _ _ |>.invariant_eq]

end EllipticSequence
