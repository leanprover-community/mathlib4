/-
Copyright (c) 2026 Tomaz Mascarenhas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomaz Mascarenhas, Pedro Saccomani, Sarah Pereira
-/
module

public import Mathlib.Analysis.Polynomial.SignRight
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.Analysis.Polynomial.Order
import Mathlib.Basic.Sign.Basic

/-!
# The Cauchy index of a rational function

The Cauchy index of a rational function `f` on `(a, b)` counts the jumps of `f` from `-∞` to `+∞`
minus those from `+∞` to `-∞` at the poles of `f` in `(a, b)`. It is the central quantity in
Sturm's theorem and the Sturm–Tarski theorem (via Tarski queries), and also underlies the
Routh–Hurwitz stability criterion and the counting of complex roots through winding numbers.

## Main definitions

* `RatFunc.jump f x`: the jump of `f` at `x`.
* `RatFunc.cauchyIndex f a b`: the Cauchy index of `f` on `(a, b)`, the sum of the jumps of `f` at
  its poles in `(a, b)`.

## Main results

* `RatFunc.jump_div`: the jump of `q / p` computed from `p` and `q`, for any representation of the
  rational function as a quotient of polynomials.
* `RatFunc.jump_eq_zero_of_eval_denom_ne_zero`, `RatFunc.jump_toRatFunc`: there is no jump away
  from the poles; in particular polynomials have no jumps.
* `RatFunc.jump_add_toRatFunc`, `RatFunc.cauchyIndex_add_toRatFunc`: adding a polynomial does not
  change the jump or the Cauchy index. In particular `q / p` can be replaced by `(q % p) / p`
  (`RatFunc.cauchyIndex_div_mod`).
* `RatFunc.jump_toRatFunc_mul`: multiplying by a polynomial that does not vanish at `x` multiplies
  the jump at `x` by the sign of that polynomial at `x`.
* `RatFunc.jump_derivative_mul_div`: at a root `x` of `p`, the jump of `p' * q / p` is
  `sign (q.eval x)`. This links the Cauchy index to the sign of `q` at the roots of `p`, as needed
  for the Sturm–Tarski theorem.
* `RatFunc.jump_inv_toRatFunc`: the jump of `1 / p` at `x` is the sign of `p` immediately to the
  right of `x` if `x` is a root of `p` of odd multiplicity, and `0` otherwise.
* `RatFunc.jump_div_toRatFunc`, `RatFunc.cauchyIndex_div_toRatFunc`: dividing by a polynomial
  that does not vanish at `x` multiplies the jump at `x` by the sign of that polynomial at `x`;
  dividing by a polynomial of constant sign on `(a, b)` multiplies the Cauchy index on `(a, b)` by
  that sign.
* `RatFunc.jump_add_jump_inv`, `RatFunc.cauchyIndex_add_cauchyIndex_inv`: the jumps of `f` and
  `1 / f`, and hence their Cauchy indices, add up to those of `1 / (f.num * f.denom)`.
* `RatFunc.cauchyIndex_add_jump_add_cauchyIndex`: the Cauchy index is additive on adjacent
  intervals, counting the jump at the common endpoint.
* `RatFunc.cauchyIndex_congr_of_eval_denom_ne_zero`: shrinking the interval does not change the
  Cauchy index, as long as no pole is lost.
* `RatFunc.two_mul_cauchyIndex_inv_toRatFunc`: the Cauchy index of `1 / p` on `(a, b)` is half
  the change of sign of `p` between `a` and `b`.
* `RatFunc.two_mul_cauchyIndex_add_cauchyIndex_inv`: the Cauchy indices of `f` and `1 / f` on
  `(a, b)` add up to half the change of sign of `f` between `a` and `b`.
  `RatFunc.two_mul_cauchyIndex_div_add_cauchyIndex_div` states this for an arbitrary quotient
  `q / p`, as needed for the recursion along a Sturm sequence.

## Implementation notes

The jump is defined algebraically, through the reduced representation `f = f.num / f.denom`. Since
`f.num` and `f.denom` are coprime, `f` has a pole of odd order at `x` exactly when
`rootMultiplicity x f.denom` is odd, and only poles of odd order make `f` change sign. At such a
pole the direction of the jump is the sign of `f.num * f.denom` (which is equal to the sign of `f`)
immediately to the right of `x`, that is `signRight x (f.num * f.denom)`. For an arbitrary
representation `f = q / p`, `RatFunc.jump_div` recovers the formula of [li2014]: the jump is
`signRight x (p * q)` when `rootMultiplicity x p - rootMultiplicity x q` is odd (with truncated
subtraction), and `0` otherwise.

Most results hold over any linearly ordered field. Those computing a Cauchy index from the signs
of a polynomial at the endpoints of the interval rely on the intermediate value theorem for
polynomials (`Polynomial.sign_eval_eq_of_forall_ne_zero`) and are stated over `ℝ`. We could also
state them over a field with `ConditionallyCompleteLinearOrder`, `Field`, `TopologicalSpace`,
`OrderTopology` and `IsStrictOrderedRing`, but any type satisfying these type classes is uniquely
isomorphic to ℝ. These lemmas should generalise to real closed fields.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu2006]
* [W. Li, *The Sturm–Tarski Theorem*, Archive of Formal Proofs][li2014]
-/

open Polynomial Set SignType
open scoped RatFunc

public noncomputable section

namespace RatFunc

/-! ### The jump of a rational function at a point -/

variable {K : Type*} [Field K] [LinearOrder K]

/-- The jump of the rational function `f` at `x`: `1` if it goes from `-∞` to `+∞`, `-1` if it
goes from `+∞` to `-∞`, and `0` otherwise (in particular when `f` has no pole at `x`). -/
def jump (f : K⟮X⟯) (x : K) : ℤ :=
  if Odd (f.denom.rootMultiplicity x) then signRight x (f.num * f.denom) else 0

/-- There is no jump at a point that is not a pole. -/
theorem jump_eq_zero_of_eval_denom_ne_zero {f : K⟮X⟯} {x : K} (h : f.denom.eval x ≠ 0) :
    f.jump x = 0 := by
  simp [jump, rootMultiplicity_eq_zero h]

@[simp]
theorem jump_toRatFunc (p : K[X]) : jump p.toRatFunc = 0 :=
  funext fun _ => jump_eq_zero_of_eval_denom_ne_zero (by simp)

@[simp]
theorem jump_zero : jump (0 : K⟮X⟯) = 0 := by
  simpa using jump_toRatFunc (0 : K[X])

/-- The jump of `q / p` at `x`, computed from any representation of the rational function as a
quotient of polynomials.

Note that the statement uses truncated `ℕ` subtraction since if `x` is a root of both `p` and `q`
but with greater multiplicity in the numerator `q`, then there is no jump. -/
theorem jump_div [IsStrictOrderedRing K] (p q : K[X]) (x : K) :
    jump (q.toRatFunc / p.toRatFunc) x =
      if Odd (rootMultiplicity x p - rootMultiplicity x q) then (signRight x (p * q) : ℤ)
        else 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  set f := q.toRatFunc / p.toRatFunc
  have hn : f.num ≠ 0 := num_ne_zero (div_ne_zero (algebraMap_ne_zero hq) (algebraMap_ne_zero hp))
  have hd := f.denom_ne_zero
  have key : f.num * p = q * f.denom := (num_mul_eq_mul_denom_iff hp).2 rfl
  have hmult : rootMultiplicity x p - rootMultiplicity x q = rootMultiplicity x f.denom := by
    have h := congrArg (rootMultiplicity x) key
    rw [rootMultiplicity_mul (mul_ne_zero hn hp), rootMultiplicity_mul (mul_ne_zero hq hd)] at h
    have := (aeval_ne_zero_of_isCoprime f.isCoprime_num_denom x).imp
      rootMultiplicity_eq_zero rootMultiplicity_eq_zero
    lia
  have hsign : signRight x (f.num * f.denom) = signRight x (p * q) := by
    have h : p * p * (f.num * f.denom) = f.denom * f.denom * (p * q) := by
      linear_combination (p * f.denom) * key
    simpa [signRight_mul x (_ * _), signRight_mul_self, hp, hd] using congrArg (signRight x) h
  simp only [jump, hmult, hsign]

/-- Adding a polynomial does not change the jump. -/
@[simp]
theorem jump_add_toRatFunc [IsStrictOrderedRing K] (f : K⟮X⟯) (g : K[X]) :
    jump (f + g.toRatFunc) = jump f := by
  ext x
  have hd := f.denom_ne_zero
  have hf : f + g.toRatFunc =
      (f.num + g * f.denom).toRatFunc / f.denom.toRatFunc := by
    unfold toRatFunc
    rw [map_add, map_mul, add_div, mul_div_cancel_right₀ _ (algebraMap_ne_zero hd), num_div_denom]
  rw [hf, jump_div]
  conv_rhs => rw [← num_div_denom f, jump_div]
  by_cases hx : f.denom.eval x = 0
  · have hn : f.num.eval x ≠ 0 :=
      (aeval_ne_zero_of_isCoprime f.isCoprime_num_denom x).resolve_right (not_not.mpr hx)
    have hng : (f.num + g * f.denom).eval x = f.num.eval x := by simp [hx]
    rw [rootMultiplicity_eq_zero hn, rootMultiplicity_eq_zero (hng.trans_ne hn), signRight_mul,
      signRight_mul, signRight_eq_of_eval_eq hng hn]
  · simp [rootMultiplicity_eq_zero hx]

@[simp]
theorem jump_toRatFunc_add [IsStrictOrderedRing K] (f : K⟮X⟯) (g : K[X]) :
    jump (g.toRatFunc + f) = jump f := by
  rw [add_comm, jump_add_toRatFunc]

/-- Multiplying by a polynomial `g` that does not vanish at `x` multiplies the jump at `x` by the
sign of `g` at `x`. -/
theorem jump_toRatFunc_mul [IsStrictOrderedRing K] {g : K[X]} {x : K} (hg : g.eval x ≠ 0)
    (f : K⟮X⟯) :
    jump (g.toRatFunc * f) x = sign (g.eval x) * jump f x := by
  have hd := f.denom_ne_zero
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hf : g.toRatFunc * f = (g * f.num).toRatFunc / f.denom.toRatFunc := by
    unfold toRatFunc
    rw [map_mul, mul_div_assoc, num_div_denom]
  rw [hf, jump_div]
  conv_rhs => rw [← num_div_denom f, jump_div]
  rcases eq_or_ne f.num 0 with h0 | h0
  · simp [h0]
  rw [rootMultiplicity_mul (mul_ne_zero hg0 h0), rootMultiplicity_eq_zero hg, zero_add,
    mul_left_comm f.denom g f.num, signRight_mul, signRight_of_eval_ne_zero hg]
  split_ifs <;> simp

/-- Scaling by a constant `c` scales the jump by `sign c`. -/
theorem jump_smul [IsStrictOrderedRing K] (c : K) (f : K⟮X⟯) :
    jump (c • f) = (sign c : ℤ) • jump f := by
  ext x
  rw [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K K[X] K⟮X⟯, Polynomial.algebraMap_eq,
    jump_toRatFunc_mul (by simpa using hc), eval_C]

@[simp]
theorem jump_neg [IsStrictOrderedRing K] (f : K⟮X⟯) : jump (-f) = -jump f := by
  rw [← neg_one_smul K f, jump_smul]
  simp

/-- At a root `x` of `p`, the jump of `derivative p * q / p` is the sign of `q` at `x`. -/
theorem jump_derivative_mul_div [IsStrictOrderedRing K] {p : K[X]} {x : K}
    (hp : p ≠ 0) (hx : p.eval x = 0) (q : K[X]) :
    jump ((derivative p * q).toRatFunc / p.toRatFunc) x = sign (q.eval x) := by
  rw [jump_div]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hp' : derivative p ≠ 0 :=
    derivative_ne_zero.mpr (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_root hp hx)).ne'
  have hmult :
      rootMultiplicity x p - rootMultiplicity x (derivative p * q) = 1 - rootMultiplicity x q := by
    rw [rootMultiplicity_mul (mul_ne_zero hp' hq), derivative_rootMultiplicity_of_root hx]
    have : 1 ≤ rootMultiplicity x p := (rootMultiplicity_pos hp).mpr hx
    lia
  have hsign : signRight x (p * (derivative p * q)) = signRight x q := by
    rw [← mul_assoc, mul_comm p, signRight_mul, signRight_derivative_mul hp hx, one_mul]
  simp only [hmult, hsign]
  rcases eq_or_ne (q.eval x) 0 with hq0 | hq0
  · simp [Nat.sub_eq_zero_of_le ((rootMultiplicity_pos hq).mpr hq0), hq0]
  · simp [rootMultiplicity_eq_zero hq0, signRight_of_eval_ne_zero hq0]

/-! ### The `jump` of the inverse of a polynomial -/

/-- The jump of `1 / p` at `x`: the sign of `p` to the right of `x` if `x` is a root of `p` of odd
multiplicity, and `0` otherwise. -/
@[simp]
theorem jump_inv_toRatFunc [IsStrictOrderedRing K] (p : K[X]) (x : K) :
    jump p.toRatFunc⁻¹ x = if Odd (rootMultiplicity x p) then (signRight x p : ℤ) else 0 := by
  have h := jump_div p (1 : K[X]) x
  unfold toRatFunc at h
  rwa [map_one, one_div, mul_one, rootMultiplicity_eq_zero (p := 1) (by simp), Nat.sub_zero] at h

/-- Dividing by a polynomial `g` that does not vanish at `x` multiplies the jump at `x` by the
sign of `g` at `x`. -/
theorem jump_div_toRatFunc [IsStrictOrderedRing K] {g : K[X]} {x : K} (hg : g.eval x ≠ 0)
    (f : K⟮X⟯) : jump (f / g.toRatFunc) x = sign (g.eval x) * jump f x := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have h := jump_toRatFunc_mul hg (f / g.toRatFunc)
  rw [mul_div_cancel₀ _ (algebraMap_ne_zero hg0)] at h
  rcases lt_or_gt_of_ne hg with hlt | hgt
  · simp_all [sign_neg hlt]
  · simp_all [sign_pos hgt]

theorem jump_mul [IsStrictOrderedRing K] {g : K⟮X⟯} {x : K} (hn : g.num.eval x ≠ 0)
    (hd : g.denom.eval x ≠ 0) (f : K⟮X⟯) :
    jump (g * f) x = sign (g.num.eval x * g.denom.eval x) * jump f x := by
  rw [← num_div_denom g, div_mul_eq_mul_div, jump_div_toRatFunc hd, jump_toRatFunc_mul hn,
    num_div_denom, sign_mul, coe_mul]
  ring

/-- The jumps of `q / p` and of `p / q` at a point add up to the jump of `1 / (p * q)`. -/
theorem jump_div_add_jump_div [IsStrictOrderedRing K] (p q : K[X]) :
    jump (q.toRatFunc / p.toRatFunc) + jump (p.toRatFunc / q.toRatFunc) =
      jump (p * q).toRatFunc⁻¹ := by
  ext x
  rw [Pi.add_apply]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [jump_div, jump_div, jump_inv_toRatFunc, rootMultiplicity_mul (mul_ne_zero hp hq),
    mul_comm q p]
  have (m n : ℕ) (h : m ≤ n) : Odd (n - m) ↔ Odd (m + n) := by
    rw [Nat.odd_sub h, Nat.odd_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]; tauto
  rcases le_total (rootMultiplicity x p) (rootMultiplicity x q) with h | h
  · simp [Nat.sub_eq_zero_of_le h, this _ _ h]
  · simp [Nat.sub_eq_zero_of_le h, this _ _ h, add_comm]

/-- The jumps of `f` and of `1 / f` at a point add up to the jump of `1 / (f.num * f.denom)`. -/
theorem jump_add_jump_inv [IsStrictOrderedRing K] (f : K⟮X⟯) :
    jump f + jump f⁻¹ = jump (f.num * f.denom).toRatFunc⁻¹ := by
  have := jump_div_add_jump_div f.denom f.num
  rwa [num_div_denom, ← inv_div, num_div_denom, mul_comm] at this

/-! ### The Cauchy index -/

/-- The Cauchy index of the rational function `f` on the open interval `(a, b)`: the sum of the
jumps of `f` at its poles in `(a, b)`. The roots of `f.denom` are exactly the poles of `f`. -/
def cauchyIndex (f : K⟮X⟯) (a b : K) : ℤ :=
  ∑ x ∈ f.denom.roots.toFinset with x ∈ Ioo a b, f.jump x

/-- The Cauchy index can be computed as a sum over the roots of any nonzero multiple of the
denominator. -/
theorem cauchyIndex_eq_sum {f : K⟮X⟯} {p : K[X]} {a b : K} (hp : p ≠ 0) (h : f.denom ∣ p) :
    f.cauchyIndex a b = ∑ x ∈ p.roots.toFinset with x ∈ Ioo a b, f.jump x := by
  refine Finset.sum_subset (fun x hx => ?_) (fun x hx hx' => ?_)
  · rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots'] at hx ⊢
    exact ⟨⟨hp, eval_eq_zero_of_dvd_of_eval_eq_zero h hx.1.2⟩, hx.2⟩
  · rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots'] at hx hx'
    exact jump_eq_zero_of_eval_denom_ne_zero fun h0 => hx' ⟨⟨f.denom_ne_zero, h0⟩, hx.2⟩

/-- The Cauchy index of `q / p` is the sum of its jumps at the roots of `p`. -/
theorem cauchyIndex_div (p q : K[X]) (a b : K) :
    cauchyIndex (q.toRatFunc / p.toRatFunc) a b =
      ∑ x ∈ p.roots.toFinset with x ∈ Ioo a b, jump (q.toRatFunc / p.toRatFunc) x := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [cauchyIndex]
  exact cauchyIndex_eq_sum hp (denom_div_dvd q p)

@[simp]
theorem cauchyIndex_toRatFunc (p : K[X]) : cauchyIndex p.toRatFunc = 0 :=
  funext₂ fun _ _ => Finset.sum_eq_zero fun x _ => congr_fun (jump_toRatFunc p) x

@[simp]
theorem cauchyIndex_zero : cauchyIndex (0 : K⟮X⟯) = 0 := by
  simpa using cauchyIndex_toRatFunc (0 : K[X])

/-- The Cauchy index on an empty interval is zero. -/
theorem cauchyIndex_of_le (f : K⟮X⟯) {a b : K} (h : b ≤ a) : cauchyIndex f a b = 0 := by
  simp [cauchyIndex, Ioo_eq_empty_of_le h]

/-- Adding a polynomial does not change the Cauchy index. -/
@[simp]
theorem cauchyIndex_add_toRatFunc [IsStrictOrderedRing K] (f : K⟮X⟯) (g : K[X]) :
    cauchyIndex (f + g.toRatFunc) = cauchyIndex f := by
  ext a b
  have h : (f + g.toRatFunc).denom ∣ f.denom := by
    simpa using denom_add_dvd f g.toRatFunc
  rw [cauchyIndex_eq_sum f.denom_ne_zero h, cauchyIndex]
  simp only [jump_add_toRatFunc]

@[simp]
theorem cauchyIndex_toRatFunc_add [IsStrictOrderedRing K] (f : K⟮X⟯) (g : K[X]) :
    cauchyIndex (g.toRatFunc + f) = cauchyIndex f := by
  rw [add_comm, cauchyIndex_add_toRatFunc]

/-- The Cauchy index of `q / p` only depends on `q` modulo `p`. -/
theorem cauchyIndex_div_mod [IsStrictOrderedRing K] (p q : K[X]) :
    cauchyIndex (q.toRatFunc / p.toRatFunc) = cauchyIndex ((q % p).toRatFunc / p.toRatFunc) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  conv_rhs => rw [← cauchyIndex_add_toRatFunc _ (q / p)]
  rw [div_add' _ _ _ (algebraMap_ne_zero hp), ← map_mul, ← map_add, EuclideanDomain.mod_add_div']

/-- Scaling by a constant `c` scales the Cauchy index by `sign c`. -/
theorem cauchyIndex_smul [IsStrictOrderedRing K] (c : K) (f : K⟮X⟯) :
    cauchyIndex (c • f) = (sign c : ℤ) • cauchyIndex f := by
  ext a b
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  have h : (c • f).denom ∣ f.denom := by
    simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply K K[X] K⟮X⟯] using
      denom_mul_dvd (C c).toRatFunc f
  rw [cauchyIndex_eq_sum f.denom_ne_zero h, cauchyIndex, Finset.mul_sum]
  simp only [jump_smul, Pi.smul_apply, smul_eq_mul]

@[simp]
theorem cauchyIndex_neg [IsStrictOrderedRing K] (f : K⟮X⟯) :
    cauchyIndex (-f) = -cauchyIndex f := by
  rw [← neg_one_smul K f, cauchyIndex_smul]
  simp

/-! ### Modifying the interval -/

/-- The Cauchy index vanishes on an interval without poles. -/
theorem cauchyIndex_eq_zero_of_forall_eval_denom_ne_zero {f : K⟮X⟯} {a b : K}
    (h : ∀ x ∈ Ioo a b, f.denom.eval x ≠ 0) : cauchyIndex f a b = 0 :=
  Finset.sum_eq_zero fun x hx =>
    jump_eq_zero_of_eval_denom_ne_zero (h x (Finset.mem_filter.mp hx).2)

/-- The Cauchy index is additive on adjacent intervals, counting the jump at the common
endpoint. -/
theorem cauchyIndex_add_jump_add_cauchyIndex (f : K⟮X⟯) {a r b : K} (hIoo : r ∈ Ioo a b) :
    cauchyIndex f a r + jump f r + cauchyIndex f r b = cauchyIndex f a b := by
  have hr : jump f r = ∑ x ∈ f.denom.roots.toFinset with x = r, jump f x := by
    rw [Finset.filter_eq']
    split_ifs with h
    · simp
    · exact jump_eq_zero_of_eval_denom_ne_zero fun h0 ↦ h (by simp [f.denom_ne_zero, h0])
  simp only [cauchyIndex, hr, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun x _ => ?_).symm
  rcases lt_trichotomy x r with h | rfl | h
  · simp [h, h.ne, h.not_gt, h.trans hIoo.2]
  · simp [hIoo]
  · simp [h, h.ne', h.not_gt, hIoo.1.trans h]

/-- Shrinking the interval does not change the Cauchy index, as long as no pole is lost. -/
theorem cauchyIndex_congr_of_eval_denom_ne_zero {f : K⟮X⟯} {a₁ a₂ b₁ b₂ : K}
    (hab : Ioo a₂ b₂ ⊆ Ioo a₁ b₁) (hfa : ∀ x ∈ Ioc a₁ a₂, f.denom.eval x ≠ 0)
    (hfb : ∀ x ∈ Ico b₂ b₁, f.denom.eval x ≠ 0) :
    cauchyIndex f a₁ b₁ = cauchyIndex f a₂ b₂ := by
  refine Finset.sum_congr (Finset.filter_congr fun x hx => ?_) fun _ _ => rfl
  have hx0 : f.denom.eval x = 0 := (mem_roots'.mp (Multiset.mem_toFinset.mp hx)).2
  refine ⟨fun hx' => ⟨?_, ?_⟩, fun hx' => hab hx'⟩
  · exact lt_of_not_ge fun hxa ↦ hfa x ⟨hx'.1, hxa⟩ hx0
  · exact lt_of_not_ge fun hxb ↦ hfb x ⟨hxb, hx'.2⟩ hx0

/-- Dividing by a polynomial `g` of constant sign `s` on `(a, b)` multiplies the Cauchy index on
`(a, b)` by `s`. -/
theorem cauchyIndex_div_toRatFunc [IsStrictOrderedRing K] {g : K[X]} {s : SignType} {a b : K}
    (f : K⟮X⟯) (hs : s ≠ 0) (hg : ∀ x ∈ Ioo a b, sign (g.eval x) = s) :
    cauchyIndex (f / g.toRatFunc) a b = s * cauchyIndex f a b := by
  rcases (Ioo a b).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · simp [cauchyIndex, he]
  have hgx {x : K} (hx : x ∈ Ioo a b) : g.eval x ≠ 0 := by
    rw [← sign_ne_zero, hg x hx]
    exact hs
  have hp : f.denom * g ≠ 0 :=
    mul_ne_zero f.denom_ne_zero (by rintro rfl; exact hgx hy eval_zero)
  -- `f / g = f.num / (f.denom * g)`, so the poles of `f / g` are roots of `f.denom * g`
  have hd : (f / g.toRatFunc).denom ∣ f.denom * g := by
    have h := denom_div_dvd f.num (f.denom * g)
    rwa [map_mul, ← div_div, num_div_denom] at h
  rw [cauchyIndex_eq_sum hp hd, cauchyIndex_eq_sum hp (dvd_mul_right _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_filter] at hx
  rw [jump_div_toRatFunc (hgx hx.2), hg x hx.2]

/-! ### The Cauchy index of a rational function and of its inverse -/

/-- The Cauchy indices of `q / p` and `p / q` add up to the Cauchy index of `1 / (p * q)`. -/
theorem cauchyIndex_div_add_cauchyIndex_div [IsStrictOrderedRing K] (p q : K[X]) :
    cauchyIndex (q.toRatFunc / p.toRatFunc) + cauchyIndex (p.toRatFunc / q.toRatFunc) =
      cauchyIndex (p * q).toRatFunc⁻¹ := by
  ext a b
  rw [Pi.add_apply, Pi.add_apply]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  rw [cauchyIndex_eq_sum hpq ((denom_div_dvd q p).trans (dvd_mul_right p q)),
    cauchyIndex_eq_sum hpq ((denom_div_dvd p q).trans (dvd_mul_left q p)),
    cauchyIndex_eq_sum hpq (denom_inv_algebraMap_dvd _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => congr_fun (jump_div_add_jump_div p q) x

/-- The Cauchy indices of `f` and `1 / f` add up to the Cauchy index of
`1 / (f.num * f.denom)`. -/
theorem cauchyIndex_add_cauchyIndex_inv [IsStrictOrderedRing K] (f : K⟮X⟯) :
    cauchyIndex f + cauchyIndex f⁻¹ = cauchyIndex (f.num * f.denom).toRatFunc⁻¹ := by
  have := cauchyIndex_div_add_cauchyIndex_div f.denom f.num
  rwa [num_div_denom, ← inv_div, num_div_denom, mul_comm] at this

section Real

/-- The Cauchy index of `1 / p` on `(a, b)` is half the change of sign of `p` between `a` and
`b`. -/
theorem two_mul_cauchyIndex_inv_toRatFunc {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    2 * cauchyIndex p.toRatFunc⁻¹ a b = sign (p.eval b) - sign (p.eval a) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p a b with
  | _ n ih =>
  have hp0 : p ≠ 0 := by rintro rfl; simp at ha
  -- on an empty interval both sides vanish
  rcases hab.eq_or_lt with rfl | hab
  · simp [cauchyIndex]
  by_cases hroot : ∀ x ∈ Ioo a b, p.eval x ≠ 0
  · -- no root in `(a, b)`: no jump, and `p` keeps its sign
    have hIcc : ∀ x ∈ uIcc a b, ¬p.IsRoot x := by
      grind [mem_uIcc, IsRoot.def]
    rw [sign_eval_eq_of_forall_ne_zero hIcc, sub_self,
      cauchyIndex_eq_zero_of_forall_eval_denom_ne_zero fun x hx h0 =>
        hroot x hx (eval_eq_zero_of_dvd_of_eval_eq_zero (denom_inv_algebraMap_dvd p) h0),
      mul_zero]
  -- otherwise split `(a, b)` at a root `r` and factor it out: `p = (X - C r) ^ m * g`
  push Not at hroot
  obtain ⟨r, ⟨har, hrb⟩, hr⟩ := hroot
  obtain ⟨g, hpg, hg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 r
  have hm : 0 < rootMultiplicity r p := (rootMultiplicity_pos hp0).mpr hr
  generalize rootMultiplicity r p = m at hpg hm
  subst hpg
  have hgr : g.eval r ≠ 0 := fun h => hg (dvd_iff_isRoot.mpr h)
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgr
  have hga : g.eval a ≠ 0 := by rintro h; simp [h] at ha
  have hgb : g.eval b ≠ 0 := by rintro h; simp [h] at hb
  have hdeg : g.natDegree < n := by
    rw [← hn, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) hg0, natDegree_pow,
      natDegree_X_sub_C]
    lia
  -- the sign of `(x - r) ^ m` on each side of `r`
  have hlt {x : ℝ} (hx : x < r) :
      sign (((X - C r) ^ m).eval x) = if Odd m then -1 else 1 := by
    rw [eval_pow, eval_sub, eval_X, eval_C]
    split_ifs with hodd
    · exact sign_neg (hodd.pow_neg (sub_neg.mpr hx))
    · exact sign_pos ((Nat.not_odd_iff_even.mp hodd).pow_pos (sub_ne_zero.mpr hx.ne))
  have hgt {x : ℝ} (hx : r < x) : sign (((X - C r) ^ m).eval x) = 1 := by
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact sign_pos (pow_pos (sub_pos.mpr hx) m)
  -- `1 / p = (1 / g) / (X - C r) ^ m`, so on each side of `r` the Cauchy index of `1 / p` is
  -- that of `1 / g` up to this sign
  have hfg : ((X - C r) ^ m * g).toRatFunc⁻¹ =
      g.toRatFunc⁻¹ / ((X - C r) ^ m).toRatFunc := by
    unfold toRatFunc
    rw [map_mul, mul_inv, div_eq_mul_inv, mul_comm]
  have hleft := cauchyIndex_div_toRatFunc (a := a) (b := r) g.toRatFunc⁻¹
    (s := if Odd m then -1 else 1) (by split_ifs <;> decide) fun x hx => hlt hx.2
  have hright := cauchyIndex_div_toRatFunc (a := r) (b := b) g.toRatFunc⁻¹
    one_ne_zero fun x hx => hgt hx.1
  -- at `r`, the jump is `sign (g.eval r)` if `m` is odd and `0` otherwise
  have hjump : jump ((X - C r) ^ m * g).toRatFunc⁻¹ r =
      if Odd m then (sign (g.eval r) : ℤ) else 0 := by
    rw [jump_inv_toRatFunc, rootMultiplicity_mul hp0, rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero hgr, add_zero, signRight_mul, signRight_X_sub_C_pow,
      signRight_of_eval_ne_zero hgr, one_mul]
  have ihl := ih _ hdeg har.le hga hgr rfl
  have ihr := ih _ hdeg hrb.le hgr hgb rfl
  rw [← cauchyIndex_add_jump_add_cauchyIndex _ ⟨har, hrb⟩, hjump, hfg, hleft, hright, eval_mul,
    eval_mul, sign_mul, sign_mul, hlt har, hgt hrb]
  split_ifs <;> simp only [coe_neg, coe_one, neg_mul, one_mul] <;> linarith

/-- The Cauchy indices of `f` and `1 / f` on `(a, b)` add up to half the change of sign of
`f.num * f.denom` (equivalently, of `f`) between `a` and `b`. -/
theorem two_mul_cauchyIndex_add_cauchyIndex_inv {f : ℝ⟮X⟯} {a b : ℝ} (hab : a ≤ b)
    (hna : f.num.eval a ≠ 0) (hda : f.denom.eval a ≠ 0)
    (hnb : f.num.eval b ≠ 0) (hdb : f.denom.eval b ≠ 0) :
    2 * (cauchyIndex f a b + cauchyIndex f⁻¹ a b) =
      sign ((f.num * f.denom).eval b) - sign ((f.num * f.denom).eval a) := by
  rw [← Pi.add_apply, ← Pi.add_apply, cauchyIndex_add_cauchyIndex_inv]
  exact two_mul_cauchyIndex_inv_toRatFunc hab (by simp [hna, hda]) (by simp [hnb, hdb])

/-- The Cauchy indices of `q / p` and `p / q` on `(a, b)` add up to half the change of sign of
`p * q` between `a` and `b`, for any polynomials `p` and `q` not vanishing at `a` and `b`. -/
theorem two_mul_cauchyIndex_div_add_cauchyIndex_div {p q : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hpa : p.eval a ≠ 0) (hqa : q.eval a ≠ 0)
    (hpb : p.eval b ≠ 0) (hqb : q.eval b ≠ 0) :
    2 * (cauchyIndex (q.toRatFunc / p.toRatFunc) a b +
      cauchyIndex (p.toRatFunc / q.toRatFunc) a b) =
      sign ((p * q).eval b) - sign ((p * q).eval a) := by
  rw [← Pi.add_apply, ← Pi.add_apply, cauchyIndex_div_add_cauchyIndex_div]
  exact two_mul_cauchyIndex_inv_toRatFunc hab (by simp [hpa, hqa]) (by simp [hpb, hqb])

end Real

end RatFunc
