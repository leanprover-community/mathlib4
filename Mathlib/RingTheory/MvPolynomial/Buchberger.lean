/-
Copyright (c) 2026 Carlos Eduardo Dias Batista. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlos Eduardo Dias Batista
-/
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! # Buchberger's first criterion

Let `R` be a commutative ring, `σ` a type of indeterminates and `m : MonomialOrder σ`
a monomial ordering on `σ →₀ ℕ`.

When the leading monomials of `f g : MvPolynomial σ R` are coprime, that is when
`m.degree f` and `m.degree g` are disjoint, the S-polynomial of `f` and `g` admits a
`t`-representation with respect to `{f, g}`, with `t` the least common multiple of the
two leading monomials: a combination `h₁ * f + h₂ * g` in which each
`m.degree (hᵢ * ·)` stays strictly below `t`. This is the algebraic content behind the
criterion, which lets Buchberger's algorithm discard such a pair. Neither that consequence
nor the reduction of the S-polynomial to zero is proved here.

## Main results

* `MonomialOrder.sPolynomial_eq_leadingTerm_mul_sub_of_disjoint_degree` :
  the S-polynomial is `lt g * f - lt f * g`.
* `MonomialOrder.sPolynomial_eq_sub_leadingTerm_mul_sub_of_disjoint_degree` :
  the same, with the cofactors of `f` and `g` visible.
* `MonomialOrder.degree_sub_leadingTerm_mul_lt_sup` : each term of that combination has
  degree strictly below the least common multiple of the leading monomials.

## References

* {cite "Becker-Weispfenning1993"}[T. Becker, V. Weispfenning, _Gröbner Bases_]
-/

@[expose] public section

namespace MonomialOrder

open MvPolynomial

open scoped MonomialOrder

variable {σ : Type*} {m : MonomialOrder σ} {R : Type*} [CommRing R]

/-- **Buchberger's first criterion** (the product, or coprimality, criterion).

When the leading monomials of `f` and `g` are coprime, the S-polynomial needs no
auxiliary monomial at all:
$$`sPoly(f,g) = lt(g) * f - lt(f) * g.`

No hypothesis is needed on the leading coefficients, so this holds over any commutative
ring. The coprimality hypothesis is essential: for `f = x ^ 3 - 2 * x * y` and
`g = x ^ 2 * y - 2 * y ^ 2 + x` in the degree-lexicographic order, whose leading
monomials `x ^ 3` and `x ^ 2 * y` share the factor `x ^ 2`, the left side is `-x ^ 2`
while the right side is `-x ^ 4`. -/
lemma sPolynomial_eq_leadingTerm_mul_sub_of_disjoint_degree {f g : MvPolynomial σ R}
    (h : Disjoint (m.degree f) (m.degree g)) :
    m.sPolynomial f g = m.leadingTerm g * f - m.leadingTerm f * g := by
  rw [sPolynomial_def, Finsupp.sup_eq_add_iff_disjoint.mpr h, add_tsub_cancel_left,
    add_tsub_cancel_right]
  rfl

/-- **Buchberger's first criterion**, written so that the cofactors of `f` and `g` are
visible:
$$`sPoly(f,g) = (f - lt(f)) * g - (g - lt(g)) * f.`

In particular `m.sPolynomial f g ∈ Ideal.span {f, g}`. Together with
`MonomialOrder.degree_sub_leadingTerm_mul_lt_sup` this exhibits a `t`-representation of
the S-polynomial with `t = m.degree f ⊔ m.degree g`. -/
lemma sPolynomial_eq_sub_leadingTerm_mul_sub_of_disjoint_degree {f g : MvPolynomial σ R}
    (h : Disjoint (m.degree f) (m.degree g)) :
    m.sPolynomial f g = (f - m.leadingTerm f) * g - (g - m.leadingTerm g) * f := by
  rw [sPolynomial_eq_leadingTerm_mul_sub_of_disjoint_degree h]
  ring

/-- The degree bound that turns
`MonomialOrder.sPolynomial_eq_sub_leadingTerm_mul_sub_of_disjoint_degree` into a
criterion: when the leading monomials of `f` and `g` are coprime, `(f - lt f) * g` has
degree strictly below the least common multiple of the leading monomials, or vanishes.

Applying this to `(f, g)` and to `(g, f)` shows that the combination given by that
identity is a `t`-representation of `m.sPolynomial f g` with
`t = m.degree f ⊔ m.degree g`. -/
lemma degree_sub_leadingTerm_mul_lt_sup {f g : MvPolynomial σ R}
    (h : Disjoint (m.degree f) (m.degree g)) :
    m.degree ((f - m.leadingTerm f) * g) ≺[m] m.degree f ⊔ m.degree g
      ∨ (f - m.leadingTerm f) * g = 0 := by
  by_cases hz : (f - m.leadingTerm f) * g = 0
  · exact Or.inr hz
  refine Or.inl ?_
  have hsf : f - m.leadingTerm f ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hz; exact hz rfl
  have hdf : m.degree f ≠ 0 := m.degree_ne_zero_of_sub_leadingTerm_ne_zero hsf
  calc m.toSyn (m.degree ((f - m.leadingTerm f) * g))
      ≤ m.toSyn (m.degree (f - m.leadingTerm f) + m.degree g) := m.degree_mul_le
    _ < m.toSyn (m.degree f ⊔ m.degree g) := by
        rw [Finsupp.sup_eq_add_iff_disjoint.mpr h, map_add, map_add]
        exact add_lt_add_of_lt_of_le (m.degree_sub_leadingTerm_lt_iff.mpr hdf) le_rfl

end MonomialOrder
