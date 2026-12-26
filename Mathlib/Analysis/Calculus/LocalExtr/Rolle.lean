/-
Copyright (c) 2019 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Anatole Dedecker
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Topology.Order.Rolle

/-!
# Rolle's Theorem

In this file we prove Rolle's Theorem. The theorem says that for a function `f : ℝ → ℝ` such that

* `f` is differentiable on an open interval `(a, b)`, `a < b`;
* `f` is continuous on the corresponding closed interval `[a, b]`;
* `f(a) = f(b)`,

there exists a point `c∈(a, b)` such that `f'(c)=0`.

We prove four versions of this theorem.

* `exists_hasDerivAt_eq_zero` is closest to the statement given above. It assumes that at every
  point `x ∈ (a, b)` function `f` has derivative `f'(x)`, then concludes that `f'(c)=0` for some
  `c∈(a, b)`.
* `exists_deriv_eq_zero` deals with `deriv f` instead of an arbitrary function `f'` and a predicate
  `HasDerivAt`; since we use zero as the "junk" value for `deriv f c`, this version does not
  assume that `f` is differentiable on the open interval.
* `exists_hasDerivAt_eq_zero'` is similar to `exists_hasDerivAt_eq_zero` but instead of assuming
  continuity on the closed interval `[a, b]` it assumes that `f` tends to the same limit as `x`
  tends to `a` from the right and as `x` tends to `b` from the left.
* `exists_deriv_eq_zero'` relates to `exists_deriv_eq_zero` as `exists_hasDerivAt_eq_zero'`
  relates to `exists_hasDerivAt_eq_zero`.

We also show that on a given interval (or more generally an order-connected set `s`), a
continuous function differentiable on `interior s` has at most one zero more than its derivative:

* `Set.OrdConnected.encard_zero_set_le_hasDerivAt` and `Set.OrdConnected.encard_zero_set_le_deriv`
  compare `{x ∈ s | f x = 0}.encard` with the `encard` of the zeros of `f'` (or `deriv f`) in
  `interior s` plus one.
* `Set.OrdConnected.finite_zero_set_of_hasDerivAt`, `Set.OrdConnected.ncard_zero_set_le_hasDerivAt`,
  and the corresponding `deriv` and `ℝ` versions deduce finiteness and `Set.ncard` bounds when the
  derivative has finitely many zeros.

## References

* [Rolle's Theorem](https://en.wikipedia.org/wiki/Rolle's_theorem);

## Tags

local extremum, Rolle's Theorem
-/

public section

open Set Filter

open scoped Topology

variable {f f' : ℝ → ℝ} {a b l : ℝ}

/-- **Rolle's Theorem** `HasDerivAt` version -/
theorem exists_hasDerivAt_eq_zero (hab : a < b) (hfc : ContinuousOn f (Icc a b)) (hfI : f a = f b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) : ∃ c ∈ Ioo a b, f' c = 0 :=
  let ⟨c, cmem, hc⟩ := exists_isLocalExtr_Ioo hab hfc hfI
  ⟨c, cmem, hc.hasDerivAt_eq_zero <| hff' c cmem⟩

/-- **Rolle's Theorem** `deriv` version -/
@[wikidata Q193286]
theorem exists_deriv_eq_zero (hab : a < b) (hfc : ContinuousOn f (Icc a b)) (hfI : f a = f b) :
    ∃ c ∈ Ioo a b, deriv f c = 0 :=
  let ⟨c, cmem, hc⟩ := exists_isLocalExtr_Ioo hab hfc hfI
  ⟨c, cmem, hc.deriv_eq_zero⟩

/-- **Rolle's Theorem**, a version for a function on an open interval: if `f` has derivative `f'`
on `(a, b)` and has the same limit `l` at `𝓝[>] a` and `𝓝[<] b`, then `f' c = 0`
for some `c ∈ (a, b)`. -/
theorem exists_hasDerivAt_eq_zero' (hab : a < b) (hfa : Tendsto f (𝓝[>] a) (𝓝 l))
    (hfb : Tendsto f (𝓝[<] b) (𝓝 l)) (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo a b, f' c = 0 :=
  let ⟨c, cmem, hc⟩ := exists_isLocalExtr_Ioo_of_tendsto hab
    (fun x hx ↦ (hff' x hx).continuousAt.continuousWithinAt) hfa hfb
  ⟨c, cmem, hc.hasDerivAt_eq_zero <| hff' c cmem⟩

/-- **Rolle's Theorem**, a version for a function on an open interval: if `f` has the same limit
`l` at `𝓝[>] a` and `𝓝[<] b`, then `deriv f c = 0` for some `c ∈ (a, b)`. This version
does not require differentiability of `f` because we define `deriv f c = 0` whenever `f` is not
differentiable at `c`. -/
theorem exists_deriv_eq_zero' (hab : a < b) (hfa : Tendsto f (𝓝[>] a) (𝓝 l))
    (hfb : Tendsto f (𝓝[<] b) (𝓝 l)) : ∃ c ∈ Ioo a b, deriv f c = 0 := by
  by_cases! h : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x
  · exact exists_hasDerivAt_eq_zero' hab hfa hfb fun x hx => (h x hx).hasDerivAt
  · obtain ⟨c, hc, hcdiff⟩ : ∃ x ∈ Ioo a b, ¬DifferentiableAt ℝ f x := h
    exact ⟨c, hc, deriv_zero_of_not_differentiableAt hcdiff⟩

section ZeroCounting

private lemma encard_zero_set_le_of_rolle {f g : ℝ → ℝ} {s : Set ℝ} (hs : s.OrdConnected)
    (hrolle : ∀ x ∈ s, ∀ y ∈ s, x < y → f x = 0 → f y = 0 → ∃ z ∈ Ioo x y, g z = 0) :
    {x ∈ s | f x = 0}.encard ≤ {x ∈ interior s | g x = 0}.encard + 1 := by
  by_cases hfin : {x ∈ interior s | g x = 0}.Finite
  · have hle : ∀ t : Finset ℝ, (t : Set ℝ) ⊆ {x ∈ s | f x = 0} →
        t.card ≤ hfin.toFinset.card + 1 := by
      intro t ht
      refine Finset.card_le_of_interleaved fun x hx y hy hxy _ ↦ ?_
      have hx' := ht hx
      have hy' := ht hy
      have hIoo : Ioo x y ⊆ interior s :=
        interior_maximal (Ioo_subset_Icc_self.trans (hs.out hx'.1 hy'.1)) isOpen_Ioo
      obtain ⟨z, hz, hgz⟩ := hrolle x hx'.1 y hy'.1 hxy hx'.2 hy'.2
      exact ⟨z, hfin.mem_toFinset.mpr ⟨hIoo hz, hgz⟩, hz.1, hz.2⟩
    have hZfin : {x ∈ s | f x = 0}.Finite := by
      by_contra hinf
      obtain ⟨t, ht, hcard⟩ :=
        (Set.not_finite.mp hinf).exists_subset_card_eq (hfin.toFinset.card + 2)
      have := hle t ht
      omega
    rw [hZfin.encard_eq_coe_toFinset_card, hfin.encard_eq_coe_toFinset_card]
    exact_mod_cast hle hZfin.toFinset (by simp)
  · rw [Set.Infinite.encard_eq hfin, top_add]
    exact le_top

/-- On an order-connected set `s`, a continuous function with derivative `f'` on `interior s` has
at most one zero more in `s` than `f'` has in `interior s`, measured using `Set.encard`. -/
theorem Set.OrdConnected.encard_zero_set_le_hasDerivAt {s : Set ℝ} (hs : s.OrdConnected)
    (hfc : ContinuousOn f s) (hff' : ∀ x ∈ interior s, HasDerivAt f (f' x) x) :
    {x ∈ s | f x = 0}.encard ≤ {x ∈ interior s | f' x = 0}.encard + 1 :=
  encard_zero_set_le_of_rolle hs fun _ hx _ hy hxy hfx hfy ↦
    exists_hasDerivAt_eq_zero hxy (hfc.mono (hs.out hx hy)) (hfx.trans hfy.symm)
      fun z hz ↦ hff' z (interior_maximal (Ioo_subset_Icc_self.trans (hs.out hx hy)) isOpen_Ioo hz)

/-- On an order-connected set `s`, a continuous function has at most one zero more in `s` than
`deriv f` has in `interior s`, measured using `Set.encard`. -/
theorem Set.OrdConnected.encard_zero_set_le_deriv {s : Set ℝ} (hs : s.OrdConnected)
    (hfc : ContinuousOn f s) :
    {x ∈ s | f x = 0}.encard ≤ {x ∈ interior s | deriv f x = 0}.encard + 1 :=
  encard_zero_set_le_of_rolle hs fun _ hx _ hy hxy hfx hfy ↦
    exists_deriv_eq_zero hxy (hfc.mono (hs.out hx hy)) (hfx.trans hfy.symm)

private lemma finite_of_encard_le_add_one {A B : Set ℝ} (hle : A.encard ≤ B.encard + 1)
    (hB : B.Finite) : A.Finite :=
  Set.encard_lt_top_iff.mp <| hle.trans_lt (WithTop.add_lt_top.mpr ⟨hB.encard_lt_top,
    WithTop.one_lt_top⟩)

private lemma ncard_le_of_encard_le_add_one {A B : Set ℝ} (hle : A.encard ≤ B.encard + 1)
    (hB : B.Finite) : A.ncard ≤ B.ncard + 1 := by
  have hA := finite_of_encard_le_add_one hle hB
  exact ENat.natCast_le_natCast.mp <| by
    simpa only [Nat.cast_add, Nat.cast_one, hA.cast_ncard_eq, hB.cast_ncard_eq] using hle

/-- If `f` is continuous on an order-connected set `s`, has derivative `f'` on `interior s`, and
`f'` has finitely many zeros in `interior s`, then `f` has finitely many zeros in `s`. -/
theorem Set.OrdConnected.finite_zero_set_of_hasDerivAt {s : Set ℝ} (hs : s.OrdConnected)
    (hfc : ContinuousOn f s) (hff' : ∀ x ∈ interior s, HasDerivAt f (f' x) x)
    (hfin : {x ∈ interior s | f' x = 0}.Finite) :
    {x ∈ s | f x = 0}.Finite :=
  finite_of_encard_le_add_one (hs.encard_zero_set_le_hasDerivAt hfc hff') hfin

/-- On an order-connected set `s`, if `f` is continuous on `s`, has derivative `f'` on
`interior s`, and `f'` has finitely many zeros in `interior s`, then `f` has at most one zero
more in `s` than `f'` has in `interior s`. -/
theorem Set.OrdConnected.ncard_zero_set_le_hasDerivAt {s : Set ℝ} (hs : s.OrdConnected)
    (hfc : ContinuousOn f s) (hff' : ∀ x ∈ interior s, HasDerivAt f (f' x) x)
    (hfin : {x ∈ interior s | f' x = 0}.Finite) :
    {x ∈ s | f x = 0}.ncard ≤ {x ∈ interior s | f' x = 0}.ncard + 1 :=
  ncard_le_of_encard_le_add_one (hs.encard_zero_set_le_hasDerivAt hfc hff') hfin

/-- If `f` is continuous on an order-connected set `s` and `deriv f` has finitely many zeros in
`interior s`, then `f` has finitely many zeros in `s`. -/
theorem Set.OrdConnected.finite_zero_set_of_deriv {s : Set ℝ} (hs : s.OrdConnected)
    (hfc : ContinuousOn f s) (hfin : {x ∈ interior s | deriv f x = 0}.Finite) :
    {x ∈ s | f x = 0}.Finite :=
  finite_of_encard_le_add_one (hs.encard_zero_set_le_deriv hfc) hfin

/-- On an order-connected set `s`, if `f` is continuous on `s` and `deriv f` has finitely many
zeros in `interior s`, then `f` has at most one zero more in `s` than `deriv f` has in
`interior s`. -/
theorem Set.OrdConnected.ncard_zero_set_le_deriv {s : Set ℝ} (hs : s.OrdConnected)
    (hfc : ContinuousOn f s) (hfin : {x ∈ interior s | deriv f x = 0}.Finite) :
    {x ∈ s | f x = 0}.ncard ≤ {x ∈ interior s | deriv f x = 0}.ncard + 1 :=
  ncard_le_of_encard_le_add_one (hs.encard_zero_set_le_deriv hfc) hfin

/-- On `ℝ`, a function with derivative `f'` everywhere has at most one zero more than `f'`,
measured using `Set.encard`. -/
theorem encard_zero_set_le_hasDerivAt (hff' : ∀ x, HasDerivAt f (f' x) x) :
    {x | f x = 0}.encard ≤ {x | f' x = 0}.encard + 1 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hff' x).continuousAt
  simpa using ordConnected_univ.encard_zero_set_le_hasDerivAt hcont.continuousOn
    fun x _ ↦ hff' x

/-- On `ℝ`, a continuous function has at most one zero more than `deriv f`, measured using
`Set.encard`. -/
theorem encard_zero_set_le_deriv (hf : Continuous f) :
    {x | f x = 0}.encard ≤ {x | deriv f x = 0}.encard + 1 := by
  simpa using ordConnected_univ.encard_zero_set_le_deriv hf.continuousOn

/-- If `f` has derivative `f'` everywhere and `f'` has finitely many zeros, then `f` has finitely
many zeros. -/
theorem finite_zero_set_of_hasDerivAt (hff' : ∀ x, HasDerivAt f (f' x) x)
    (hfin : {x | f' x = 0}.Finite) :
    {x | f x = 0}.Finite :=
  finite_of_encard_le_add_one (encard_zero_set_le_hasDerivAt hff') hfin

/-- On `ℝ`, if `f` has derivative `f'` everywhere and `f'` has finitely many zeros, then `f` has at
most one zero more than `f'`. -/
theorem ncard_zero_set_le_hasDerivAt (hff' : ∀ x, HasDerivAt f (f' x) x)
    (hfin : {x | f' x = 0}.Finite) :
    {x | f x = 0}.ncard ≤ {x | f' x = 0}.ncard + 1 :=
  ncard_le_of_encard_le_add_one (encard_zero_set_le_hasDerivAt hff') hfin

/-- If `f` is continuous on `ℝ` and `deriv f` has finitely many zeros, then `f` has finitely many
zeros. -/
theorem finite_zero_set_of_deriv (hf : Continuous f) (hfin : {x | deriv f x = 0}.Finite) :
    {x | f x = 0}.Finite :=
  finite_of_encard_le_add_one (encard_zero_set_le_deriv hf) hfin

/-- On `ℝ`, if `f` is continuous and `deriv f` has finitely many zeros, then `f` has at most one
zero more than `deriv f`. -/
theorem ncard_zero_set_le_deriv (hf : Continuous f) (hfin : {x | deriv f x = 0}.Finite) :
    {x | f x = 0}.ncard ≤ {x | deriv f x = 0}.ncard + 1 :=
  ncard_le_of_encard_le_add_one (encard_zero_set_le_deriv hf) hfin

end ZeroCounting
