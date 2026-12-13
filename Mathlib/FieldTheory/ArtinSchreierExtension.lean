/-
Copyright (c) 2026 Kiran S. Kedlaya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kiran S. Kedlaya
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.IsAdjoinRoot

/-!
# Artin-Schreier Extensions

Let `K` be a field of prime characteristic `p`. Artin-Schreier theory classifies finite extensions
of `K` whose Galois group is cyclic of order `p`: they are obtained by adjoining a single root of a
polynomial of the form `X ^ p - X - C a` for some `a` in `K`.

## Main definitions

* `Polynomial.artinSchreier a`: the polynomial `X ^ p - X - C a`.

TODO: extend to finite extensions whose Galois group is cyclic of order `p^n` (Artin-Schreier-Witt
theory).
-/

public section

namespace Polynomial

section CommRing

variable {F : Type*} [CommRing F]

/--
The Artin-Schreier polynomial defined by an element `a` of a ring `F` of exponential characteristic
`p` is `X ^ p - X - C a`.
-/
noncomputable def artinSchreier (a : F) : Polynomial F := X ^ ringExpChar F - X - C a

section ExpChar

variable (p : ℕ) [ExpChar F p]

lemma artinSchreier_def (a : F) :
    artinSchreier a = X ^ p - X - C a := by simp [artinSchreier, ringExpChar.eq F p]

lemma map_artinSchreier (a : F) {K : Type*} [CommRing K] [ExpChar K p] (f : F →+* K) :
    (artinSchreier a).map f = artinSchreier (f a) := by
  simp [artinSchreier_def p]

include p in
lemma taylor_artinSchreier (a c : F) :
    (artinSchreier a).taylor c = artinSchreier (-(artinSchreier a).eval c) := by
  simp_rw [artinSchreier_def p]
  rcases expChar_is_prime_or_one F p with hp | rfl
  · simp [add_pow_expChar]
    ring
  · simp

include p in
lemma splits_artinSchreier {a c : F} (hr : (artinSchreier a).IsRoot c) :
    Splits (artinSchreier a) := by
  rw [← splits_taylor_iff c, taylor_artinSchreier p, hr, artinSchreier_def p]
  simpa using splits_X_pow_char_sub_X F p

end ExpChar

section CharP

variable (p : ℕ) [CharP F p] [hp : Fact p.Prime]

lemma isMonicOfDegree_artinSchreier (a : F) : (artinSchreier a).IsMonicOfDegree p := by
  have h1 := hp.elim.one_lt
  have : Nontrivial F := CharP.nontrivial_of_char_ne_one h1.ne'
  rw [artinSchreier_def p]
  constructor
  · compute_degree <;> grind [one_ne_zero]
  · monicity <;> grind

lemma natDegree_artinSchreier (a : F) : (artinSchreier a).natDegree = p :=
  (isMonicOfDegree_artinSchreier ..).natDegree_eq

include p in
lemma Monic.artinSchreier (a : F) : (artinSchreier a).Monic :=
  (isMonicOfDegree_artinSchreier ..).monic

include p in
lemma artinSchreier_ne_zero [Nontrivial F] (a : F) : artinSchreier a ≠ 0 :=
  (Monic.artinSchreier p a).ne_zero

end CharP

end CommRing

section Field

variable {F : Type*} [Field F] (p : ℕ) [ExpChar F p]

open AdjoinRoot Multiset Polynomial

lemma irreducible_artinSchreier [hp : Fact p.Prime]
    {a : F} (hr : (artinSchreier a).roots = 0) : Irreducible (artinSchreier a) := by
  have : CharP F p := (expChar_prime_iff F Fact.out).mp inferInstance
  have ⟨hdeg, hmon⟩ := isMonicOfDegree_artinSchreier p a
  have h0 := hmon.ne_zero
  have ⟨b, hb2, hb3⟩ := exists_irreducible_of_natDegree_pos (hdeg ▸ hp.elim.pos)
  have h1 : b.natDegree ≠ 1 := by
    contrapose! hr
    have ⟨x, hx⟩ := exists_root_of_natDegree_eq_one hr
    exact ne_zero_iff_exists_mem.mpr ⟨x, (mem_roots h0).mpr (hx.dvd hb3)⟩
  have h2 : b.natDegree ∣ (artinSchreier a).natDegree := by
    refine dvd_natDegree_of_monic_of_irreducible _ _ fun c hc0 hc hc1 ↦ ?_
    have := Fact.mk hc
    apply (AdjoinRoot.isAdjoinRootMonic _ hc0).finrank ▸ hb2.natDegree_dvd_finrank
    have : ExpChar (AdjoinRoot c) p := (Algebra.expChar_iff F _ p).mp ‹ExpChar F p›
    have hm0 : (artinSchreier a).map (of c) ≠ 0 := map_ne_zero h0
    have hdiv := map_dvd (of c) hb3
    have hc := IsRoot.dvd (isRoot_root c) (map_dvd (of c) hc1)
    rw [map_artinSchreier p] at hm0 hdiv hc
    exact (splits_artinSchreier p hc).of_dvd hm0 hdiv
  grind [associated_of_dvd_of_natDegree_le, <= Associated.irreducible, Nat.dvd_prime, fact_iff]

lemma irreducible_or_splits_artinSchreier (a : F) :
    Irreducible (artinSchreier a) ∨ Splits (artinSchreier a) := by
  let p := ringExpChar F
  rcases empty_or_exists_mem (artinSchreier a).roots with h | ⟨c, hc⟩; swap
  · exact Or.inr (splits_artinSchreier p (isRoot_of_mem_roots hc))
  rcases expChar_is_prime_or_one F p with hp | hp1
  · have := Fact.mk hp
    exact Or.inl (irreducible_artinSchreier p h)
  · simp [artinSchreier_def p, hp1]

end Field

end Polynomial
