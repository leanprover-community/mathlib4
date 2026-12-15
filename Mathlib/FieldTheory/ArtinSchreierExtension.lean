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

include p in
lemma splits_map_artinSchreier {K : Type*} [CommRing K] [Algebra F K]
    {a : F} {x : K} (hx : aeval x (artinSchreier a) = 0) :
    ((artinSchreier a).map (algebraMap F K)).Splits := by
  cases subsingleton_or_nontrivial K
  · exact splits_of_subsingleton _
  · rcases ‹ExpChar F p› with _ | hp
    · simp [artinSchreier_def 1]
    · have := Fact.mk hp
      have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr <| by
        rw [← map_natCast (algebraMap F K), CharP.cast_eq_zero, map_zero]
      rw [← eval_map_algebraMap] at hx
      rw [map_artinSchreier p] at hx ⊢
      exact splits_artinSchreier p hx

variable [hp : Fact p.Prime]

lemma isMonicOfDegree_artinSchreier (a : F) : (artinSchreier a).IsMonicOfDegree p := by
  have h1 := hp.elim.one_lt
  have : CharP F p := (expChar_prime_iff F Fact.out).mp inferInstance
  have : Nontrivial F := CharP.nontrivial_of_char_ne_one h1.ne'
  rw [artinSchreier_def p]
  constructor
  · compute_degree <;> grind [one_ne_zero]
  · monicity <;> grind

lemma natDegree_artinSchreier (a : F) : (artinSchreier a).natDegree = p :=
  (isMonicOfDegree_artinSchreier p ..).natDegree_eq

include p in
lemma monic_artinSchreier (a : F) : (artinSchreier a).Monic :=
  (isMonicOfDegree_artinSchreier p ..).monic

include p in
lemma artinSchreier_ne_zero (a : F) : artinSchreier a ≠ 0 :=
  have := ExpChar.nontrivial F p
  (monic_artinSchreier p a).ne_zero

end ExpChar

end CommRing

section Field

variable {F : Type*} [Field F] (p : ℕ) [ExpChar F p]

open AdjoinRoot Multiset Polynomial

lemma irreducible_artinSchreier [hp : Fact p.Prime]
    {a : F} (hr : (artinSchreier a).roots = 0) : Irreducible (artinSchreier a) := by
  have hdeg := natDegree_artinSchreier p a
  have h_nezero := artinSchreier_ne_zero p a
  have ⟨b, hb_irr, hb_div⟩ := exists_irreducible_of_natDegree_pos (hdeg ▸ hp.out.pos)
  have : b.natDegree ∣ p := by
    refine hdeg ▸ dvd_natDegree_of_monic_of_irreducible _ _ fun c hcm hc hcf ↦ ?_
    have := Fact.mk hc
    have hx : aeval (root c) (artinSchreier a) = 0 := by rwa [aeval_eq, mk_eq_zero]
    exact (AdjoinRoot.isAdjoinRootMonic c hcm).finrank ▸ hb_irr.natDegree_dvd_finrank
      ((splits_map_artinSchreier p hx).of_dvd (map_ne_zero h_nezero) (map_dvd _ hb_div))
  obtain h | h := (Nat.dvd_prime hp.out).mp this
  · have ⟨x, hx⟩ := exists_root_of_natDegree_eq_one h
    exact ((roots_eq_zero_iff_not_isRoot h_nezero).mp hr x (hx.dvd hb_div)).elim
  · exact (associated_of_dvd_of_natDegree_le hb_div h_nezero (by lia)).irreducible hb_irr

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
