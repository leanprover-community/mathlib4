/-
Copyright (c) 2026 Kiran S. Kedlaya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kiran S. Kedlaya
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Galois.Basic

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

variable {R : Type*} [CommRing R]

/--
The Artin-Schreier polynomial defined by an element `a` of a ring `F` of exponential characteristic
`p` is `X ^ p - X - C a`.
-/
noncomputable def artinSchreier (a : R) : Polynomial R := X ^ ringExpChar R - X - C a

section ExpChar

variable (p : ℕ) [ExpChar R p]

lemma artinSchreier_def (a : R) :
    artinSchreier a = X ^ p - X - C a := by simp [artinSchreier, ringExpChar.eq R p]

lemma map_artinSchreier (a : R) {K : Type*} [CommRing K] [ExpChar K p] (f : R →+* K) :
    (artinSchreier a).map f = artinSchreier (f a) := by
  simp [artinSchreier_def p]

include p in
lemma taylor_artinSchreier (a c : R) :
    (artinSchreier a).taylor c = artinSchreier (-(artinSchreier a).eval c) := by
  simp_rw [artinSchreier_def p]
  rcases expChar_is_prime_or_one R p with hp | rfl
  · simp [add_pow_expChar]
    ring
  · simp

include p in
lemma splits_artinSchreier {a c : R} (hr : (artinSchreier a).IsRoot c) :
    Splits (artinSchreier a) := by
  rw [← splits_taylor_iff c, taylor_artinSchreier p, hr, artinSchreier_def p]
  simpa using splits_X_pow_char_sub_X R p

include p in
lemma splits_map_artinSchreier {K : Type*} [CommRing K] [Algebra R K]
    {a : R} {x : K} (hx : aeval x (artinSchreier a) = 0) :
    ((artinSchreier a).map (algebraMap R K)).Splits := by
  nontriviality K
  rcases ‹ExpChar R p› with _ | hp
  · simp [artinSchreier_def 1]
  · have := Fact.mk hp
    have := CharP.of_ringHom_of_ne_zero
      ((algebraMap R K).comp (ZMod.castHom rfl.dvd R)) p hp.ne_zero
    rw [← eval_map_algebraMap] at hx
    rw [map_artinSchreier p] at hx ⊢
    exact splits_artinSchreier p hx

variable [hp : Fact p.Prime]

lemma isMonicOfDegree_artinSchreier (a : R) : (artinSchreier a).IsMonicOfDegree p := by
  have h1 := hp.elim.one_lt
  have := ExpChar.nontrivial R p
  rw [artinSchreier_def p]
  constructor
  · compute_degree <;> grind [one_ne_zero]
  · monicity <;> grind

lemma natDegree_artinSchreier (a : R) : (artinSchreier a).natDegree = p :=
  (isMonicOfDegree_artinSchreier p ..).natDegree_eq

include p in
lemma monic_artinSchreier (a : R) : (artinSchreier a).Monic :=
  (isMonicOfDegree_artinSchreier p ..).monic

include p in
lemma artinSchreier_ne_zero (a : R) : artinSchreier a ≠ 0 :=
  have := ExpChar.nontrivial R p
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

section Lemmas

open Finset

private
lemma generator_of_charP {F : Type u} {K : Type u} {p : ℕ} [Field F] [CharP F p] [Field K]
    [Algebra F K] [IsGalois F K] [hp : Fact p.Prime] (hrank : Module.finrank F K = p)
    (g : Gal(K/F)) (h_gen : Subgroup.zpowers g = ⊤) : ∃ z : K, g z = z - 1 := by
  let := FiniteDimensional.of_finrank_pos (hp.elim.pos.trans_eq hrank.symm)
  have := (Algebra.charP_iff F K p).mp ‹CharP F p›
  have h_ord := (IsGalois.card_aut_eq_finrank F K).trans hrank
  obtain ⟨y, hy⟩ := Algebra.trace_surjective F K 1
  let rp := Finset.range p
  use ∑ i : rp, (g ^ (i : ℕ)) y * i
  have hz1 : ∑ i : rp, (g ^ (i + 1 : ℕ)) y * (i + 1) = ∑ i : rp, (g ^ (i : ℕ)) y * i := by
    let f := fun (i : ℕ) ↦ (g ^ i) y * i
    have hp1 : p - 1 + 1 = p := Nat.succ_pred_prime hp.elim
    calc
    _ = ∑ i : rp, f (i + 1) := by simp [f]
    _ = ∑ i ∈ rp, f (i + 1) := (sum_subtype rp (fun _ ↦ Iff.of_eq rfl) fun i ↦ f (i + 1)).symm
    _ = ∑ i ∈ rp, f i := by subst rp f; rw [← hp1, sum_range_succ, sum_range_succ']; simp [hp1]
    _ = _ := sum_subtype rp (fun _ ↦ Iff.of_eq rfl) f
  have hz2 : ∑ i : rp, (g ^ (i + 1 : ℕ)) y = ∑ σ : Gal(K/F), σ y := by
    let f := fun (i : rp) ↦ g ^ (i + 1 : ℕ)
    refine sum_bijective f ?_ (by simp) fun _ _ ↦ rfl
    refine (Nat.bijective_iff_injective_and_card f).mpr
      ⟨fun a b h ↦ ?_, by rw [h_ord, Nat.card_eq_finsetCard rp, card_range p]⟩
    rw [pow_eq_pow_iff_modEq, Nat.ModEq.add_iff_right rfl, ← pow_eq_pow_iff_modEq, pow_inj_mod,
      orderOf_eq_card_of_zpowers_eq_top h_gen, h_ord] at h
    repeat rw [Nat.mod_eq_of_lt (by grind)] at h
    simpa using h
  calc
  _ = ∑ i : rp, g ((g ^ (i : ℕ)) y * i) := map_finsetSum ..
  _ = ∑ i : rp, (g ^ (i + 1 : ℕ)) y * i := by simp [pow_succ' g]
  _ = ∑ i : rp, ((g ^ (i + 1 : ℕ)) y * (i + 1) - (g ^ (i + 1 : ℕ)) y) := by grind only
  _ = _ := by rw [sum_sub_distrib, hz1, hz2, ← trace_eq_sum_automorphisms, hy, map_one]

end Lemmas

lemma Polynomial.IsSplittingField.subfield_eq_top {K : Type u} {L : Type u} [Field K]
    [Field L] [Algebra K L] {f : Polynomial K} [IsSplittingField K L f]
    {E : IntermediateField K L} (h1 : IsSplittingField K E f) : E = ⊤ := by
  rw [← IntermediateField.finrank_eq_one_iff_eq_top, ← finrank_top,
    ← subalgebra_top_finrank_eq_submodule_top_finrank, Subalgebra.finrank_eq_one_iff,
    ← IsSplittingField.splits_iff L (f.map (algebraMap K E))]
  exact h1.splits

open Field IntermediateField minpoly Polynomial

variable {F : Type u} {K : Type u} {p : ℕ} [Field F] [ExpChar F p] [Field K] [Algebra F K]
  [hp : Fact p.Prime]

lemma artinSchreierPoly_adjoin (a : F) (z : K) (h : z ∈ (artinSchreierPoly a).rootSet K) :
    IsSplittingField F F⟮z⟯ (artinSchreierPoly a) := by
  let p := ringExpChar F
  have splits : ((artinSchreierPoly a).map (algebraMap F F⟮z⟯)).Splits := by
    rw [artinSchreierPoly_map p a]
    refine artinSchreierPoly_splits ?_ (c := ⟨z, mem_adjoin_simple_self F z⟩)
    apply isRoot_of_eval₂_map_eq_zero (FaithfulSMul.algebraMap_injective ↥F⟮z⟯ K)
    rw [IntermediateField.algebraMap_apply, eval₂_eq_eval_map, ← artinSchreierPoly_map p a,
      Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    simpa using (mem_rootSet.mp h).2
  refine isSplittingField_iff.mpr ⟨splits, ge_antisymm_iff.mpr ⟨?_,
    adjoin_simple_le_iff.mpr (mem_adjoin_of_mem F h)⟩⟩
  rw [adjoin_le_iff, Set.subset_def, ← splits.image_rootSet_algebraMap]
  exact fun x ⟨y, _, hy⟩ ↦ by simp [← hy]

theorem isCyclic_charP_tfae :
    [Module.finrank F K = p ∧ IsGalois F K,
    ∃ a : F, Irreducible (artinSchreierPoly a) ∧ IsSplittingField F K (artinSchreierPoly a),
    ∃ α ∉ (⊥ : IntermediateField F K), α ^ p - α ∈ (⊥ : IntermediateField F K) ∧ F⟮α⟯ = ⊤,
    ∃ a : F, ∃ α : K, minpoly F α = artinSchreierPoly a ∧ F⟮α⟯ = ⊤,
    ∃ a : F, Nonempty (IsAdjoinRootMonic K (artinSchreierPoly a))].TFAE := by
  have : CharP F p := (expChar_prime_iff F hp.elim).mp ‹ExpChar F p›
  have := (Algebra.charP_iff F K p).mp ‹CharP F p›
  have ha := fun (a : F) ↦ artinSchreierPoly_isMonicOfDegree p a
  tfae_have 1 → 3 := by
    intro ⟨hrank, hgal⟩
    let := FiniteDimensional.of_finrank_pos (hp.elim.pos.trans_eq hrank.symm)
    have h_ord := (hgal.card_aut_eq_finrank F K).trans hrank
    obtain ⟨g, h_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card h_ord)
    obtain ⟨z, hgz⟩ := generator_of_charP hrank g h_gen
    have hz := (hgal.mem_bot_iff_fixed z).mp.mt (by grind)
    refine ⟨z, ⟨hz, (hgal.mem_bot_iff_fixed _).mpr (fun γ ↦ ?_),
      (primitive_element_iff_minpoly_natDegree_eq F z).mpr (Eq.symm ?_)⟩⟩
    · obtain ⟨n, rfl⟩ : ∃ n, g ^ n = γ := Subgroup.mem_zpowers_iff.mp (by simp [h_gen])
      simpa [← AlgEquiv.smul_def] using MulAction.mem_fixedBy_zpow (by simp [hgz, sub_pow_char]) n
    · simpa [hrank, ← hp.elim.dvd_iff_eq (natDegree_eq_one_iff.mp.mt hz)] using
        degree_dvd (Algebra.IsIntegral.isIntegral z (R := F))
  tfae_have 3 → 4 := by
    refine fun ⟨z, hz, ⟨a, _⟩, htop⟩ ↦ ⟨a, z, ?_, htop⟩
    set f := artinSchreierPoly a with hf
    have heval : f.aeval z = 0 := by rw [hf, artinSchreierPoly_def p]; aesop
    refine (eq_of_irreducible_of_monic ?_ heval (ha a).2).symm
    contrapose hz
    have splits := (artinSchreierPoly_irreducible_or_splits a).resolve_left hz
    rw [← mem_rootSet_of_ne (ha a).ne_zero,
      ← Splits.image_rootSet_algebraMap (A := F) (by simpa using splits)] at heval
    aesop
  tfae_have 4 → 5 := by
    refine fun ⟨a, z, h, htop⟩ ↦ ⟨a, Nonempty.intro ?_⟩
    have h_int : IsIntegral F z := ne_zero_iff.mp (by simpa [h] using (ha a).ne_zero)
    simpa [← h] using IsAdjoinRootMonic.mkOfPrimitiveElement h_int htop
  tfae_have 5 → 2 := by
    refine fun ⟨a, ⟨h1, h2⟩⟩ ↦ ⟨a, ?_⟩
    have heval := h1.aeval_root_self
    refine ⟨h1.irreducible, isSplittingField_iff_intermediateField.mpr ⟨?_, ?_⟩⟩
    · rw [← eval_map_algebraMap, ← IsRoot.def] at heval
      rw [artinSchreierPoly_map p a] at heval ⊢
      exact artinSchreierPoly_splits heval
    · rw [adjoin_eq_top_iff_of_isAlgebraic (fun _ ↦ isAlgebraic_of_mem_rootSet),
        eq_top_iff, ← h1.adjoin_root_eq_top, Algebra.adjoin_le_iff,
        Set.singleton_subset_iff, SetLike.mem_coe]
      exact Algebra.mem_adjoin_of_mem (h2.mem_rootSet.mpr heval)
  tfae_have 2 → 1 := by
    refine fun ⟨a, h1, h2⟩ ↦ ⟨Eq.symm ?_, IsGalois.of_separable_splitting_field
      ((separable_iff_derivative_ne_zero h1).mpr
      (by simp [artinSchreierPoly_def p, derivative_pow]))⟩
    have : FiniteDimensional F K := h2.finiteDimensional
    set f := artinSchreierPoly a with hf
    have hd : (f.map (algebraMap F K)).degree ≠ 0 := by
      simpa [degree_map] using (degree_eq_iff_natDegree_eq (ha a).ne_zero).mp.mt
        ((ha a).1.trans_ne hp.elim.ne_zero)
    set z := rootOfSplits h2.splits hd with hz
    have heval : f.aeval z = 0 := by simpa using eval_rootOfSplits h2.splits hd
    have splits' := artinSchreierPoly_adjoin a z ((ha a).2.mem_rootSet.mpr heval)
    have := IsSplittingField.subfield_eq_top splits'
    simpa [← (ha a).1, ← hf, eq_of_irreducible_of_monic h1 heval (ha a).2]
        using (primitive_element_iff_minpoly_natDegree_eq F z).mp this
  tfae_finish

lemma Polynomial.taylor_coeff_ge_natDegree {R : Type u} [Semiring R] (r : R) (f : Polynomial R)
    {n : ℕ} (h : f.natDegree ≤ n) : ((taylor r) f).coeff n = f.coeff n := by
  by_cases h0 : f.natDegree = n
  · rw [← h0, coeff_taylor_natDegree]; rfl
  · grind [coeff_eq_zero_of_natDegree_lt, natDegree_taylor]

/- This is the first step towards the Artin-Schreier-Witt construction.
-/
lemma irreducible_artinSchreierPoly_tower {a : F} {x : K} (hx : minpoly F x = artinSchreierPoly a)
    : Irreducible (artinSchreierPoly (algebraMap F F⟮x⟯ a *
      ⟨x, mem_adjoin_simple_self F x⟩ ^ (p - 1))) := by
  have hp := hp.elim
  have : ExpChar F⟮x⟯ p :=
    have : CharP F p := (expChar_prime_iff F hp).mp ‹ExpChar F p›
    have := (Algebra.charP_iff F F⟮x⟯ p).mp ‹CharP F p›
    expChar_prime F⟮x⟯ p
  by_contra h
  have splits := (artinSchreierPoly_irreducible_or_splits _).resolve_left h
  have h_a := artinSchreierPoly_isMonicOfDegree p a
  have hs := fun y : F⟮x⟯ ↦
    have h_a1 := artinSchreierPoly_isMonicOfDegree p y
    (degree_eq_iff_natDegree_eq h_a1.ne_zero).mp.mt (h_a1.1.trans_ne hp.ne_zero)
  set y := rootOfSplits splits (hs _) with hy
  have h_int : IsIntegral F x := ne_zero_iff.mp (by simpa [hx] using h_a.ne_zero)
  obtain ⟨f, h_pb, hf⟩ := (adjoin.powerBasis h_int).exists_eq_aeval y
  rw [adjoin.powerBasis_dim, hx, h_a.1] at h_pb
  have hp1 : 1 < (minpoly F x).natDegree := by simpa [h_a.1, hx] using hp.one_lt
  absurd (irreducible h_int).not_isRoot_of_natDegree_ne_one hp1.ne' (x := f.coeff (p - 1))
  let m := f.map (frobenius F p)
  have hd : m.natDegree = f.natDegree := natDegree_map _
  have h : m.taylor a = f + monomial (p - 1) a := by
    refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt (dvd _ x ?_) ?_)
    · have he : x ^ p = x + algebraMap F K a := by
        simpa [hx, artinSchreierPoly_def p, sub_sub, sub_eq_zero] using minpoly.aeval F x
      have h := congr(algebraMap F⟮x⟯ K $(eval_rootOfSplits splits (hs _)))
      rw [← hy, artinSchreierPoly_def p, ← sub_add_eq_sub_sub] at h
      simp_all [taylor_apply, ← hy, aeval_comp, ← he, m, map_frobenius_expand,
        ← expand_aeval, ← map_expand]
    · compute_degree!
      simp [hx, hd, h_a.1, hp.pos, h_pb]
  have h1 : (m.taylor a).coeff (p - 1) = f.coeff (p - 1) ^ p := by
    rw [taylor_coeff_ge_natDegree a _ (by lia), coeff_map]; rfl
  simp [hx, artinSchreierPoly_def p, ← h1, h]
