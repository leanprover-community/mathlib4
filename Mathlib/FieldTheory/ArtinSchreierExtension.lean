/-
Copyright (c) 2026 Kiran S. Kedlaya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kiran S. Kedlaya
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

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

lemma degree_artinSchreier (a : R) : (artinSchreier a).degree = p :=
  (degree_eq_iff_natDegree_eq (artinSchreier_ne_zero p a)).mpr (natDegree_artinSchreier p a)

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

open IntermediateField

lemma adjoin_artinSchreier {K : Type*} [Field K] [Algebra F K] (a : F) (z : K)
    (h : z ∈ (artinSchreier a).rootSet K) :
    IsSplittingField F F⟮z⟯ (artinSchreier a) := by
  let p := ringExpChar F
  have splits : ((artinSchreier a).map (algebraMap F F⟮z⟯)).Splits := by
    apply splits_map_artinSchreier p (x := ⟨z, mem_adjoin_simple_self F z⟩)
    apply FaithfulSMul.algebraMap_injective ↥F⟮z⟯ K
    simp [← aeval_algebraMap_apply, aeval_eq_zero_of_mem_rootSet h]
  refine isSplittingField_iff.mpr ⟨splits, ge_antisymm_iff.mpr ⟨?_,
    adjoin_simple_le_iff.mpr (mem_adjoin_of_mem F h)⟩⟩
  rw [adjoin_le_iff, ← splits.image_rootSet_algebraMap]
  exact fun x ⟨y, _, hy⟩ ↦ by simp [← hy]

end Field

end Polynomial

section Lemmas

lemma Polynomial.IsSplittingField.subfield_eq_top {K L : Type*} [Field K]
    [Field L] [Algebra K L] {f : Polynomial K} [IsSplittingField K L f]
    {E : IntermediateField K L} (h1 : IsSplittingField K E f) : E = ⊤ := by
  rw [← IntermediateField.finrank_eq_one_iff_eq_top, ← finrank_top,
    ← subalgebra_top_finrank_eq_submodule_top_finrank, Subalgebra.finrank_eq_one_iff,
    ← IsSplittingField.splits_iff L (f.map (algebraMap K E))]
  exact h1.splits

lemma Polynomial.taylor_coeff_ge_natDegree {R : Type*} [Semiring R] (r : R) (f : Polynomial R)
    {n : ℕ} (h : f.natDegree ≤ n) : ((taylor r) f).coeff n = f.coeff n := by
  by_cases h0 : f.natDegree = n
  · rw [← h0, coeff_taylor_natDegree]; rfl
  · grind [coeff_eq_zero_of_natDegree_lt, natDegree_taylor]

open Finset

lemma IsCyclic.bijective_of_finite_order {G : Type*} {g : G} [Group G] [Finite G]
    (h : Subgroup.zpowers g = ⊤) {n : ℕ} (h_ord : Nat.card G = n) :
    Function.Bijective fun (x : Finset.range n) ↦ g ^ (↑x : ℕ) := by
  refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨fun a ↦ ?_, ?_⟩
  · classical
    have := Fintype.ofFinite
    have := eq_univ_iff_forall.mp (IsCyclic.image_range_orderOf (a := g) (by simp [h])) a
    have h_ord1 := h_ord ▸ orderOf_eq_card_of_zpowers_eq_top h
    obtain ⟨i, hi1, hi2⟩ : ∃ a_1 ∈ range n, g ^ a_1 = a := by simpa [h_ord1, this]
    use ⟨i, hi1⟩, hi2
  · rw [h_ord, Nat.card_eq_finsetCard, card_range]

private
lemma generator_of_charP {F K : Type*} {p : ℕ} [Field F] [ExpChar F p] [Field K]
    [Algebra F K] [IsGalois F K] [hp : Fact p.Prime] (hrank : Module.finrank F K = p)
    (g : Gal(K/F)) (h_gen : Subgroup.zpowers g = ⊤) : ∃ z : K, g z = z - 1 := by
  let := FiniteDimensional.of_finrank_pos (hrank ▸ hp.out.pos)
  have : CharP F p := (expChar_prime_iff F hp.out).mp ‹ExpChar F p›
  have := (Algebra.charP_iff F K p).mp ‹CharP F p›
  obtain ⟨y, hy⟩ := Algebra.trace_surjective F K 1
  let rp := Finset.range p
  use ∑ i : rp, (g ^ (i : ℕ)) y * i
  have hz1 : ∑ i : rp, (g ^ (i + 1 : ℕ)) y * (i + 1) = ∑ i : rp, (g ^ (i : ℕ)) y * i := by
    let f := fun (i : ℕ) ↦ (g ^ i) y * i
    have hp1 : p - 1 + 1 = p := Nat.succ_pred_prime hp.out
    calc
    _ = ∑ i : rp, f (i + 1) := by simp [f]
    _ = ∑ i ∈ rp, f (i + 1) := (sum_subtype rp (fun _ ↦ Iff.of_eq rfl) fun i ↦ f (i + 1)).symm
    _ = ∑ i ∈ rp, f i := by subst rp f; rw [← hp1, sum_range_succ, sum_range_succ']; simp [hp1]
    _ = _ := sum_subtype rp (fun _ ↦ Iff.of_eq rfl) f
  have hz2 : ∑ i : rp, (g ^ (i : ℕ)) y = ∑ σ : Gal(K/F), σ y :=
    have h_ord := hrank ▸ IsGalois.card_aut_eq_finrank F K
    sum_bijective _ (IsCyclic.bijective_of_finite_order h_gen h_ord) (by simp) fun _ _ ↦ rfl
  calc
  _ = ∑ i : rp, g ((g ^ (i : ℕ)) y * i) := map_finsetSum ..
  _ = ∑ i : rp, (g ^ (i + 1 : ℕ)) y * i := by simp [pow_succ' g]
  _ = ∑ i : rp, ((g ^ (i + 1 : ℕ)) y * (i + 1) - g ((g ^ ↑i) y)) := by
    grind [AlgEquiv.mul_apply, pow_succ']
  _ = ∑ i : rp, (g ^ (i : ℕ)) y * i - g (∑ i : rp, (g ^ (i : ℕ)) y) := by
    rw [sum_sub_distrib, hz1, map_finsetSum]
  _ = _ := by rw [hz2, ← trace_eq_sum_automorphisms, hy, map_one, map_one]

end Lemmas

open Field IntermediateField minpoly Polynomial

variable {F K : Type*} {p : ℕ} [Field F] [ExpChar F p] [Field K] [Algebra F K]
  [hp : Fact p.Prime]

theorem isCyclic_charP_tfae :
    [Module.finrank F K = p ∧ IsGalois F K,
    ∃ a : F, Irreducible (artinSchreier a) ∧ IsSplittingField F K (artinSchreier a),
    ∃ α ∉ (⊥ : IntermediateField F K), α ^ p - α ∈ (⊥ : IntermediateField F K) ∧ F⟮α⟯ = ⊤,
    ∃ a : F, ∃ α : K, minpoly F α = artinSchreier a ∧ F⟮α⟯ = ⊤,
    ∃ a : F, Nonempty (IsAdjoinRootMonic K (artinSchreier a))].TFAE := by
  have : CharP F p := (expChar_prime_iff F hp.out).mp ‹ExpChar F p›
  have := (Algebra.charP_iff F K p).mp ‹CharP F p›
  have ha := fun (a : F) ↦ isMonicOfDegree_artinSchreier p a
  tfae_have 1 → 3 := fun ⟨hrank, hgal⟩ ↦ by
    have := FiniteDimensional.of_finrank_pos (hrank ▸ hp.out.pos)
    have h_ord := hrank ▸ hgal.card_aut_eq_finrank F K
    obtain ⟨g, h_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card h_ord)
    obtain ⟨z, hgz⟩ := generator_of_charP hrank g h_gen
    have hz := (hgal.mem_bot_iff_fixed z).mp.mt (by grind)
    refine ⟨z, ⟨hz, (hgal.mem_bot_iff_fixed _).mpr (fun γ ↦ ?_),
      (primitive_element_iff_minpoly_natDegree_eq F z).mpr (Eq.symm ?_)⟩⟩
    · obtain ⟨n, rfl⟩ : ∃ n, g ^ n = γ := Subgroup.mem_zpowers_iff.mp (by simp [h_gen])
      simpa [← AlgEquiv.smul_def] using MulAction.mem_fixedBy_zpow (by simp [hgz, sub_pow_char]) n
    · simpa [hrank, ← hp.out.dvd_iff_eq (natDegree_eq_one_iff.mp.mt hz)] using
        degree_dvd (Algebra.IsIntegral.isIntegral z (R := F))
  tfae_have 3 → 4 := by
    refine fun ⟨z, hz, ⟨a, _⟩, htop⟩ ↦ ⟨a, z, Eq.symm ?_, htop⟩
    have heval : (artinSchreier a).aeval z = 0 := by rw [artinSchreier_def p]; aesop
    refine eq_of_irreducible_of_monic ((irreducible_or_splits_artinSchreier a).resolve_right ?_)
      heval (ha a).monic
    contrapose hz
    rw [← mem_rootSet_of_ne (ha a).ne_zero,
      ← Splits.image_rootSet_algebraMap (A := F) (by simpa using hz)] at heval
    aesop
  tfae_have 4 → 5 := by
    refine fun ⟨a, z, h, htop⟩ ↦ ⟨a, Nonempty.intro ?_⟩
    have h_int : IsIntegral F z := ne_zero_iff.mp (h ▸ (ha a).ne_zero)
    simpa [← h] using IsAdjoinRootMonic.mkOfPrimitiveElement h_int htop
  tfae_have 5 → 2 := by
    refine fun ⟨a, ⟨h1, h2⟩⟩ ↦ ⟨a, ?_⟩
    have heval := h1.aeval_root_self
    refine ⟨h1.irreducible, isSplittingField_iff_intermediateField.mpr
      ⟨splits_map_artinSchreier p heval, ?_⟩⟩
    rw [adjoin_eq_top_iff_of_isAlgebraic (fun _ ↦ isAlgebraic_of_mem_rootSet),
        eq_top_iff, ← h1.adjoin_root_eq_top]
    exact Algebra.adjoin_mono (by simp [h2.mem_rootSet])
  tfae_have 2 → 1 := by
    refine fun ⟨a, h1, h2⟩ ↦ ⟨Eq.symm ?_, IsGalois.of_separable_splitting_field
      ((separable_iff_derivative_ne_zero h1).mpr
      (by simp [artinSchreier_def p, derivative_pow]))⟩
    have : FiniteDimensional F K := h2.finiteDimensional
    have hd : ((artinSchreier a).map (algebraMap F K)).degree ≠ 0 := by
      simpa [map_artinSchreier p, degree_artinSchreier p] using hp.out.ne_zero
    set z := rootOfSplits h2.splits hd with hz
    have heval : (artinSchreier a).aeval z = 0 := by simpa using eval_rootOfSplits h2.splits hd
    have splits' := adjoin_artinSchreier a z ((ha a).monic.mem_rootSet.mpr heval)
    simpa [← (ha a).natDegree_eq, eq_of_irreducible_of_monic h1 heval (ha a).monic]
        using (primitive_element_iff_minpoly_natDegree_eq F z).mp (h2.subfield_eq_top splits')
  tfae_finish

/- This is the first step towards the Artin-Schreier-Witt construction.
-/
lemma irreducible_artinSchreierPoly_tower {a : F} {x : K} (hx : minpoly F x = artinSchreier a) :
    Irreducible (artinSchreier (algebraMap F F⟮x⟯ a * ⟨x, mem_adjoin_simple_self F x⟩ ^ (p - 1)))
    := by
  have hp := hp.elim
  by_contra h
  have splits := (irreducible_or_splits_artinSchreier _).resolve_left h
  have h_a := natDegree_artinSchreier p a
  have hs := fun y : F⟮x⟯ ↦
    have h_a1 := isMonicOfDegree_artinSchreier p y
    (degree_eq_iff_natDegree_eq h_a1.ne_zero).mp.mt (h_a1.natDegree_eq.trans_ne hp.ne_zero)
  set y := rootOfSplits splits (hs _) with hy
  have h_int : IsIntegral F x := ne_zero_iff.mp (by simpa [hx] using artinSchreier_ne_zero p a)
  obtain ⟨f, h_pb, hf⟩ := (adjoin.powerBasis h_int).exists_eq_aeval y
  rw [adjoin.powerBasis_dim, hx, h_a] at h_pb
  have hp1 : (minpoly F x).natDegree ≠ 1 := by simpa [h_a, hx] using hp.ne_one
  absurd (irreducible h_int).not_isRoot_of_natDegree_ne_one hp1 (x := f.coeff (p - 1))
  let m := f.map (frobenius F p)
  have hd : m.natDegree = f.natDegree := natDegree_map _
  have h : m.taylor a = f + monomial (p - 1) a := by
    refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt (dvd _ x ?_) ?_)
    · have he : x ^ p = x + algebraMap F K a := by
        simpa [hx, artinSchreier_def p, sub_sub, sub_eq_zero] using minpoly.aeval F x
      have h := congr(algebraMap F⟮x⟯ K $(eval_rootOfSplits splits (hs _)))
      rw [← hy, artinSchreier_def p, ← sub_add_eq_sub_sub] at h
      simp_all [taylor_apply, ← hy, aeval_comp, ← he, m, map_frobenius_expand,
        ← expand_aeval, ← map_expand]
    · compute_degree!
      simp [hx, hd, h_a, hp.pos, h_pb]
  have h1 : (m.taylor a).coeff (p - 1) = f.coeff (p - 1) ^ p := by
    rw [taylor_coeff_ge_natDegree a _ (by lia), coeff_map]; rfl
  simp [hx, artinSchreier_def p, ← h1, h]
