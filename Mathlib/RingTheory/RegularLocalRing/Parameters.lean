/-
Copyright (c) 2026 Zhenhua Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhenhua Wu
-/
module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Regular parameters and domains over regular local rings

## Main results

* `isDomain_of_isRegularLocalRing`: every regular local ring is an integral domain
  ([Stacks 00NP](https://stacks.math.columbia.edu/tag/00NP)).
* `exists_regular_prime`: every nonfield regular local ring has a prime element.
-/

@[expose] public section

open IsLocalRing

universe u v

/-- Prime avoidance in positive dimension: a finite family of primes, none equal to `m`, is
avoided by some element of `m` outside `m²`. -/
private theorem exists_mem_maximalIdeal_notMem_sq_of_finite_primes
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (hdim : ringKrullDim R ≠ 0)
    (S : Set (Ideal R)) (hSfin : S.Finite)
    (hprime : ∀ p ∈ S, p.IsPrime) (hne : ∀ p ∈ S, p ≠ maximalIdeal R) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ S, x ∉ p := by
  set m := maximalIdeal R with hm
  by_contra h
  push Not at h
  have hsub : (m : Set R) ⊆ ⋃ i ∈ insert (m ^ 2) S, (id i : Ideal R) := by
    intro x hx
    simp only [Set.mem_insert_iff, id_eq, Set.iUnion_iUnion_eq_or_left, Set.mem_union,
      SetLike.mem_coe, Set.mem_iUnion, exists_prop]
    rw [Classical.or_iff_not_imp_left]
    exact h x hx
  have hprime' : ∀ i ∈ insert (m ^ 2) S, i ≠ m ^ 2 → i ≠ m ^ 2 → (id i).IsPrime := by
    rintro i (rfl | hi) hne' _
    · exact absurd rfl hne'
    · exact hprime i hi
  obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime_finite (hSfin.insert _) (m ^ 2) (m ^ 2)
    hprime').mp hsub
  rcases hi with rfl | hi
  · have hlt : m ^ 2 < m :=
      (IsLocalRing.maximalIdeal_sq_lt_maximalIdeal R).mpr
        fun hf => hdim (ringKrullDim_eq_zero_of_isField hf)
    exact (lt_irrefl (m ^ 2)) (hlt.trans_le hle)
  · have := hprime i hi
    exact hne i hi (le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime i) hle)

/-- In a regular local ring of positive dimension, there is `x ∈ maximalIdeal R` with
`x ∉ (maximalIdeal R) ^ 2` that lies in no minimal prime of `R`. -/
theorem exists_param_avoiding_minimalPrimes
    (R : Type*) [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R ≠ 0) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧
      ∀ p ∈ minimalPrimes R, x ∉ p := by
  have : IsNoetherianRing R := IsRegularLocalRing.toIsNoetherian
  refine exists_mem_maximalIdeal_notMem_sq_of_finite_primes R hdim _
    (minimalPrimes.finite_of_isNoetherianRing R) (fun p hp => hp.1.1) ?_
  rintro p hp rfl
  have hdimeq : (↑(maximalIdeal R).height : WithBot ℕ∞) = ringKrullDim R :=
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim
  rw [Ideal.height_eq_zero_iff.mpr hp] at hdimeq
  simp at hdimeq
  exact hdim hdimeq.symm

/-- Killing a parameter lowers the embedding dimension by at least one.
Krull's height theorem forces equality and regularity of the quotient. -/
theorem quotient_isRegularLocalRing
    (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (hx2 : x ∉ (maximalIdeal R) ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  let S := R ⧸ Ideal.span {x}
  have : Nontrivial S :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top (mem_nonunits_iff.mp hx))
  have : IsLocalRing S := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have h := IsLocalRing.spanFinrank_maximalIdeal_add_finrank_eq_of_surjective (R := R) (S := S)
    Ideal.Quotient.mk_surjective
  have hcomap : Submodule.comap (Submodule.subtype (maximalIdeal R)) (RingHom.ker (algebraMap R S))
      = Submodule.span R {⟨x, hx⟩} := by
    ext y
    rw [Submodule.mem_span_singleton]
    constructor
    · rw [Submodule.mem_comap, RingHom.mem_ker, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_span_singleton]
      rintro ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩
    · rintro ⟨c, rfl⟩
      rw [Submodule.mem_comap, RingHom.mem_ker, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton x))
  have hfin : Module.finrank (ResidueField R)
      ↥((Submodule.comap (Submodule.subtype (maximalIdeal R)) (RingHom.ker (algebraMap R S))).map
        (toCotangentSpace R)) = 1 := by
    rw [hcomap, Submodule.map_span, Set.image_singleton]
    exact finrank_span_singleton (K := ResidueField R) (v := toCotangentSpace R ⟨x, hx⟩) (by
      exact fun h ↦ hx2 ((Ideal.toCotangent_eq_zero (maximalIdeal R) ⟨x, hx⟩).mp h))
  rw [hfin, Nat.add_one] at h
  have hge : ringKrullDim R ≤ ringKrullDim S + 1 := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact Ideal.height_le_ringKrullDim_quotient_add_one hx
  have he : ((maximalIdeal S).spanFinrank : WithBot ℕ∞) + 1 ≤ ringKrullDim R := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact_mod_cast h.le
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _
    (ENat.WithBot.add_le_add_natCast_right_iff.mp (he.trans hge)), le_antisymm ?_ hge⟩
  exact (add_le_add_left (ringKrullDim_le_spanFinrank_maximalIdeal _) _).trans he

/-- A prime principal ideal avoiding the minimal primes yields a domain by Nakayama. -/
theorem isDomain_of_span_singleton_isPrime
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p)
    (hxprime : (Ideal.span {x}).IsPrime) : IsDomain R := by
  obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (J := Ideal.span {x}) (I := ⊥) bot_le
  have hbot : q = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) q
      (IsNoetherian.noetherian _) ?_ (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hle hy)
    exact Submodule.smul_mem_smul
      (IsLocalRing.le_maximalIdeal_of_isPrime _ (Ideal.mem_span_singleton_self x))
      ((hq.1.1.mem_or_mem hy).resolve_left (hxmin q hq))
  have : (⊥ : Ideal R).IsPrime := hbot ▸ hq.1.1
  exact IsDomain.of_bot_isPrime R

/-- Induct on dimension using a parameter avoiding the minimal primes. -/
theorem isDomain_of_isRegularLocalRing_aux :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
      ringKrullDim R = (n : WithBot ℕ∞) → IsDomain R := by
  intro n
  induction n with
  | zero =>
    intro R _ _ hd
    -- `ringKrullDim R = 0` ⇒ `spanFinrank m = 0` ⇒ `m = ⊥` ⇒ `R` is a field.
    have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
    have hsf : Submodule.spanFinrank (maximalIdeal R) = 0 := by
      simpa [hd] using IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    have hbot : maximalIdeal R = ⊥ := (Submodule.spanFinrank_eq_zero_iff_eq_bot hfg).mp hsf
    have hfield : IsField R := isField_iff_maximalIdeal_eq.mpr hbot
    exact hfield.isDomain
  | succ n ih =>
    intro R _ _ hd
    have hdim : ringKrullDim R ≠ 0 := by rw [hd]; exact_mod_cast (Nat.succ_ne_zero n)
    obtain ⟨x, hx, hx2, hxmin⟩ := exists_param_avoiding_minimalPrimes R hdim
    obtain ⟨hRq, hdimq⟩ := quotient_isRegularLocalRing R x hx hx2
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) := hRq
    -- `dim (R/(x)) = n`, so the IH applies.
    have hdq : ringKrullDim (R ⧸ Ideal.span {x}) = (n : WithBot ℕ∞) := by
      rw [hd, Nat.cast_succ] at hdimq
      exact le_antisymm (ENat.WithBot.add_le_add_natCast_right_iff.mp hdimq.le)
        (ENat.WithBot.add_le_add_natCast_right_iff.mp hdimq.ge)
    have hRqDom : IsDomain (R ⧸ Ideal.span {x}) := ih (R ⧸ Ideal.span {x}) hdq
    have : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime (Ideal.span {x})).mp hRqDom
    exact isDomain_of_span_singleton_isPrime R x hxmin ‹(Ideal.span {x}).IsPrime›

/-- A regular local ring is an integral domain.
[Stacks 00NP](https://stacks.math.columbia.edu/tag/00NP). -/
@[stacks 00NP]
theorem isDomain_of_isRegularLocalRing (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux (Submodule.spanFinrank (maximalIdeal R)) R
    (IsRegularLocalRing.spanFinrank_maximalIdeal).symm

/-- A nonfield regular local ring has a prime element. -/
lemma exists_regular_prime (A : Type*) [CommRing A] [IsRegularLocalRing A]
    (ne : maximalIdeal A ≠ ⊥) : ∃ p : A, Prime p := by
  have hd : ringKrullDim A ≠ 0 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact_mod_cast mt (Submodule.spanFinrank_eq_zero_iff_eq_bot
      (IsNoetherian.noetherian (maximalIdeal A))).mp ne
  obtain ⟨p,hp,hp2,-⟩ := exists_param_avoiding_minimalPrimes A hd
  have := (quotient_isRegularLocalRing A p hp hp2).1
  have := isDomain_of_isRegularLocalRing (A ⧸ Ideal.span {p})
  have := isDomain_of_isRegularLocalRing A
  exact ⟨p,(Ideal.span_singleton_prime (show p ≠ 0 by
    rintro rfl; exact hp2 (Submodule.zero_mem _))).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)⟩
