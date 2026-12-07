/-
Copyright (c) 2025 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Kevin Buzzard
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Extensions of finite fields

In this file we develop the theory of extensions of finite fields.

If `k` is a finite field (of cardinality `q = p ^ m`), then there is a unique (up to in general
non-unique isomorphism) extension `l` of `k` of any given degree `n > 0`.

This extension is Galois with cyclic Galois group of degree `n`, and the (arithmetic) Frobenius map
`x ↦ x ^ q` is a generator.

## Main definition

* `FiniteField.Extension k p n` is a non-canonically chosen extension of `k` of degree `n`
  (for `n > 0`).

## Main Results

* `FiniteField.algEquivExtension`: any other field extension `l/k` of degree `n` is (non-uniquely)
  isomorphic to our chosen `FiniteField.Extension k p n`.
-/

@[expose] public section

noncomputable section

variable (k : Type*) [Field k] [Finite k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]
variable (n : ℕ) [NeZero n]

open Polynomial

namespace FiniteField

/-- Given a finite field `k` of characteristic `p`, we have a non-canonically chosen extension
of any given degree `n > 0`. -/
def Extension : Type :=
  letI := ZMod.algebra k p
  GaloisField p (Module.finrank (ZMod p) k * n)
  deriving Field, Finite, Algebra (ZMod p), FiniteDimensional (ZMod p)

theorem finrank_zmod_extension [Algebra (ZMod p) k] :
    Module.finrank (ZMod p) (Extension k p n) = Module.finrank (ZMod p) k * n := by
  let := ZMod.algebra k p
  unfold Extension
  convert!
    GaloisField.finrank p (n := Module.finrank (ZMod p) k * n) <|
      mul_ne_zero Module.finrank_pos.ne' <| NeZero.ne n
  subsingleton

theorem nonempty_algHom_extension [Algebra (ZMod p) k] :
    Nonempty (k →ₐ[ZMod p] Extension k p n) :=
  nonempty_algHom_of_finrank_dvd (finrank_zmod_extension k p n ▸ dvd_mul_right _ _)

noncomputable instance : Algebra k (Extension k p n) :=
  letI := ZMod.algebra k p
  (nonempty_algHom_extension k p n).some.toAlgebra

instance : Module.Finite k (Extension k p n) :=
  .of_finite

instance [Algebra (ZMod p) k] : IsScalarTower (ZMod p) k (Extension k p n) :=
  -- there is at most one map from `𝔽_p` to any ring
  .of_algebraMap_eq' <| Subsingleton.elim _ _

theorem natCard_extension : Nat.card (Extension k p n) = Nat.card k ^ n := by
  let := ZMod.algebra k p
  rw [← pow_finrank_eq_natCard p, ← pow_finrank_eq_natCard p, finrank_zmod_extension, pow_mul]

theorem finrank_extension : Module.finrank k (Extension k p n) = n := by
  refine Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card k) ?_
  simp only [← Module.natCard_eq_pow_finrank, natCard_extension]

instance : IsSplittingField k (Extension k p n) (X ^ Nat.card k ^ n - X) := by
  have := Fintype.ofFinite (Extension k p n)
  convert FiniteField.isSplittingField_sub (Extension k p n) k
  rw [Fintype.card_eq_nat_card, natCard_extension]

example : IsGalois k (Extension k p n) :=
  inferInstance

example : IsCyclic Gal(Extension k p n / k) :=
  inferInstance

theorem natCard_algEquiv_extension : Nat.card Gal(Extension k p n / k) = n :=
  (IsGalois.card_aut_eq_finrank _ _).trans <| finrank_extension k p n

theorem card_algEquiv_extension : Fintype.card Gal(Extension k p n / k) = n :=
  Fintype.card_eq_nat_card.trans <| natCard_algEquiv_extension k p n

/-- The Frobenius automorphism `x ↦ x ^ Nat.card k` that fixes `k`. -/
noncomputable def Extension.frob :
    Gal(Extension k p n / k) :=
  haveI := Fintype.ofFinite k
  FiniteField.frobeniusAlgEquivOfAlgebraic _ _

@[simp] lemma Extension.frob_apply {x : Extension k p n} :
    frob k p n x = x ^ Nat.card k := by
  simp [frob, ← Nat.card_eq_fintype_card]

@[simp]
theorem Extension.frob_iterate_apply (i : ℕ) {x : Extension k p n} :
    (frob k p n ^ i) x = x ^ Nat.card k ^ i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
      rw [pow_add, pow_one, AlgEquiv.mul_apply, ih, frob_apply, ← pow_mul, ← Nat.pow_add_one']

theorem Extension.exists_frob_pow_eq (g : Gal(Extension k p n/k)) :
    ∃ i < n, Extension.frob k p n ^ i = g := by
  let := Fintype.ofFinite k
  obtain ⟨⟨i, hi⟩, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k
    (Extension k p n)).2 g
  refine ⟨i, ?_, by ext; simp [frob]⟩
  rwa [finrank_extension] at hi

/-- Given any field extension of finite fields `l/k` of degree `n`, we have a non-unique
isomorphism between `l` and our chosen `Extension k p n`. -/
noncomputable def algEquivExtension (l : Type*) [Field l] [Algebra k l]
    (h : Module.finrank k l = n) : l ≃ₐ[k] Extension k p n := by
  refine Nonempty.some ?_
  have : Module.Finite k l := Module.finite_of_finrank_pos <| h ▸ NeZero.pos n
  have : Finite l := Module.finite_of_finite k
  have : Fintype l := .ofFinite _
  have : IsSplittingField k l (X ^ Nat.card k ^ n - X) := by
    rw [← h, ← Module.natCard_eq_pow_finrank, ← Fintype.card_eq_nat_card]
    exact FiniteField.isSplittingField_sub l k
  refine ⟨(IsSplittingField.algEquiv _ (X ^ (Nat.card k ^ n) - X)).trans ?_⟩
  exact (IsSplittingField.algEquiv _ (X ^ (Nat.card k ^ n) - X)).symm

include p in
theorem exists_forall_apply_eq_pow (l : Type*) [Field l] [Algebra k l] [Finite l] (g : Gal(l/k)) :
    ∃ i, ∀ x, g x = x ^ Nat.card k ^ i := by
  let n := Module.finrank k l
  have : NeZero n := NeZero.of_pos Module.finrank_pos
  obtain ⟨i, _, hi⟩ := Extension.exists_frob_pow_eq k p n <|
    (algEquivExtension k p n l rfl).symm.trans (g.trans (algEquivExtension k p n l rfl))
  refine ⟨i, fun x ↦ ?_⟩
  simpa using (AlgEquiv.congr_arg (f := (algEquivExtension k p n l rfl).symm) <|
    congr($hi (algEquivExtension k p n l rfl x))).symm

end FiniteField

namespace Irreducible

open FiniteField

variable {k}
variable {f : k[X]} (hi : Irreducible f)
include hi

omit [Finite k] in -- Junk for `Nat.card` allows us to omit the finiteness assumption here.
theorem natDegree_dvd_of_dvd_X_pow_card_pow_sub_X {n : ℕ} (h : f ∣ X ^ Nat.card k ^ n - X) :
    f.natDegree ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  cases finite_or_infinite k; swap
  · rw [Nat.card_eq_zero_of_infinite, zero_pow hn, pow_zero, ← dvd_neg, neg_sub] at h
    rw [((Splits.X_sub_C 1).of_dvd (X_sub_C_ne_zero 1) h).natDegree_eq_one_of_irreducible hi]
    exact one_dvd n
  let ⟨p, hp⟩ := CharP.exists k
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime k p⟩
  have : NeZero n := ⟨hn⟩
  rw [← finrank_extension k p n]
  apply Irreducible.natDegree_dvd_finrank hi <| (IsSplittingField.splits _ _).of_dvd _ (map_dvd _ h)
  exact map_ne_zero (X_pow_sub_X_ne_zero <| Nat.one_lt_pow hn Finite.one_lt_card)

theorem natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X {n : ℕ} :
    f.natDegree ∣ n ↔ f ∣ X ^ Nat.card k ^ n - X := by
  refine ⟨fun hdvd ↦ dvd_trans ?_ (dvd_pow_pow_sub_self_of_dvd hdvd),
    hi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X⟩
  let a := AdjoinRoot.root f
  have : NeZero f.natDegree := NeZero.of_pos (Irreducible.natDegree_pos hi)
  have : Fact <| Irreducible f := ⟨hi⟩
  rw [← hi.dvd_iff_aeval_eq_zero (b := a) (by aesop)]
  let ⟨p, hp⟩ := CharP.exists k
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime k p⟩
  let e := FiniteField.algEquivExtension k p f.natDegree (AdjoinRoot f)
    (finrank_quotient_span_eq_natDegree (f := f))
  have hpeval : (e a) ^ (Nat.card k) ^ f.natDegree - (e a) = 0 := by
    have := Fintype.ofFinite (Extension k p f.natDegree)
    rw [← (natCard_extension k p f.natDegree), ← Fintype.card_eq_nat_card,
      pow_card (e a), sub_self]
  apply_fun e.symm at hpeval
  simpa using hpeval

end Irreducible

namespace Polynomial

variable {k}

theorem irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime {f : k[X]} :
    Irreducible f ↔ 0 < f.natDegree ∧ f ∣ X ^ Nat.card k ^ f.natDegree - X ∧
      ∀ m, m ∣ f.natDegree → m ≠ f.natDegree → IsCoprime f (X ^ Nat.card k ^ m - X) := by
  constructor
  · intro hi
    simp_rw [hi.coprime_iff_not_dvd, ← hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]
    exact ⟨hi.natDegree_pos, dvd_rfl, fun m hm hmne h ↦ hmne (dvd_antisymm hm h)⟩
  · rintro ⟨hd, hfdvd, h⟩
    obtain ⟨a, hai, advd⟩ := exists_irreducible_of_natDegree_pos hd
    refine (associated_of_dvd_of_natDegree_le advd (ne_zero_of_natDegree_gt hd) ?_).irreducible hai
    by_contra! hlt
    refine hai.not_isUnit ((h _ ?_ hlt.ne).isUnit_of_dvd' advd ?_)
    · exact hai.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (advd.trans hfdvd)
    · exact hai.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl

/-- **Rabin's irreducibility test**: a polynomial `f` of degree `n` over a finite field of
cardinality `q` is irreducible if and only if `n > 0`, `f` divides `X ^ q ^ n - X`, and
`f` is coprime to `X ^ q ^ (n / p) - X` for every prime `p` dividing `n`. -/
theorem irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime' {f : k[X]} :
    Irreducible f ↔ 0 < f.natDegree ∧ f ∣ X ^ Nat.card k ^ f.natDegree - X ∧
      ∀ p, p.Prime → p ∣ f.natDegree → IsCoprime f (X ^ Nat.card k ^ (f.natDegree / p) - X) := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime, and_congr_right_iff]
  intro hd
  refine and_congr_right' ?_
  constructor
  · intro hm p hp hpdvd
    exact hm (f.natDegree / p) (Nat.div_dvd_of_dvd hpdvd) (Nat.div_lt_self hd hp.one_lt).ne
  · intro h m hmdvd hmne
    obtain ⟨p, hp, hpdvd, hmdvd⟩ := Nat.exists_prime_and_dvd_and_dvd_div hmdvd hmne
    exact (h p hp hpdvd).of_isCoprime_of_dvd_right (dvd_pow_pow_sub_self_of_dvd hmdvd)

/-- A polynomial `f` of positive degree `n` over a finite field of cardinality `q` is irreducible
if the root `α` of `f` in `AdjoinRoot f` satisfies `α ^ q ^ n = α` and `α ^ q ^ m - α` is a unit
for every proper divisor `m` of `n` (Rabin's irreducibility test). -/
theorem irreducible_of_root_pow_card_pow_eq_root_of_isUnit {f : k[X]} (hd : 0 < f.natDegree)
    (h : AdjoinRoot.root f ^ Nat.card k ^ f.natDegree = AdjoinRoot.root f)
    (hu : ∀ m, m ∣ f.natDegree → m ≠ f.natDegree →
      IsUnit (AdjoinRoot.root f ^ Nat.card k ^ m - AdjoinRoot.root f)) :
    Irreducible f := by
  refine irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime.mpr ⟨hd, ?_, fun m hm hmn ↦ ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, h, sub_self]
  · apply AdjoinRoot.isCoprime_of_isUnit_mk
    simpa using hu m hm hmn

end Polynomial
