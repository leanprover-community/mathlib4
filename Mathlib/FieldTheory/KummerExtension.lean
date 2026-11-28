/-
Copyright (c) 2023 Andrew Yang, Patrick Lutz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Norm.Basic

/-!
# Kummer Extensions

Let `K` be a field, `n` be an integer such that `K` contains a primitive `n`-th root of unity.
Kummer theory is about the classification of finite extensions of `L` whose Galois group is cyclic
of order `n`.

## Main results

- `isCyclic_tfae`:
  Suppose `L/K` is a finite extension of dimension `n`
  Then `L/K` is cyclic iff
  `L` is a splitting field of some irreducible polynomial of the form `Xⁿ - a : K[X]` iff
  `L = K[α]` for some `αⁿ ∈ K`.

- `autEquivRootsOfUnity`:
  Given an instance `IsSplittingField K L (X ^ n - C a)`
  (perhaps via `isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top`),
  then the Galois group is isomorphic to `rootsOfUnity n K`, by sending
  `σ ↦ σ α / α` for `α ^ n = a`, and the inverse is given by `μ ↦ (α ↦ μ • α)`.

- `autEquivZmod`:
  Furthermore, given an explicit choice `ζ` of a primitive `n`-th root of unity, the Galois group is
  then isomorphic to `Multiplicative (ZMod n)` whose inverse is given by
  `i ↦ (α ↦ ζⁱ • α)`.

## Other results

Criteria for `X ^ n - C a` to be irreducible is given:
- `irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two`:
  For `n = p ^ k` an odd prime power, `X ^ n - C a` is irreducible iff `a` is not a `p`-th power.
- `irreducible_X_pow_sub_C_iff_forall_prime`:
  For `n ≠ 0`, `X ^ n - C a` is irreducible iff `a` is not a `p`-th power for all prime `p ∣ n`,
  and if `n` is a multiple of `4` then `a` is not `-4` times a `4`-th power.
- `irreducible_X_pow_sub_C_iff_forall_prime_of_odd`:
  For `n` odd, `X ^ n - C a` is irreducible iff `a` is not a `p`-th power for all prime `p ∣ n`.
- `irreducible_X_pow_sub_C_iff_of_odd`:
  For `n` odd, `X ^ n - C a` is irreducible iff `a` is not a `d`-th power for `d ∣ n` and `d ≠ 1`.

TODO: relate Kummer extensions of degree 2 with the class `Algebra.IsQuadraticExtension`.

TODO: treat the case where the characteristic `p` of the field divides `n`, so that `K` never
contains a primitive `n`-th root of unity.
For the Galois group part, this is Artin-Schreier theory;
it also holds that `X ^ p - C a` is irreducible iff `a` is not a `p`-th power in `K`.
-/

@[expose] public section
universe u

variable {K : Type u} [Field K]

open Polynomial IntermediateField AdjoinRoot

section Splits

theorem X_pow_sub_C_splits_of_isPrimitiveRoot
    {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) {α a : K} (e : α ^ n = a) :
    (X ^ n - C a).Splits := by
  cases n.eq_zero_or_pos with
  | inl hn =>
    simp only [hn, pow_zero, ← C.map_one, ← map_sub, Splits.C]
  | inr hn =>
    rw [splits_iff_card_roots, ← nthRoots, hζ.card_nthRoots, natDegree_X_pow_sub_C,
      ite_eq_left ⟨α, e⟩]

-- make this private, as we only use it to prove a strictly more general version
private
theorem X_pow_sub_C_eq_prod'
    {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) {α a : K} (hn : 0 < n) (e : α ^ n = a) :
    (X ^ n - C a) = ∏ i ∈ Finset.range n, (X - C (ζ ^ i * α)) := by
  rw [(X_pow_sub_C_splits_of_isPrimitiveRoot hζ e).eq_prod_roots_of_monic
    (monic_X_pow_sub_C _ hn.ne'), ← nthRoots, hζ.nthRoots_eq e, Multiset.map_map]
  rfl

lemma X_pow_sub_C_eq_prod {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n) {α a : R} (hn : 0 < n) (e : α ^ n = a) :
    (X ^ n - C a) = ∏ i ∈ Finset.range n, (X - C (ζ ^ i * α)) := by
  let K := FractionRing R
  let i := algebraMap R K
  have h := FaithfulSMul.algebraMap_injective R K
  apply_fun Polynomial.map i using map_injective i h
  simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_mul, map_pow,
    Polynomial.map_prod, Polynomial.map_mul]
    using X_pow_sub_C_eq_prod' (hζ.map_of_injective h) hn <| map_pow i α n ▸ congrArg i e

end Splits

section Irreducible

theorem irreducible_X_pow_mul_sub_C
    {n m : ℕ} {a : K} (hm : Irreducible (X ^ m - C a))
    (hn : Irreducible (X ^ n - C (AdjoinRoot.root (X ^ m - C a)))) :
    Irreducible (X ^ (n * m) - C a) := by
  simpa [pow_mul] using irreducible_comp hm (by simpa using hn)

@[deprecated (since := "2026-10-29")]
alias X_pow_mul_sub_C_irreducible := irreducible_X_pow_mul_sub_C

theorem norm_root_X_pow_sub_C {n : ℕ} {a : K} (hn : n ≠ 0) :
    Algebra.norm K (root (X ^ n - C a)) = (-1) ^ n * -a := by
  rw [← AdjoinRoot.powerBasis_gen (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) a),
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    minpoly_powerBasis_gen_of_monic (monic_X_pow_sub_C a hn),
    coeff_sub, coeff_X_pow, ite_eq_right hn.symm]
  simp

theorem irreducible_X_pow_two_pow_sub_C_of_isSquare_neg_one
    (n : ℕ) {a : K} (hi : IsSquare (-1 : K)) (ha : ¬IsSquare a) :
    Irreducible (X ^ 2 ^ n - C a) := by
  rw [not_isSquare_iff_forall_sq_ne] at ha
  obtain ⟨i, hi⟩ := hi
  induction n with
  | zero => simp [irreducible_X_sub_C]
  | succ k ih =>
    rw [pow_succ']
    apply irreducible_X_pow_mul_sub_C ih
    have := Fact.mk ih
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b hb
    apply ha (i ^ (2 ^ k + 1) * Algebra.norm K b)
    rw [mul_pow, ← map_pow, hb, norm_root_X_pow_sub_C (Nat.two_pow_pos k).ne',
      pow_right_comm, pow_two, ← hi, pow_succ, mul_mul_mul_comm, ← pow_two, pow_right_comm]
    ring

theorem irreducible_X_pow_two_pow_sub_C
    (n : ℕ) {a : K} (ha : ¬IsSquare a) (h4 : ∀ b : K, -4 * b ^ 4 ≠ a) :
    Irreducible (X ^ 2 ^ n - C a) := by
  rw [not_isSquare_iff_forall_sq_ne] at ha
  induction n with
  | zero => simp [irreducible_X_sub_C]
  | succ n ih =>
    have irred : Irreducible (X ^ 2 - C a) :=
      irreducible_X_pow_sub_C_of_prime Nat.prime_two ha
    cases n with
    | zero => simpa using irred
    | succ k =>
      by_cases hsq : ∀ b, b ^ 2 ≠ root (X ^ 2 ^ (k + 1) - C a)
      · rw [pow_succ']
        apply irreducible_X_pow_mul_sub_C ih
        have := Fact.mk ih
        apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
        exact hsq
      simp_rw [not_forall, not_ne_iff] at hsq
      obtain ⟨b, hb⟩ := hsq
      rw [pow_succ]
      apply irreducible_X_pow_mul_sub_C irred
      have := Fact.mk irred
      apply irreducible_X_pow_two_pow_sub_C_of_isSquare_neg_one
      · refine ⟨of _ (Algebra.norm K b) / root (X ^ 2 - C a), ?_⟩
        rw [← pow_two, div_pow, ← map_pow, ← map_pow, hb,
          norm_root_X_pow_sub_C (Nat.two_pow_pos _).ne', Nat.pow_add_one, pow_mul',
          neg_one_sq, one_pow, one_mul, root_X_pow_sub_C_pow, map_neg, neg_div,
          ← map_div₀, div_self (by simpa using (ha 0).symm), map_one]
      rw [not_isSquare_iff_forall_sq_ne]
      intro c hc
      let bas : Module.Basis (Fin 2) K (AdjoinRoot (X ^ 2 - C a)) :=
        (AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero Nat.two_pos a)).basis.reindex
          (finCongr (by simp))
      have bas0 : bas 0 = 1 := by simp [bas]
      have bas1 : bas 1 = root _ := by simp [bas]
      have basrs (x) : bas.repr.symm x = of _ (x 0) + of _ (x 1) * root _ := by
        rw [← bas1, ← mul_one (of _ (x 0)), ← bas0,
          ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, ← Algebra.smul_def,
          ← Fin.sum_univ_two (fun i => x i • bas i),
          ← Finsupp.linearCombination_apply_of_mem_supported K (by simp), bas.repr_symm_apply]
      have basrs' (u v) := basrs (Finsupp.equivFunOnFinite.symm ![u, v])
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at basrs'
      rw [← bas1, ← bas.repr.symm_apply_apply c, basrs, add_sq, mul_pow, root_X_pow_sub_C_pow,
        ← map_pow, ← map_pow (of _), ← map_mul, add_right_comm, ← map_add,
        ← mul_assoc, ← map_ofNat (of (X ^ 2 - C a)) (nat_lit 2), ← map_mul, ← map_mul,
        ← basrs', bas.repr.symm_apply_eq, bas.repr_self] at hc
      have hu0 := congr($hc 0)
      have hu1 := congr($hc 1 ^ 2)
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne Fin.zero_ne_one'] at hu0 hu1
      rw [← eq_neg_iff_add_eq_zero] at hu0
      rw [mul_pow, mul_pow, hu0] at hu1
      apply h4 (2 * bas.repr c 1 ^ 3 * a)
      calc
        _ = _ := by ring
        _ = _ := congr($hu1 ^ 3 * a)
        _ = _ := by ring

theorem irreducible_X_pow_sub_C
    {n : ℕ} (hn : n ≠ 0) {a : K} (ha : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a)
    (h4 : 4 ∣ n → ∀ b : K, -4 * b ^ 4 ≠ a) : Irreducible (X ^ n - C a) := by
  apply Nat.exists_eq_two_pow_mul_odd at hn
  obtain ⟨k, m, hm, rfl⟩ := hn
  induction m using induction_on_primes with
  | zero => simp at hm
  | one =>
    rw [mul_one] at ha h4 ⊢
    cases k with
    | zero => simp [irreducible_X_sub_C]
    | succ k =>
      cases k with
      | zero =>
        rw [zero_add, pow_one] at ha ⊢
        exact irreducible_X_pow_sub_C_of_prime Nat.prime_two (ha 2 Nat.prime_two dvd_rfl)
      | succ k =>
        rw [pow_succ, pow_succ] at ha h4
        rw [mul_assoc, two_mul, two_add_two_eq_four] at h4
        exact irreducible_X_pow_two_pow_sub_C _
          (not_isSquare_iff_forall_sq_ne.2 <| ha 2 Nat.prime_two (dvd_mul_left _ _))
          (h4 (dvd_mul_left _ _))
  | prime_mul p m hp ih =>
    rw [mul_left_comm] at ha h4 ⊢
    have irred := ih (Nat.odd_mul.1 hm).2
      (fun q hq hqn => ha q hq (dvd_mul_of_dvd_right hqn _))
      (fun h => h4 (dvd_mul_of_dvd_right h _))
    apply irreducible_X_pow_mul_sub_C irred
    have := Fact.mk irred
    apply irreducible_X_pow_sub_C_of_prime hp
    intro b hb
    apply ha p hp (dvd_mul_right _ _) ((-1) ^ (2 ^ k * m + 1) * Algebra.norm K b)
    have h0 : 2 ^ k * m ≠ 0 := Nat.mul_ne_zero (Nat.two_pow_pos k).ne'
      fun h => Nat.not_odd_zero (h ▸ (Nat.odd_mul.1 hm).2)
    rw [mul_pow, pow_right_comm, (Nat.odd_mul.mp hm).1.neg_pow, one_pow, pow_succ,
      ← map_pow, hb, norm_root_X_pow_sub_C h0, mul_mul_mul_comm, ← pow_two, pow_right_comm]
    ring

theorem irreducible_X_pow_sub_C_of_odd
    {n : ℕ} (hn : Odd n) {a : K} (ha : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) :
    Irreducible (X ^ n - C a) :=
  irreducible_X_pow_sub_C (fun h => Nat.not_odd_zero (h ▸ hn)) ha
    (fun h => hn.not_two_dvd_nat.elim (Nat.dvd_trans (by decide) h))

@[deprecated (since := "2026-10-29")]
alias X_pow_sub_C_irreducible_of_odd := irreducible_X_pow_sub_C_of_odd

theorem irreducible_X_pow_sub_C_of_isSquare_neg_one
    {n : ℕ} (hn : n ≠ 0) {a : K} (hi : IsSquare (-1 : K))
    (ha : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) :
    Irreducible (X ^ n - C a) :=
  irreducible_X_pow_sub_C hn ha fun h b hb => hi.elim fun i hi =>
    ha 2 Nat.prime_two (Nat.dvd_trans (by decide) h) (2 * i * b ^ 2) <|
      calc
        _ = _ := by ring
        _ = _ := congr(-$hi.symm * $hb)
        _ = _ := by ring

theorem irreducible_X_pow_sub_C_iff {n : ℕ} (hn : n ≠ 0) {a : K} :
    Irreducible (X ^ n - C a) ↔
      (∀ d : ℕ, d ∣ n → d ≠ 1 → ∀ b : K, b ^ d ≠ a) ∧
      (4 ∣ n → ∀ b : K, -4 * b ^ 4 ≠ a) := by
  constructor
  · contrapose! +distrib
    rintro (⟨d, hdn, hd1, b, hb⟩ | ⟨hn4, b, hb⟩) irred
    · exact pow_ne_of_irreducible_X_pow_sub_C irred hdn hd1 b hb
    · exact neg_four_mul_pow_four_ne_of_irreducible_X_pow_sub_C irred hn4 b hb
  · intro h
    exact irreducible_X_pow_sub_C hn (fun p hp hpn => h.1 p hpn hp.ne_one) h.2

theorem irreducible_X_pow_sub_C_iff_forall_prime {n : ℕ} (hn : n ≠ 0) {a : K} :
    Irreducible (X ^ n - C a) ↔
      (∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) ∧
      (4 ∣ n → ∀ b : K, -4 * b ^ 4 ≠ a) := by
  constructor
  · contrapose! +distrib
    rintro (⟨p, hp, hpn, b, hb⟩ | ⟨hn4, b, hb⟩) irred
    · exact pow_ne_of_irreducible_X_pow_sub_C irred hpn hp.ne_one b hb
    · exact neg_four_mul_pow_four_ne_of_irreducible_X_pow_sub_C irred hn4 b hb
  · intro h
    exact irreducible_X_pow_sub_C hn h.1 h.2

theorem irreducible_X_pow_sub_C_iff_forall_prime_of_odd {n : ℕ} (hn : Odd n) {a : K} :
    Irreducible (X ^ n - C a) ↔ (∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) :=
  ⟨fun e _ hp hpn ↦ pow_ne_of_irreducible_X_pow_sub_C e hpn hp.ne_one,
    irreducible_X_pow_sub_C_of_odd hn⟩

@[deprecated (since := "2026-10-29")]
alias X_pow_sub_C_irreducible_iff_forall_prime_of_odd :=
  irreducible_X_pow_sub_C_iff_forall_prime_of_odd

theorem irreducible_X_pow_sub_C_iff_of_odd {n : ℕ} (hn : Odd n) {a : K} :
    Irreducible (X ^ n - C a) ↔ (∀ d, d ∣ n → d ≠ 1 → ∀ b : K, b ^ d ≠ a) :=
  ⟨fun e _ ↦ pow_ne_of_irreducible_X_pow_sub_C e,
    fun H ↦ irreducible_X_pow_sub_C_of_odd hn fun p hp hpn ↦ (H p hpn hp.ne_one)⟩

@[deprecated (since := "2026-10-29")]
alias X_pow_sub_C_irreducible_iff_of_odd := irreducible_X_pow_sub_C_iff_of_odd

theorem irreducible_X_pow_sub_C_iff_forall_prime_of_isSquare_neg_one {n : ℕ} (hn : n ≠ 0) {a : K}
    (hi : IsSquare (-1 : K)) :
    Irreducible (X ^ n - C a) ↔ (∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) :=
  ⟨fun e _ hp hpn ↦ pow_ne_of_irreducible_X_pow_sub_C e hpn hp.ne_one,
    irreducible_X_pow_sub_C_of_isSquare_neg_one hn hi⟩

theorem irreducible_X_pow_sub_C_iff_of_isSquare_neg_one {n : ℕ} (hn : n ≠ 0) {a : K}
    (hi : IsSquare (-1 : K)) :
    Irreducible (X ^ n - C a) ↔ (∀ d, d ∣ n → d ≠ 1 → ∀ b : K, b ^ d ≠ a) :=
  ⟨fun e _ ↦ pow_ne_of_irreducible_X_pow_sub_C e,
    fun H ↦ irreducible_X_pow_sub_C_of_isSquare_neg_one hn hi fun p hp hpn ↦ (H p hpn hp.ne_one)⟩

theorem irreducible_X_pow_sub_C_of_prime_pow_of_ne_two
    {p : ℕ} (hp : p.Prime) (hp' : p ≠ 2) (n : ℕ) {a : K} (ha : ∀ b : K, b ^ p ≠ a) :
    Irreducible (X ^ (p ^ n) - C a) := by
  apply irreducible_X_pow_sub_C_of_odd (hp.odd_of_ne_two hp').pow
  intro q hq hq'
  simpa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq')] using ha

theorem irreducible_X_pow_sub_C_of_prime_pow_of_isSquare_neg_one
    {p : ℕ} (hp : p.Prime) (hi : IsSquare (-1 : K)) (n : ℕ) {a : K} (ha : ∀ b : K, b ^ p ≠ a) :
    Irreducible (X ^ (p ^ n) - C a) := by
  apply irreducible_X_pow_sub_C_of_isSquare_neg_one (pow_ne_zero n hp.ne_zero) hi
  intro q hq hq'
  simpa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq')] using ha

@[deprecated (since := "2026-10-29")]
alias X_pow_sub_C_irreducible_of_prime_pow_of_ne_two :=
  irreducible_X_pow_sub_C_of_prime_pow_of_ne_two

@[deprecated (since := "2026-08-17")]
alias X_pow_sub_C_irreducible_of_prime_pow :=
  irreducible_X_pow_sub_C_of_prime_pow_of_ne_two

theorem irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two
    {p : ℕ} (hp : p.Prime) (hp' : p ≠ 2) {n : ℕ} (hn : n ≠ 0) {a : K} :
    Irreducible (X ^ p ^ n - C a) ↔ ∀ b, b ^ p ≠ a :=
  ⟨(pow_ne_of_irreducible_X_pow_sub_C · (dvd_pow dvd_rfl hn) hp.ne_one),
    irreducible_X_pow_sub_C_of_prime_pow_of_ne_two hp hp' n⟩

theorem irreducible_X_pow_sub_C_iff_of_prime_pow_of_isSquare_neg_one
    {p : ℕ} (hp : p.Prime) (hi : IsSquare (-1 : K)) {n : ℕ} (hn : n ≠ 0) {a : K} :
    Irreducible (X ^ (p ^ n) - C a) ↔ ∀ b : K, b ^ p ≠ a :=
  ⟨(pow_ne_of_irreducible_X_pow_sub_C · (dvd_pow dvd_rfl hn) hp.ne_one),
    irreducible_X_pow_sub_C_of_prime_pow_of_isSquare_neg_one hp hi n⟩

@[deprecated (since := "2026-10-29")]
alias X_pow_sub_C_irreducible_iff_of_prime_pow_of_ne_two :=
  irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two

@[deprecated (since := "2026-08-17")]
alias X_pow_sub_C_irreducible_iff_of_prime_pow :=
  irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two

end Irreducible

/-!
### Galois Group of `K[n√a]`
We first develop the theory for a specific `K[n√a] := AdjoinRoot (X ^ n - C a)`.
The main result is the description of the Galois group: `autAdjoinRootXPowSubCEquiv`.
-/

variable {n : ℕ} (hζ : (primitiveRoots n K).Nonempty)
variable (a : K) (H : Irreducible (X ^ n - C a))

set_option quotPrecheck false in
scoped[KummerExtension] notation3 "K[" n "√" a "]" => AdjoinRoot (Polynomial.X ^ n - Polynomial.C a)

attribute [nolint docBlame] KummerExtension.«termK[_√_]»

open scoped KummerExtension

section AdjoinRoot

include hζ H in
/-- Also see `Polynomial.separable_X_pow_sub_C_unit` -/
theorem Polynomial.separable_X_pow_sub_C_of_irreducible : (X ^ n - C a).Separable := by
  let := Fact.mk H
  let : Algebra K K[n√a] := inferInstance
  have hn := Nat.pos_iff_ne_zero.mpr (ne_zero_of_irreducible_X_pow_sub_C H)
  by_cases hn' : n = 1
  · rw [hn', pow_one]; exact separable_X_sub_C
  have ⟨ζ, hζ⟩ := hζ
  rw [mem_primitiveRoots (Nat.pos_of_ne_zero <| ne_zero_of_irreducible_X_pow_sub_C H)] at hζ
  rw [← separable_map (algebraMap K K[n√a]), Polynomial.map_sub, Polynomial.map_pow, map_C, map_X,
    AdjoinRoot.algebraMap_eq,
    X_pow_sub_C_eq_prod (hζ.map_of_injective (algebraMap K _).injective) hn
    (root_X_pow_sub_C_pow n a), separable_prod_X_sub_C_iff']
  exact (hζ.map_of_injective (algebraMap K K[n√a]).injective).injOn_pow_mul
    (root_X_pow_sub_C_ne_zero (lt_of_le_of_ne (show 1 ≤ n from hn) (Ne.symm hn')) _)

variable (n)

/-- The natural embedding of the roots of unity of `K` into `Gal(K[ⁿ√a]/K)`, by sending
`η ↦ (ⁿ√a ↦ η • ⁿ√a)`. Also see `autAdjoinRootXPowSubC` for the `AlgEquiv` version. -/
noncomputable
def autAdjoinRootXPowSubCHom :
    rootsOfUnity n K →* (K[n√a] →ₐ[K] K[n√a]) where
  toFun η := liftAlgHom (X ^ n - C a) (Algebra.ofId _ _) (((η : Kˣ) : K) • (root _) : K[n√a]) <| by
    have := (mem_rootsOfUnity' _ _).mp η.prop
    change aeval _ _ = _
    rw [map_sub, map_pow, aeval_C, aeval_X, Algebra.smul_def, mul_pow, root_X_pow_sub_C_pow,
      AdjoinRoot.algebraMap_eq, ← map_pow, this, map_one, one_mul, sub_self]
  map_one' := algHom_ext <| by simp
  map_mul' := fun ε η ↦ algHom_ext <| by simp [mul_smul, smul_comm ((ε : Kˣ) : K)]

/-- The natural embedding of the roots of unity of `K` into `Gal(K[ⁿ√a]/K)`, by sending
`η ↦ (ⁿ√a ↦ η • ⁿ√a)`. This is an isomorphism when `K` contains a primitive root of unity.
See `autAdjoinRootXPowSubCEquiv`. -/
noncomputable
def autAdjoinRootXPowSubC :
    rootsOfUnity n K →* (K[n√a] ≃ₐ[K] K[n√a]) :=
  (AlgEquiv.algHomUnitsEquiv _ _).toMonoidHom.comp (autAdjoinRootXPowSubCHom n a).toHomUnits

variable {n}

set_option backward.isDefEq.respectTransparency.types false in
lemma autAdjoinRootXPowSubC_root (η) :
    autAdjoinRootXPowSubC n a η (root _) = ((η : Kˣ) : K) • root _ := by
  dsimp [autAdjoinRootXPowSubC, autAdjoinRootXPowSubCHom, AlgEquiv.algHomUnitsEquiv]
  exact liftAlgHom_root _ (Algebra.ofId _ _) ..

variable {a}

/-- The inverse function of `autAdjoinRootXPowSubC` if `K` has all roots of unity.
See `autAdjoinRootXPowSubCEquiv`. -/
noncomputable
def AdjoinRootXPowSubCEquivToRootsOfUnity [NeZero n] (σ : K[n√a] ≃ₐ[K] K[n√a]) :
    rootsOfUnity n K :=
  letI := Fact.mk H
  letI : IsDomain K[n√a] := inferInstance
  letI := Classical.decEq K
  (rootsOfUnityEquivOfPrimitiveRoots (n := n) (algebraMap K K[n√a]).injective hζ).symm
    (rootsOfUnity.mkOfPowEq (if a = 0 then 1 else σ (root _) / root _) (by
    -- The if is needed in case `n = 1` and `a = 0` and `K[n√a] = K`.
    split
    · exact one_pow _
    rw [div_pow, ← map_pow]
    simp only [root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
    rw [div_self]
    rwa [Ne, map_eq_zero_iff _ (algebraMap K _).injective]))

/-- The equivalence between the roots of unity of `K` and `Gal(K[ⁿ√a]/K)`. -/
noncomputable
def autAdjoinRootXPowSubCEquiv [NeZero n] :
    rootsOfUnity n K ≃* (K[n√a] ≃ₐ[K] K[n√a]) where
  __ := autAdjoinRootXPowSubC n a
  invFun := AdjoinRootXPowSubCEquivToRootsOfUnity hζ H
  left_inv := by
    intro η
    have := Fact.mk H
    have : IsDomain K[n√a] := inferInstance
    let : Algebra K K[n√a] := inferInstance
    apply (rootsOfUnityEquivOfPrimitiveRoots (algebraMap K K[n√a]).injective hζ).injective
    ext
    simp only [AdjoinRoot.algebraMap_eq, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      autAdjoinRootXPowSubC_root, Algebra.smul_def, MulEquiv.apply_symm_apply,
      rootsOfUnity.val_mkOfPowEq_coe, val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe,
      AdjoinRootXPowSubCEquivToRootsOfUnity]
    split_ifs with h
    · obtain rfl := not_imp_not.mp (fun hn ↦ ne_zero_of_irreducible_X_pow_sub_C' hn H) h
      have : (η : Kˣ) = 1 := (pow_one _).symm.trans η.prop
      simp only [this, Units.val_one, map_one]
    · exact mul_div_cancel_right₀ _ (root_X_pow_sub_C_ne_zero' (NeZero.pos n) h)
  right_inv := by
    intro e
    have := Fact.mk H
    let : Algebra K K[n√a] := inferInstance
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    simp only [AdjoinRootXPowSubCEquivToRootsOfUnity, AdjoinRoot.algebraMap_eq, OneHom.toFun_eq_coe,
      MonoidHom.toOneHom_coe, AlgEquiv.coe_toAlgHom, autAdjoinRootXPowSubC_root, Algebra.smul_def]
    rw [rootsOfUnityEquivOfPrimitiveRoots_symm_apply, rootsOfUnity.val_mkOfPowEq_coe]
    split_ifs with h
    · obtain rfl := not_imp_not.mp (fun hn ↦ ne_zero_of_irreducible_X_pow_sub_C' hn H) h
      rw [(pow_one _).symm.trans (root_X_pow_sub_C_pow 1 a), one_mul,
        ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
    · refine div_mul_cancel₀ _ (root_X_pow_sub_C_ne_zero' (NeZero.pos n) h)

lemma autAdjoinRootXPowSubCEquiv_root [NeZero n] (η) :
    autAdjoinRootXPowSubCEquiv hζ H η (root _) = ((η : Kˣ) : K) • root _ :=
  autAdjoinRootXPowSubC_root a η

lemma autAdjoinRootXPowSubCEquiv_symm_smul [NeZero n] (σ) :
    ((autAdjoinRootXPowSubCEquiv hζ H).symm σ : Kˣ) • (root _ : K[n√a]) = σ (root _) := by
  have := Fact.mk H
  simp only [autAdjoinRootXPowSubCEquiv, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
    MulEquiv.symm_mk, MulEquiv.coe_mk, Equiv.coe_fn_symm_mk, AdjoinRootXPowSubCEquivToRootsOfUnity,
    AdjoinRoot.algebraMap_eq, rootsOfUnity.mkOfPowEq, Units.smul_def, Algebra.smul_def,
    rootsOfUnityEquivOfPrimitiveRoots_symm_apply, Units.val_ofPowEqOne, ite_mul, one_mul]
  simp_rw [← root_X_pow_sub_C_eq_zero_iff H]
  split_ifs with h
  · rw [h, map_zero]
  · rw [div_mul_cancel₀ _ h]

end AdjoinRoot

/-! ### Galois Group of `IsSplittingField K L (X ^ n - C a)` -/

section IsSplittingField

variable {a}
variable {L : Type*} [Field L] [Algebra K L] [IsSplittingField K L (X ^ n - C a)]

include hζ in
lemma isSplittingField_AdjoinRoot_X_pow_sub_C :
    haveI := Fact.mk H
    letI : Algebra K K[n√a] := inferInstance
    IsSplittingField K K[n√a] (X ^ n - C a) := by
  have := Fact.mk H
  let : Algebra K K[n√a] := inferInstance
  constructor
  · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    have ⟨_, hζ⟩ := hζ
    rw [mem_primitiveRoots (Nat.pos_of_ne_zero <| ne_zero_of_irreducible_X_pow_sub_C H)] at hζ
    exact X_pow_sub_C_splits_of_isPrimitiveRoot (hζ.map_of_injective (algebraMap K _).injective)
      (root_X_pow_sub_C_pow n a)
  · rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top]
    apply Algebra.adjoin_mono
    have := ne_zero_of_irreducible_X_pow_sub_C H
    rw [Set.singleton_subset_iff, mem_rootSet_of_ne (X_pow_sub_C_ne_zero
      (Nat.pos_of_ne_zero this) a), aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]

variable {α : L} (hα : α ^ n = algebraMap K L a)

/-- Suppose `L/K` is the splitting field of `Xⁿ - a`, then a choice of `ⁿ√a` gives an equivalence of
`L` with `K[n√a]`. -/
noncomputable
def adjoinRootXPowSubCEquiv (hζ : (primitiveRoots n K).Nonempty) (H : Irreducible (X ^ n - C a))
    (hα : α ^ n = algebraMap K L a) : K[n√a] ≃ₐ[K] L :=
  .ofBijective (AdjoinRoot.liftAlgHom (X ^ n - C a) (Algebra.ofId _ _) α (by simp [hα])) <| by
    have := Fact.mk H
    let := isSplittingField_AdjoinRoot_X_pow_sub_C hζ H
    refine ⟨(liftAlgHom (X ^ n - C a) _ α _).injective, ?_⟩
    rw [← AlgHom.range_eq_top, ← IsSplittingField.adjoin_rootSet _ (X ^ n - C a),
      eq_comm, Splits.adjoin_rootSet_eq_range, IsSplittingField.adjoin_rootSet]
    exact IsSplittingField.splits _ _

lemma adjoinRootXPowSubCEquiv_root :
    adjoinRootXPowSubCEquiv hζ H hα (root _) = α := by
  rw [adjoinRootXPowSubCEquiv, AlgEquiv.coe_ofBijective, liftAlgHom_root]

lemma adjoinRootXPowSubCEquiv_symm_eq_root :
    (adjoinRootXPowSubCEquiv hζ H hα).symm α = root _ := by
  apply (adjoinRootXPowSubCEquiv hζ H hα).injective
  rw [(adjoinRootXPowSubCEquiv hζ H hα).apply_symm_apply, adjoinRootXPowSubCEquiv_root]

include hζ H hα in
lemma Algebra.adjoin_root_eq_top_of_isSplittingField :
    Algebra.adjoin K {α} = ⊤ := by
  apply Subalgebra.map_injective (B := K[n√a]) (f := (adjoinRootXPowSubCEquiv hζ H hα).symm)
    (adjoinRootXPowSubCEquiv hζ H hα).symm.injective
  rw [Algebra.map_top, (AlgHom.range_eq_top _).mpr
    (adjoinRootXPowSubCEquiv hζ H hα).symm.surjective, AlgHom.map_adjoin,
    Set.image_singleton, AlgEquiv.coe_toAlgHom, adjoinRootXPowSubCEquiv_symm_eq_root,
      adjoinRoot_eq_top]

include hζ H hα in
lemma IntermediateField.adjoin_root_eq_top_of_isSplittingField :
    K⟮α⟯ = ⊤ := by
  refine (IntermediateField.eq_adjoin_of_eq_algebra_adjoin _ _ _ ?_).symm
  exact (Algebra.adjoin_root_eq_top_of_isSplittingField hζ H hα).symm

variable (a) (L)

/-- An arbitrary choice of `ⁿ√a` in the splitting field of `Xⁿ - a`. -/
noncomputable
abbrev rootOfSplitsXPowSubC (hn : 0 < n) (a : K)
    (L) [Field L] [Algebra K L] [IsSplittingField K L (X ^ n - C a)] : L :=
  (rootOfSplits (IsSplittingField.splits L (X ^ n - C a))
      (by simpa [degree_X_pow_sub_C hn] using Nat.pos_iff_ne_zero.mp hn))

lemma rootOfSplitsXPowSubC_pow [NeZero n] :
    (rootOfSplitsXPowSubC (NeZero.pos n) a L) ^ n = algebraMap K L a := by
  have := eval_rootOfSplits (IsSplittingField.splits L (X ^ n - C a))
    (by simp [degree_X_pow_sub_C (NeZero.pos n), NeZero.ne n])
  simpa only [eval_map, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] using this

variable {a}

/-- Suppose `L/K` is the splitting field of `Xⁿ - a`, then `Gal(L/K)` is isomorphic to the
roots of unity in `K` if `K` contains all of them.
Note that this does not depend on a choice of `ⁿ√a`. -/
noncomputable
def autEquivRootsOfUnity [NeZero n] :
    Gal(L/K) ≃* (rootsOfUnity n K) :=
  (AlgEquiv.autCongr (adjoinRootXPowSubCEquiv hζ H (rootOfSplitsXPowSubC_pow a L)).symm).trans
    (autAdjoinRootXPowSubCEquiv hζ H).symm

lemma autEquivRootsOfUnity_apply_rootOfSplit [NeZero n] (σ : Gal(L/K)) :
    σ (rootOfSplitsXPowSubC (NeZero.pos n) a L) =
      autEquivRootsOfUnity hζ H L σ • (rootOfSplitsXPowSubC (NeZero.pos n) a L) := by
  obtain ⟨η, rfl⟩ := (autEquivRootsOfUnity hζ H L).symm.surjective σ
  rw [MulEquiv.apply_symm_apply, autEquivRootsOfUnity]
  simp only [MulEquiv.symm_trans_apply, AlgEquiv.autCongr_symm, AlgEquiv.symm_symm,
    MulEquiv.symm_symm, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
    adjoinRootXPowSubCEquiv_symm_eq_root, autAdjoinRootXPowSubCEquiv_root, map_smul,
    adjoinRootXPowSubCEquiv_root]
  rfl

include hα in
lemma autEquivRootsOfUnity_smul [NeZero n] (σ : Gal(L/K)) :
    autEquivRootsOfUnity hζ H L σ • α = σ α := by
  have ⟨ζ, hζ'⟩ := hζ
  have hn := NeZero.pos n
  rw [mem_primitiveRoots hn] at hζ'
  rw [← mem_nthRoots hn, (hζ'.map_of_injective (algebraMap K L).injective).nthRoots_eq
    (rootOfSplitsXPowSubC_pow a L)] at hα
  simp only [Multiset.mem_map, Multiset.mem_range] at hα
  obtain ⟨i, _, rfl⟩ := hα
  simp only [← map_pow, ← Algebra.smul_def, map_smul,
    autEquivRootsOfUnity_apply_rootOfSplit hζ H L]
  exact smul_comm _ _ _

/-- Suppose `L/K` is the splitting field of `Xⁿ - a`, and `ζ` is an `n`-th primitive root of unity
in `K`, then `Gal(L/K)` is isomorphic to `ZMod n`. -/
noncomputable
def autEquivZmod [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    Gal(L/K) ≃* Multiplicative (ZMod n) :=
  haveI hn := ne_zero_of_irreducible_X_pow_sub_C H
  (autEquivRootsOfUnity ⟨ζ, (mem_primitiveRoots <| Nat.pos_of_ne_zero hn).mpr hζ⟩ H L).trans
    ((MulEquiv.subgroupCongr (IsPrimitiveRoot.zpowers_eq (hζ.isUnit_unit' hn)).symm).trans
        (hζ.isUnit_unit' hn).zmodEquivZPowers.symm.toMultiplicativeRight)

include hα in
lemma autEquivZmod_symm_apply_intCast [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (m : ℤ) :
    (autEquivZmod H L hζ).symm (Multiplicative.ofAdd (m : ZMod n)) α = ζ ^ m • α := by
  have hn := Nat.pos_iff_ne_zero.mpr (ne_zero_of_irreducible_X_pow_sub_C H)
  rw [← autEquivRootsOfUnity_smul ⟨ζ, (mem_primitiveRoots hn).mpr hζ⟩ H L hα]
  simp [MulEquiv.subgroupCongr_symm_apply, Subgroup.smul_def, Units.smul_def, autEquivZmod]

include hα in
lemma autEquivZmod_symm_apply_natCast [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (m : ℕ) :
    (autEquivZmod H L hζ).symm (Multiplicative.ofAdd (m : ZMod n)) α = ζ ^ m • α := by
  simpa only [Int.cast_natCast, zpow_natCast] using autEquivZmod_symm_apply_intCast H L hα hζ m

include hζ H in
lemma isCyclic_of_isSplittingField_X_pow_sub_C [NeZero n] : IsCyclic Gal(L/K) :=
  have hn := Nat.pos_iff_ne_zero.mpr (ne_zero_of_irreducible_X_pow_sub_C H)
  isCyclic_of_surjective _
    (autEquivZmod H _ <| (mem_primitiveRoots hn).mp hζ.choose_spec).symm.surjective

include hζ H in
lemma isGalois_of_isSplittingField_X_pow_sub_C : IsGalois K L :=
  IsGalois.of_separable_splitting_field (separable_X_pow_sub_C_of_irreducible hζ a H)

include hζ H in
lemma finrank_of_isSplittingField_X_pow_sub_C : Module.finrank K L = n := by
  have := Polynomial.IsSplittingField.finiteDimensional L (X ^ n - C a)
  have := isGalois_of_isSplittingField_X_pow_sub_C hζ H L
  have hn := Nat.pos_iff_ne_zero.mpr (ne_zero_of_irreducible_X_pow_sub_C H)
  have : NeZero n := ⟨ne_zero_of_irreducible_X_pow_sub_C H⟩
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr ((autEquivZmod H L <|
    (mem_primitiveRoots hn).mp hζ.choose_spec).toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]

end IsSplittingField

/-! ### Cyclic extensions of order `n` when `K` has all `n`-th roots of unity. -/

section IsCyclic

variable {L} [Field L] [Algebra K L] [FiniteDimensional K L]
variable (hK : (primitiveRoots (Module.finrank K L) K).Nonempty)

open Module
variable (K L)

include hK in
/-- If `L/K` is a cyclic extension of degree `n`, and `K` contains all `n`-th roots of unity,
then `L = K[α]` for some `α ^ n ∈ K`. -/
lemma exists_root_adjoin_eq_top_of_isCyclic [IsGalois K L] [IsCyclic Gal(L/K)] :
    ∃ (α : L), α ^ (finrank K L) ∈ Set.range (algebraMap K L) ∧ K⟮α⟯ = ⊤ := by
  -- Let `ζ` be an `n`-th root of unity, and `σ` be a generator of `Gal(L/K)`.
  have ⟨ζ, hζ⟩ := hK
  rw [mem_primitiveRoots finrank_pos] at hζ
  obtain ⟨σ, hσ⟩ := ‹IsCyclic Gal(L/K)›
  have hσ' := orderOf_eq_card_of_forall_mem_zpowers hσ
  -- Since the minimal polynomial of `σ` over `K` is `Xⁿ - 1`,
  -- `σ` has an eigenvector `v` with eigenvalue `ζ`.
  have : IsRoot (minpoly K σ.toLinearMap) ζ := by
    rw [IsGalois.card_aut_eq_finrank] at hσ'
    simpa [minpoly_algEquiv_toLinearMap σ (isOfFinOrder_of_finite σ), hσ',
      sub_eq_zero] using hζ.pow_eq_one
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot this).exists_hasEigenvector
  have hv' := hv.pow_apply
  simp_rw [← AlgEquiv.pow_toLinearMap, AlgEquiv.toLinearMap_apply] at hv'
  -- We claim that `v` is the desired root.
  refine ⟨v, ?_, ?_⟩
  · -- Since `v ^ n` is fixed by `σ` (`σ (v ^ n) = ζ ^ n • v ^ n = v ^ n`), it is in `K`.
    rw [← IntermediateField.mem_bot,
      ← OrderIso.map_bot IsGalois.intermediateFieldEquivSubgroup.symm]
    intro ⟨σ', hσ'⟩
    obtain ⟨n, rfl : σ ^ n = σ'⟩ := mem_powers_iff_mem_zpowers.mpr (hσ σ')
    rw [smul_pow', Submonoid.smul_def, AlgEquiv.smul_def, hv', smul_pow, ← pow_mul,
      mul_comm, pow_mul, hζ.pow_eq_one, one_pow, one_smul]
  · -- Since `σ` does not fix `K⟮α⟯`, `K⟮α⟯` is `L`.
    apply IsGalois.intermediateFieldEquivSubgroup.injective
    rw [TopHomClass.map_top, eq_top_iff]
    intro σ' hσ'
    obtain ⟨n, rfl : σ ^ n = σ'⟩ := mem_powers_iff_mem_zpowers.mpr (hσ σ')
    have := hσ' ⟨v, IntermediateField.mem_adjoin_simple_self K v⟩
    simp only [AlgEquiv.smul_def, hv'] at this
    conv_rhs at this => rw [← one_smul K v]
    obtain ⟨k, rfl⟩ := hζ.dvd_of_pow_eq_one n (smul_left_injective K hv.2 this)
    rw [pow_mul, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one', one_pow]
    exact one_mem _

variable {K L}

lemma irreducible_X_pow_sub_C_of_root_adjoin_eq_top
    {a : K} {α : L} (ha : α ^ (finrank K L) = algebraMap K L a) (hα : K⟮α⟯ = ⊤) :
    Irreducible (X ^ (finrank K L) - C a) := by
  have : X ^ (finrank K L) - C a = minpoly K α := by
    refine minpoly.unique _ _ (monic_X_pow_sub_C _ finrank_pos.ne.symm) ?_ ?_
    · simp only [aeval_def, eval₂_sub, eval₂_X_pow, ha, eval₂_C, sub_self]
    · intro q hq hq'
      refine le_trans ?_ (degree_le_of_dvd (minpoly.dvd _ _ hq') hq.ne_zero)
      rw [degree_X_pow_sub_C finrank_pos,
        degree_eq_natDegree (minpoly.ne_zero (IsIntegral.of_finite K α)),
        ← IntermediateField.adjoin.finrank (IsIntegral.of_finite K α), hα, Nat.cast_le]
      exact (finrank_top K L).ge
  exact this ▸ minpoly.irreducible (IsIntegral.of_finite K α)

include hK in
lemma isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top
    {a : K} {α : L} (ha : α ^ (finrank K L) = algebraMap K L a) (hα : K⟮α⟯ = ⊤) :
    IsSplittingField K L (X ^ (finrank K L) - C a) := by
  constructor
  · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    have ⟨_, hζ⟩ := hK
    rw [mem_primitiveRoots finrank_pos] at hζ
    exact X_pow_sub_C_splits_of_isPrimitiveRoot (hζ.map_of_injective (algebraMap K _).injective) ha
  · rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← hα,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite K α)]
    apply Algebra.adjoin_mono
    rw [Set.singleton_subset_iff, mem_rootSet_of_ne (X_pow_sub_C_ne_zero finrank_pos a),
      aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, ha, sub_self]

end IsCyclic

open Module in
/--
Suppose `L/K` is a finite extension of dimension `n`,
and `K` contains a primitive`n`-th root of unity.
Then `L/K` is cyclic iff
`L` is a splitting field of some irreducible polynomial of the form `Xⁿ - a : K[X]` iff
`L = K[α]` for some `αⁿ ∈ K`.
-/
lemma isCyclic_tfae (K L) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (hK : (primitiveRoots (Module.finrank K L) K).Nonempty) :
    List.TFAE [
      IsGalois K L ∧ IsCyclic Gal(L/K),
      ∃ a : K, Irreducible (X ^ (finrank K L) - C a) ∧
        IsSplittingField K L (X ^ (finrank K L) - C a),
      ∃ (α : L), α ^ (finrank K L) ∈ Set.range (algebraMap K L) ∧ K⟮α⟯ = ⊤] := by
  have : NeZero (Module.finrank K L) := NeZero.of_pos finrank_pos
  tfae_have 1 → 3
  | ⟨inst₁, inst₂⟩ => exists_root_adjoin_eq_top_of_isCyclic K L hK
  tfae_have 3 → 2
  | ⟨α, ⟨a, ha⟩, hα⟩ => ⟨a, irreducible_X_pow_sub_C_of_root_adjoin_eq_top ha.symm hα,
      isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top hK ha.symm hα⟩
  tfae_have 2 → 1
  | ⟨a, H, inst⟩ => ⟨isGalois_of_isSplittingField_X_pow_sub_C hK H L,
      isCyclic_of_isSplittingField_X_pow_sub_C hK H L⟩
  tfae_finish
