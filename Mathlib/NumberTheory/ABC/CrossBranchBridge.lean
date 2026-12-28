/-
Copyright (c) 2026 Muhammed Miraç Özer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammed Miraç Özer
-/
module

public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-!
# Cross-Branch Pure-Mathlib Equivalence & Cutoff Bridge for the *abc* Conjecture

This standalone, minimal-import module bridges the formalization conventions used across:
- `lsernau/abc-lean` (`lsernau/abc-lean`): Mathlib's `UniqueFactorizationMonoid.radical`, `a.Coprime b`,
  non-strict constant inequality `c ≤ K * rad(abc)^(1+ε)`, finiteness, and `ℤ` forms;
- `openai/math` (`OAI.NumberTheory.ABC`, Branch B): custom `n.primeFactors.prod id`,
  pairwise coprimality of `{a, b, c}`, strict inequality `c < K * rad(abc)^(1+ε)`,
  logarithmic quality `log c / log rad(abc) > 1 + ε`, and `Effective.log_radical_bound`
  `(1 - η) * log c < log rad(abc)`;
- `cghart/alpoge-statements-audit`: `∏ p ∈ m.primeFactors, p`.

It also proves a generalized sharp cutoff bound `c < K ^ ((1 + ε) / (ε - δ))` for any
`0 < δ < ε`, strictly generalizing the hard-coded `δ = ε / 2` bound used in both branches,
a Frey-curve discriminant corollary `16 * (abc)^2 ≤ 16 * K^6 * rad(abc)^(6 + 6ε)`, and a
concrete `(1, 8, 9)` high-quality witness (`6^(6/5) < 9`, hence `quality 1 8 9 > 6/5 = 1.2`).

Zero `sorry`, zero custom axioms, zero dependencies outside Mathlib4.
-/

open UniqueFactorizationMonoid Real

namespace NumberTheory.ABC.Bridge

/-- Custom radical used in `openai/math` (`n.primeFactors.prod id`). -/
def oaiRadical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Classical logarithmic quality `q(a, b, c) = log c / log rad(a b c)`. -/
noncomputable def quality (a b c : ℕ) : ℝ :=
  Real.log (c : ℝ) / Real.log ((radical (a * b * c) : ℕ) : ℝ)

/-- Positive-natural constant-multiplier *abc* with non-strict inequality (`≤`, Branch A). -/
def AbcConstantLe (ε : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

/-- Positive-natural constant-multiplier *abc* with strict inequality (`<`, Branch B). -/
def AbcConstantLt (ε : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

/-- Finiteness form of *abc*: finitely many triples with `rad(abc)^(1+ε) < c`. -/
def AbcFinite (ε : ℝ) : Prop :=
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
    ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c}.Finite

/-- Quality form of *abc*: finitely many triples with `q(a, b, c) > 1 + ε`. -/
def AbcQualityFinite (ε : ℝ) : Prop :=
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
    1 + ε < quality a b c}.Finite

/-- Signed-integer form of *abc* (Branch A `Theorems.abc_int`). -/
def AbcInt (ε : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c →
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * ((radical (a * b * c) : ℤ) : ℝ) ^ (1 + ε)

/-- **Theorem 1.** The custom radical `n.primeFactors.prod id` (`openai/math` and `cghart/alpoge-statements-audit`) equals
Mathlib's `UniqueFactorizationMonoid.radical n` for every natural number `n`. -/
theorem natPrimeFactorsProd_eq_radical (n : ℕ) :
    oaiRadical n = radical n := by
  unfold oaiRadical
  rw [Nat.radical_eq_prod_primeFactors]
  rfl

/-- **Theorem 2.** When `a + b = c`, pairwise coprimality of `{a, b, c}` (`openai/math`) is equivalent
to `a.Coprime b` (`lsernau/abc-lean`). -/
theorem pairwise_coprime_triple_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ↔ a.Coprime b := by
  constructor
  · intro hp
    by_cases hab : a = b
    · subst hab
      have hac : a.Coprime c := hp (by simp) (by simp) (by omega)
      have h : a.Coprime (a + a) := hadd ▸ hac
      rw [Nat.coprime_self_add_right] at h
      exact h
    · exact hp (by simp) (by simp) hab
  · intro hab
    have hac : a.Coprime c := hadd ▸ Nat.coprime_self_add_right.mpr hab
    have hbc : b.Coprime c := by
      have h1 : b.Coprime (b + a) := Nat.coprime_self_add_right.mpr hab.symm
      rwa [add_comm, hadd] at h1
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim

/-- **Theorem 3.** Non-strict (`≤`, Branch A) and strict (`<`, Branch B) constant-multiplier
*abc* statements are logically equivalent for every `ε : ℝ`. -/
theorem abcConstantLe_iff_abcConstantLt (ε : ℝ) :
    AbcConstantLe ε ↔ AbcConstantLt ε := by
  constructor
  · rintro ⟨K, hK, hbound⟩
    refine ⟨K + 1, by linarith, fun a b c ha hb _ hp hadd => ?_⟩
    have hab : a.Coprime b := (pairwise_coprime_triple_iff ha hb hadd).mp hp
    have hR : (0 : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) := by
      exact_mod_cast Nat.radical_pos (a * b * c)
    exact lt_of_le_of_lt (hbound a b c ha hb hab hadd)
      (mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hR _))
  · rintro ⟨K, hK, hbound⟩
    refine ⟨K, hK, fun a b c ha hb hab hadd => ?_⟩
    have hc : 0 < c := by omega
    have hp := (pairwise_coprime_triple_iff ha hb hadd).mpr hab
    exact (hbound a b c ha hb hc hp hadd).le

/-- **Theorem 4 (Sharp Generalized Cutoff).** If `c ≤ K * R^(1+δ)` and `R^(1+ε) < c` with
`0 < δ < ε`, `K > 0`, and `R > 0`, then `c < K ^ ((1 + ε) / (ε - δ))`. Choosing `δ = ε / 2`
recovers the weaker hard-coded exponent `2 + 2 / ε` used in both formalizations. -/
theorem explicit_cutoff_of_constant_bound {c R K δ ε : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hδ : 0 < δ) (hδε : δ < ε)
    (hupper : c ≤ K * R ^ (1 + δ)) (hexc : R ^ (1 + ε) < c) :
    c < K ^ ((1 + ε) / (ε - δ)) := by
  have hdiff : 0 < ε - δ := sub_pos.mpr hδε
  have hRpow : R ^ (ε - δ) < K := by
    refine lt_of_mul_lt_mul_right (a := R ^ (1 + δ)) ?_ (Real.rpow_pos_of_pos hR _).le
    rw [← Real.rpow_add hR, show ε - δ + (1 + δ) = 1 + ε by ring]
    exact lt_of_lt_of_le hexc hupper
  have hRlt : R < K ^ ((ε - δ)⁻¹) :=
    (Real.lt_rpow_inv_iff_of_pos hR.le hK.le hdiff).mpr hRpow
  have hbound' : c < K * (K ^ ((ε - δ)⁻¹)) ^ (1 + δ) :=
    lt_of_le_of_lt hupper (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hR.le hRlt (by linarith)) hK)
  have hexp : K * (K ^ ((ε - δ)⁻¹)) ^ (1 + δ) = K ^ ((1 + ε) / (ε - δ)) := by
    rw [← Real.rpow_mul hK.le]
    calc K * K ^ ((ε - δ)⁻¹ * (1 + δ))
        = K ^ (1 : ℝ) * K ^ ((ε - δ)⁻¹ * (1 + δ)) := by rw [Real.rpow_one]
      _ = K ^ (1 + (ε - δ)⁻¹ * (1 + δ)) := (Real.rpow_add hK _ _).symm
      _ = K ^ ((1 + ε) / (ε - δ)) := by
          congr 1
          field_simp [hdiff.ne']
          ring
  rwa [hexp] at hbound'

/-- **Theorem 5.** For any `0 < δ < ε`, `AbcConstantLe δ` implies `AbcFinite ε` using the sharp
generalized cutoff `K ^ ((1 + ε) / (ε - δ))`. -/
theorem abcConstantLe_implies_finiteExceptions {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (h : AbcConstantLe δ) : AbcFinite ε := by
  obtain ⟨K, hK, hbound⟩ := h
  obtain ⟨M, hM⟩ := exists_nat_ge (K ^ ((1 + ε) / (ε - δ)))
  refine (Set.finite_Iic (M, M, M)).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hab, hadd, hexc⟩
  have hR : (0 : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos (a * b * c)
  have hc_lt : (c : ℝ) < K ^ ((1 + ε) / (ε - δ)) :=
    explicit_cutoff_of_constant_bound hR hK hδ hδε (hbound a b c ha hb hab hadd) hexc
  have hcM : c ≤ M := by exact_mod_cast (hc_lt.le.trans hM)
  exact ⟨show a ≤ M by omega, show b ≤ M by omega, hcM⟩

/-- **Theorem 6 (Converse).** Finiteness of exceptions `AbcFinite ε` implies the uniform
constant-multiplier statement `AbcConstantLe ε`. -/
theorem finiteExceptions_implies_abcConstantLe {ε : ℝ} (hfin : AbcFinite ε) :
    AbcConstantLe ε := by
  let f : ℕ × ℕ × ℕ → ℝ :=
    fun t => (t.2.2 : ℝ) / ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ^ (1 + ε)
  let K : ℝ := 1 + ∑ t ∈ hfin.toFinset, f t
  have hf_nonneg : ∀ t, 0 ≤ f t := fun t => by
    apply div_nonneg (Nat.cast_nonneg _)
    have hR : (0 : ℝ) < ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.radical_pos _
    exact (Real.rpow_pos_of_pos hR _).le
  have hsum_nonneg : 0 ≤ ∑ t ∈ hfin.toFinset, f t := Finset.sum_nonneg fun t _ => hf_nonneg t
  refine ⟨K, by linarith, fun a b c ha hb hab hadd => ?_⟩
  have hRpos : (0 : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) := by
    have hR : (0 : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) := by
      exact_mod_cast Nat.radical_pos (a * b * c)
    exact Real.rpow_pos_of_pos hR _
  by_cases hexc : ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c
  · have hmem : (a, b, c) ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨ha, hb, hab, hadd, hexc⟩
    have hle_sum : f (a, b, c) ≤ ∑ t ∈ hfin.toFinset, f t :=
      Finset.single_le_sum (fun t _ => hf_nonneg t) hmem
    have hle_K : f (a, b, c) ≤ K := by linarith
    exact (div_le_iff₀ hRpos).mp hle_K
  · have hle : (c : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) := not_lt.mp hexc
    calc (c : ℝ) ≤ 1 * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) := by simpa using hle
      _ ≤ K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (by linarith) hRpos.le

/-- **Theorem 7.** For every `ε > 0`, the exception set `{rad(abc)^(1+ε) < c}` and the quality
set `{quality a b c > 1 + ε}` are identical; hence `AbcFinite ε ↔ AbcQualityFinite ε`. -/
theorem finiteExceptions_iff_qualityFinite {ε : ℝ} (_hε : 0 < ε) :
    AbcFinite ε ↔ AbcQualityFinite ε := by
  have heq :
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
        ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c} =
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
        1 + ε < quality a b c} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨ha, hb, hab, hadd, h⟩ <;> refine ⟨ha, hb, hab, hadd, ?_⟩
    · have habc2 : 2 ≤ a * b * c := by
        have hc2 : 2 ≤ c := by omega
        calc 2 ≤ c := hc2
          _ = 1 * 1 * c := by ring
          _ ≤ a * b * c := by gcongr <;> omega
      have hrad2 : 2 ≤ radical (a * b * c) := Nat.two_le_radical_iff.mpr habc2
      have hRpos : (0 : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < radical (a * b * c))
      have hlogR : 0 < Real.log ((radical (a * b * c) : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < radical (a * b * c)))
      have hlog_lt := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hRpos _)
        (by exact_mod_cast (by omega : 0 < c))).mpr h
      rw [Real.log_rpow hRpos] at hlog_lt
      exact (lt_div_iff₀ hlogR).mpr hlog_lt
    · unfold quality at h
      have habc2 : 2 ≤ a * b * c := by
        have hc2 : 2 ≤ c := by omega
        calc 2 ≤ c := hc2
          _ = 1 * 1 * c := by ring
          _ ≤ a * b * c := by gcongr <;> omega
      have hrad2 : 2 ≤ radical (a * b * c) := Nat.two_le_radical_iff.mpr habc2
      have hRpos : (0 : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < radical (a * b * c))
      have hlogR : 0 < Real.log ((radical (a * b * c) : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < radical (a * b * c)))
      have hlog_lt := (lt_div_iff₀ hlogR).mp h
      rw [← Real.log_rpow hRpos] at hlog_lt
      exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hRpos _)
        (by exact_mod_cast (by omega : 0 < c))).mp hlog_lt
  unfold AbcFinite AbcQualityFinite
  rw [heq]

/-- **Theorem 8.** Positive-natural *abc* and signed-integer *abc* are logically equivalent. -/
theorem abcConstantLe_iff_abcInt (ε : ℝ) :
    AbcConstantLe ε ↔ AbcInt ε := by
  have isCoprime_iff_nat : ∀ x y : ℤ, IsCoprime x y ↔ x.natAbs.Coprime y.natAbs := fun x y => by
    rw [Int.isCoprime_iff_gcd_eq_one, Nat.Coprime, Int.gcd]
  constructor
  · rintro ⟨K, hK, hbound⟩
    refine ⟨K, hK, fun a b c ha hb hc hcop hadd => ?_⟩
    have hab : a.natAbs.Coprime b.natAbs := (isCoprime_iff_nat a b).mp hcop
    have hac : a.natAbs.Coprime c.natAbs :=
      (isCoprime_iff_nat a c).mp (by simpa [← hadd] using hcop.mul_add_left_right 1)
    have hbc : b.natAbs.Coprime c.natAbs :=
      (isCoprime_iff_nat b c).mp (by simpa [← hadd] using hcop.symm.add_mul_left_right 1)
    have hcast : ((radical (a * b * c) : ℤ) : ℝ) =
        ((radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) : ℝ) := by
      have h1 : radical (a.natAbs * b.natAbs * c.natAbs) = radical (a * b * c) := by
        rw [← Int.natAbs_mul, ← Int.natAbs_mul, Int.radical_natAbs_eq_radical]
      exact_mod_cast h1.symm
    have hmax : ((max |a| (max |b| |c|) : ℤ) : ℝ) =
        ((max a.natAbs (max b.natAbs c.natAbs) : ℕ) : ℝ) := by
      have h1 : max |a| (max |b| |c|) = ((max a.natAbs (max b.natAbs c.natAbs) : ℕ) : ℤ) := by
        have ha' : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
        have hb' : |b| = (b.natAbs : ℤ) := Int.abs_eq_natAbs b
        have hc' : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
        rw [ha', hb', hc']
        omega
      rw [h1]
      norm_cast
    rw [hcast, hmax]
    obtain hsum | hsum | hsum : a.natAbs + b.natAbs = c.natAbs ∨
        a.natAbs + c.natAbs = b.natAbs ∨ b.natAbs + c.natAbs = a.natAbs := by omega
    · rw [show max a.natAbs (max b.natAbs c.natAbs) = c.natAbs by omega]
      exact hbound _ _ _ (by omega) (by omega) hab hsum
    · rw [show max a.natAbs (max b.natAbs c.natAbs) = b.natAbs by omega, mul_right_comm]
      exact hbound _ _ _ (by omega) (by omega) hac hsum
    · rw [show max a.natAbs (max b.natAbs c.natAbs) = a.natAbs by omega, mul_rotate]
      exact hbound _ _ _ (by omega) (by omega) hbc hsum
  · rintro ⟨K, hK, hbound⟩
    refine ⟨K, hK, fun a b c ha hb hab hadd => ?_⟩
    have hc : 0 < c := by omega
    have hcop : IsCoprime (a : ℤ) (b : ℤ) := (isCoprime_iff_nat a b).mpr hab
    have h := hbound a b c (by omega) (by omega) (by omega) hcop (by exact_mod_cast hadd)
    have hmax : max |(a : ℤ)| (max |(b : ℤ)| |(c : ℤ)|) = (c : ℤ) := by
      rw [abs_of_pos (by omega), abs_of_pos (by omega), abs_of_pos (by omega)]
      omega
    rw [hmax] at h
    have hrad : ((radical ((a : ℤ) * (b : ℤ) * (c : ℤ)) : ℤ) : ℝ) =
        ((radical (a * b * c) : ℕ) : ℝ) := by
      have h1 : radical ((a : ℤ) * (b : ℤ) * (c : ℤ)) = ((radical (a * b * c) : ℕ) : ℤ) := by
        have hm : (a : ℤ) * (b : ℤ) * (c : ℤ) = ((a * b * c : ℕ) : ℤ) := by push_cast; ring
        rw [hm, Int.radical_natCast]
      exact_mod_cast h1
    rw [hrad] at h
    simpa using h

/-- **Theorem 9 (Logarithmic Duality for Branch B's `Effective.log_radical_bound`).**
For `c > 0`, `R > 0`, and `η < 1`, the inequality `(1 - η) * log c < log R` is equivalent to
`c < R ^ (1 + ε)` where `ε = η / (1 - η)`. -/
theorem logRadicalBound_iff_rpow {c R η : ℝ} (hc : 0 < c) (hR : 0 < R) (hη1 : η < 1) :
    (1 - η) * Real.log c < Real.log R ↔ c < R ^ (1 + η / (1 - η)) := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hexp : 1 + η / (1 - η) = (1 - η)⁻¹ := by
    field_simp [h1η.ne']
    ring
  rw [hexp, ← Real.log_lt_log_iff hc (Real.rpow_pos_of_pos hR _), Real.log_rpow hR]
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h (inv_pos.mpr h1η)
    simpa [← mul_assoc, h1η.ne'] using this
  · intro h
    have := mul_lt_mul_of_pos_left h h1η
    simpa [← mul_assoc, h1η.ne'] using this

/-- **Theorem 10 (Frey–Szpiro Discriminant Bridge).** If `c ≤ K * rad(abc)^(1+ε)` for a coprime
positive triple `a + b = c`, then the Frey-curve discriminant magnitude `16 * (a * b * c)^2`
satisfies `16 * (a * b * c)^2 ≤ 16 * K^6 * rad(abc)^(6 + 6ε)`. -/
theorem frey_discriminant_bound_of_abc {a b c : ℕ} {K ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) (_hK : 0 < K)
    (hbound : (c : ℝ) ≤ K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)) :
    (16 : ℝ) * ((a * b * c : ℕ) : ℝ) ^ 2 ≤
      16 * K ^ 6 * ((radical (a * b * c) : ℕ) : ℝ) ^ (6 + 6 * ε) := by
  have hR : (0 : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos (a * b * c)
  have habc_le : ((a * b * c : ℕ) : ℝ) ≤ (c : ℝ) ^ 3 := by
    have h1 : a ≤ c := by omega
    have h2 : b ≤ c := by omega
    have hmul : a * b * c ≤ c ^ 3 := by
      calc a * b * c ≤ c * c * c := by gcongr
        _ = c ^ 3 := by ring
    exact_mod_cast hmul
  have hsq : ((a * b * c : ℕ) : ℝ) ^ 2 ≤ (c : ℝ) ^ 6 := by
    calc ((a * b * c : ℕ) : ℝ) ^ 2 ≤ ((c : ℝ) ^ 3) ^ 2 := by gcongr
      _ = (c : ℝ) ^ 6 := by ring
  have hc6 : (c : ℝ) ^ 6 ≤ K ^ 6 * ((radical (a * b * c) : ℕ) : ℝ) ^ (6 + 6 * ε) := by
    calc (c : ℝ) ^ 6
        ≤ (K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)) ^ 6 := by gcongr
      _ = K ^ 6 * (((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)) ^ (6 : ℕ) := mul_pow _ _ _
      _ = K ^ 6 * ((radical (a * b * c) : ℕ) : ℝ) ^ (6 + 6 * ε) := by
          congr 1
          rw [← Real.rpow_natCast (((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)) 6,
              ← Real.rpow_mul hR.le]
          congr 1; push_cast; ring
  calc (16 : ℝ) * ((a * b * c : ℕ) : ℝ) ^ 2
      ≤ 16 * (c : ℝ) ^ 6 := by gcongr
    _ ≤ 16 * (K ^ 6 * ((radical (a * b * c) : ℕ) : ℝ) ^ (6 + 6 * ε)) := by gcongr
    _ = 16 * K ^ 6 * ((radical (a * b * c) : ℕ) : ℝ) ^ (6 + 6 * ε) := by ring

/-- **Theorem 11 (Concrete High-Quality Witness).** The triple `(1, 8, 9)` is coprime with
`1 + 8 = 9`, `rad(72) = 6`, and `6^(6/5) < 9` (hence `quality 1 8 9 > 6/5 = 1.2`). -/
theorem witness_1_8_9_quality_gt_1_2 :
    (1 : ℕ).Coprime 8 ∧ 1 + 8 = 9 ∧ oaiRadical (1 * 8 * 9) = 6 ∧
      ((radical (1 * 8 * 9) : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 5) < 9 ∧
      (1 : ℝ) + 1 / 5 < quality 1 8 9 := by
  have hpf : (72 : ℕ).primeFactors = {2, 3} := by
    have h72 : (72 : ℕ) = 2 ^ 3 * 3 ^ 2 := by norm_num
    rw [h72, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_pow _ (by norm_num), Nat.primeFactors_pow _ (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  have hrad_nat : oaiRadical (1 * 8 * 9) = 6 := by
    unfold oaiRadical
    rw [show 1 * 8 * 9 = 72 by norm_num, hpf]
    simp
  have hrad : radical (1 * 8 * 9) = 6 := by
    rw [← natPrimeFactorsProd_eq_radical]; exact hrad_nat
  have hpow : (6 : ℝ) ^ (1 + (1 : ℝ) / 5) < 9 := by
    have h65 : (6 : ℝ) ^ (6 : ℕ) < (9 : ℝ) ^ (5 : ℕ) := by norm_num
    have hlt : ((6 : ℝ) ^ (6 : ℕ)) ^ ((5 : ℝ)⁻¹) < ((9 : ℝ) ^ (5 : ℕ)) ^ ((5 : ℝ)⁻¹) :=
      Real.rpow_lt_rpow (by positivity) h65 (by positivity)
    rw [← Real.rpow_natCast (6 : ℝ) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6),
        ← Real.rpow_natCast (9 : ℝ) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9)] at hlt
    norm_num at hlt
    convert hlt using 2
    norm_num
  have hq : (1 : ℝ) + 1 / 5 < quality 1 8 9 := by
    unfold quality
    rw [hrad]
    have hlog6 : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
    have hlog := (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) _)
      (by norm_num : (0 : ℝ) < 9)).mpr hpow
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 6)] at hlog
    exact (lt_div_iff₀ hlog6).mpr hlog
  refine ⟨by decide, rfl, hrad_nat, ?_, hq⟩
  rw [hrad]
  simpa using hpow

end NumberTheory.ABC.Bridge
