/-
Copyright (c) 2025 Štěpán Holub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Štěpán Holub, Daniel Liao
-/
module

public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.Group.Nat

/-! # Periods of words (Lists)

This file defines the notion of a period of a word (list) and proves the Periodicity Lemma.
It also provides the correspondence between periods and *repetitions* (`n`-fold
concatenations `(replicate n l).flatten`), and a `Decidable` instance for `HasPeriod`.

## Implementation notes

The definition of a period is given in terms of self-overlap.
Equivalent characterizations in terms of indices and modular arithmetic are also provided.

## Tags

periodicity lemma, Fine-Wilf theorem, period, periodicity
-/

@[expose] public section

variable {α : Type _}

open Nat

namespace List
/--
`HasPeriod w p`, means that the list `w` has the period `p`,
which can be seen in two equivalent ways:
· The list `w` starts again after the prefix of length `p`. That is, `w` overlaps with itself
  with offset `p`.
· The element of `w` at index `i` is the same as the element at index `i + p`, for all `i`

The definition is given in terms of the self-overlap.
-/
def HasPeriod (w : List α) (p : ℕ) : Prop := w <+: take p w ++ w

instance [DecidableEq α] (w : List α) (p : ℕ) : Decidable (w.HasPeriod p) :=
  inferInstanceAs <| Decidable <| w <+: w.take p ++ w

/-- This is the equivalent definition of `HasPeriod w p` by indices. -/
lemma hasPeriod_iff_getElem? {p : ℕ} {w : List α} :
    HasPeriod w p ↔ ∀ i < w.length - p, w[i]? = w[i + p]? := by
  constructor
  · rw [HasPeriod]
    intro pref j len
    have i1 : j < w.length := by lia
    have i2 : j + p < w.length := by lia
    have min : p < w.length := by lia
    have : j + p - (List.take p w).length = j := by
      simp_all [min_eq_left_of_lt]
    simp_all [getElem_append_right, IsPrefix.getElem pref, min_eq_left_of_lt]
  · intro lhs
    rw [HasPeriod]
    have drop : drop p w <+: w := by
      simp only [prefix_iff_getElem?, length_drop, getElem_drop]
      intro i leni
      have len : i + p < w.length := by lia
      simp_all only [getElem?_pos, add_comm p i]
    rw [← prefix_append_right_inj (w.take p)] at drop
    simp_all

@[simp]
lemma hasPeriod_zero (w : List α) : HasPeriod w 0 := by
  simp [HasPeriod]

@[simp]
lemma HasPeriod.of_length_le {w : List α} {p : ℕ} (large : w.length ≤ p) : HasPeriod w p := by
  rw [HasPeriod]; simp [(take_eq_self_iff w).mpr large]

@[deprecated (since := "2026-12-19")] alias hasPeriod_of_length_le := HasPeriod.of_length_le

lemma hasPeriod_empty (p : ℕ) : HasPeriod ([] : List α) p := by
  simp

lemma HasPeriod.getElem?_mod (p i : ℕ) (w : List α) (per : HasPeriod w p)
    (less : i < w.length) : w[i % p]? = w[i]? := by
  by_cases p_zero : p = 0
  · rw [p_zero, mod_zero]
  · cases lt_or_ge i p with
    | inl small =>
        have eq : i % p = i := mod_eq_of_lt small
        rw [eq]
    | inr large =>
        have len' : i - p < w.length := by lia
        have IH : w[(i - p) % p]? = w[i - p]? := per.getElem?_mod p (i - p) w len'
        rw [hasPeriod_iff_getElem?] at per
        have minus : i - p < w.length - p := by lia
        have per' := per (i - p) minus
        simp only [large, Nat.sub_add_cancel] at per'
        have mod : i % p = (i - p) % p := mod_eq_sub_mod large
        aesop

/-- An equivalent definition of `HasPeriod w p` by modular equivalence on indices. -/
lemma hasPeriod_iff_forall_getElem?_mod {p : ℕ} {w : List α} :
    HasPeriod w p ↔ (∀ i < w.length, w[i]? = w[i % p]?) := by
  constructor
  · intro per i len
    exact Eq.symm (per.getElem?_mod p i w len)
  · intro mod
    rw [hasPeriod_iff_getElem?]
    intro i less
    rw [mod (i + p) (by lia), add_mod_right, mod i (by lia)]

/-- If `w` has a period `p`, then any of its factors has a period `p` as well. -/
lemma HasPeriod.factor {u v w : List α} {p : ℕ} (per : HasPeriod (u ++ v ++ w) p) :
    HasPeriod v p := by
  suffices ∀ j < v.length - p, v[j]? = v[j + p]? by simpa [hasPeriod_iff_getElem?]
  intro j len
  have shift_position : (u ++ (v ++ w))[j + u.length]? = v[j]? := by
    rw [getElem?_append_right, Nat.add_sub_cancel, getElem?_append_left]
    all_goals lia
  have shift_position' : (u ++ (v ++ w))[j + u.length + p]? = v[j + p]? := by
    have eq : j + u.length + p - u.length = j + p := by lia
    rw [getElem?_append_right]
    · rw [getElem?_append_left]
      · exact congrArg (getElem? v) eq
      · lia
    · lia
  have : ∀ i < u.length + (v.length + w.length) - p,
      (u ++ (v ++ w))[i]? = (u ++ (v ++ w))[i + p]? := by
    simp_all [hasPeriod_iff_getElem?]
  rw [← shift_position', ← shift_position]
  exact this (j + u.length) (by lia)

lemma HasPeriod.infix {u w : List α} {p : ℕ} (per : HasPeriod w p) (h : u <:+: w) :
    HasPeriod u p := by
  obtain ⟨s, t, rfl⟩ := h
  exact per.factor

lemma HasPeriod.drop_prefix {w : List α} (p : ℕ) (per : HasPeriod w p) :
    drop p w <+: w := by
  rw [← prefix_append_right_inj (take p w)]
  simp_all [HasPeriod, take_append_drop]

/-- If `w` has a period `p`, and we extend it to the left by its prefix whose length is a
multiple of `p`, then the resulting word also has a period `p`. -/
lemma HasPeriod.take_append (p n : ℕ) (w : List α) (dvd : p ∣ n)
    (len : n ≤ w.length) (per : HasPeriod w p) : HasPeriod (take n w ++ w) p := by
  rcases Nat.eq_zero_or_pos p with rfl | p_pos
  · simp [HasPeriod]
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · simp_all
  rw [hasPeriod_iff_forall_getElem?_mod]
  have mod_w : ∀ i < w.length, w[i % p]? = w[i]? := (per.getElem?_mod)
  suffices ∀ i < n + w.length, (take n w ++ w)[i]? = (take n w ++ w)[i % p]? by simp_all
  intro i less_i
  have mod_p : ∀ j < n + length w, (take n w ++ w)[j]? = w[j % p]? := by
    intro j less_j
    by_cases j_lt_n : j < n
    · -- indices within `take n w` can be reduced due to the period of `w`
      calc
        (take n w ++ w)[j]? = (take n w)[j]? := getElem?_append_left (by simp_all)
        _ = w[j]? := getElem?_take_of_lt j_lt_n
        _ = w[j % p]? := Eq.symm (mod_w j (by lia))
    · -- larger indices are indices of `w` decreased by `n`
      have j_minus : j - n < w.length := by lia
      have n_le_j : n ≤ j := le_of_not_gt j_lt_n; clear j_lt_n;
      have j_mod : (j - n) % p = j % p := by
        calc
          (j - n) % p = (j - p * (n / p)) % p := by rw [Nat.mul_div_cancel' dvd]
          _ = j % p := sub_mul_mod ((Nat.mul_div_cancel' dvd).symm ▸ n_le_j)
      calc
        (take n w ++ w)[j]? = w[j - (take n w).length]? := getElem?_append_right (by simp_all)
        _ = w[j - n]? := by simp_all
        _ = w[(j - n) % p]? := Eq.symm (mod_w (j - n) (by lia))
        _ = w[j % p]? := by rw [j_mod]
  have less_mod : i % p < n + w.length := by
    have : i % p < p := mod_lt i p_pos; have : p ≤ n := le_of_dvd pos dvd; lia
  rw [mod_p i less_i, mod_p (i % p) less_mod, mod_mod]

/-- Induction step for the `periodicity_lemma` -/
lemma HasPeriod.drop_of_hasPeriod_add {q k : ℕ} {w : List α}
    (per_q : HasPeriod w q) (per_plus : HasPeriod w (k + q)) :
    HasPeriod (drop q w) k := by
  rw [hasPeriod_iff_getElem?] at per_plus per_q ⊢
  grind

/-- The **Periodicity Lemma**, also known as the **Fine and Wilf theorem**, shows that
if word `w` of length at least `p + q - gcd p q` has two periods `p` and `q`,
then it has a period `gcd p q`.
The proof is similar to the Euclidean algorithm for computing `gcd`.
-/
theorem HasPeriod.gcd {w : List α} {p q : ℕ} (per_p : HasPeriod w p) (per_q : HasPeriod w q)
    (len : p + q - p.gcd q ≤ w.length) : HasPeriod w (p.gcd q) := by
  rcases Nat.eq_zero_or_pos p with rfl | p_pos
  · simp_all [HasPeriod]
  rcases Nat.eq_zero_or_pos q with rfl | q_pos
  · simp_all
  cases hyp : compare p q with
  | lt => -- if `p` is less than `q`, switch the two periods
      have p_lt_q := Nat.compare_eq_lt.mp hyp
      exact (gcd_comm q p ▸ per_q.gcd) per_p (add_comm p q ▸ len)
  | eq => simpa [(Nat.compare_eq_eq).mp hyp]
  | gt =>
      have q_lt_p : q < p := Nat.compare_eq_gt.mp hyp
      have gcd_lt_p : p.gcd q < p := by
        have : p.gcd q ≠ p := by
          simp [gcd_eq_left_iff_dvd, not_dvd_of_pos_of_lt q_pos q_lt_p]
        exact this.lt_of_le (gcd_le_left q p_pos)
      have per_diff : HasPeriod (drop q w) (p - q) := by
        have : p = (p - q) + q := by lia
        exact per_q.drop_of_hasPeriod_add (this ▸ per_p)
      have per_q' : HasPeriod (drop q w) q := by
        apply @HasPeriod.factor _ (take q w) (drop q w) [] q
        simp_all
      have gcd_stable : (p - q).gcd q = p.gcd q := gcd_sub_self_left (le_of_lt q_lt_p)
      have drop_len : q ≤ (drop q w).length := by
        rw [length_drop]
        have : p.gcd q ≤ p - q := by
          rw [← gcd_stable]; apply gcd_le_left q; lia
        lia
      have take_eq : take q (drop q w) = take q w := by
          let ⟨z, hz⟩ := per_q.drop_prefix
          convert_to take q (drop q w) = take q (drop q w ++ z)
          · rw [hz]
          exact (take_append_of_le_length drop_len).symm
      -- the induction step
      have IH : HasPeriod (drop q w) ((p - q).gcd q) :=
        per_diff.gcd per_q' (by simp; lia)
      convert_to HasPeriod (take q (drop q w) ++ drop q w) (p.gcd q)
      · rw [take_eq, take_append_drop q w]
      · exact (gcd_stable ▸ IH).take_append (p.gcd q) q (drop q w)
          (gcd_dvd_right p q) drop_len
  termination_by (q, p)

/-- If `w` has period `p > 0`, and a prefix of `w` of length at least `p` has a period `d` dividing
`p`, then `w` has period `d`. -/
lemma HasPeriod.of_take_of_dvd {w : List α} {p d m : ℕ} (per_p : HasPeriod w p) (p_pos : 0 < p)
    (per_d : HasPeriod (take m w) d) (dvd : d ∣ p) (len : p ≤ m) : HasPeriod w d := by
  rw [hasPeriod_iff_forall_getElem?_mod] at *
  intro i hi
  have h₁ : i % p < p := Nat.mod_lt i p_pos
  have h₂ : i % p ≤ i := Nat.mod_le i p
  have h₃ : i % d ≤ i % p := Nat.mod_mod_of_dvd i dvd ▸ Nat.mod_le (i % p) d
  have h := per_d (i % p) (by rw [length_take]; lia)
  rw [Nat.mod_mod_of_dvd i dvd, getElem?_take_of_lt (by lia), getElem?_take_of_lt (by lia)] at h
  rw [per_p i hi, h]

/-- If `w` has period `p > 0`, and a prefix of `w` of length at least `p + q - p.gcd q` has
period `q`, then `w` has period `q`. -/
theorem HasPeriod.of_take {w : List α} {p q m : ℕ} (per_p : HasPeriod w p) (p_pos : 0 < p)
    (per_q : HasPeriod (take m w) q) (len : p + q - p.gcd q ≤ m) : HasPeriod w q := by
  rcases Nat.eq_zero_or_pos q with rfl | q_pos
  · exact hasPeriod_zero w
  rcases le_total w.length m with h | h
  · rwa [take_of_length_le h] at per_q
  have gcd_le : p.gcd q ≤ q := Nat.gcd_le_right p q_pos
  have per_p' : HasPeriod (take m w) p := per_p.infix (take_prefix m w).isInfix
  have per_gcd : HasPeriod w (p.gcd q) := per_p.of_take_of_dvd p_pos
    (per_p'.gcd per_q (by rwa [length_take, min_eq_left h])) (p.gcd_dvd_left q) (by lia)
  rw [hasPeriod_iff_getElem?]
  intro i hi
  rw [← per_gcd.getElem?_mod _ i _ (by lia), ← per_gcd.getElem?_mod _ (i + q) _ (by lia),
    Nat.add_mod, Nat.mod_eq_zero_of_dvd (p.gcd_dvd_right q), Nat.add_zero, Nat.mod_mod]

/-! ### Periods of repeated lists

The two directions of the correspondence between periods and repetitions: the `n`-fold
repetition `(replicate n l).flatten` has period `l.length`, and conversely a list with
period `p` and length exactly `r * p` is the `r`-fold repetition of its length-`p` prefix.
-/

/-- If `w` has period `p` and `p` divides `w.length`, then the `n`-fold repetition of `w`
has period `p`. -/
lemma HasPeriod.flatten_replicate {p : ℕ} {w : List α} (hw : w.HasPeriod p)
    (hp : p ∣ w.length) (n : ℕ) : (replicate n w).flatten.HasPeriod p := by
  match n with
  | 0 => simp
  | 1 => simpa using hw
  | n + 2 =>
    have ih := hw.flatten_replicate hp (n + 1)
    have htake : (replicate (n + 1) w).flatten.take w.length = w := by
      rw [replicate_succ, flatten_cons, take_append_of_le_length le_rfl, take_length]
    have hlen : w.length ≤ (replicate (n + 1) w).flatten.length := by
      simpa using Nat.le_mul_of_pos_left w.length (Nat.succ_pos n)
    have h := ih.take_append p w.length (replicate (n + 1) w).flatten hp hlen
    rw [htake] at h
    rwa [replicate_succ, flatten_cons]

lemma hasPeriod_flatten_replicate_iff {p n : ℕ} {w : List α} (hp : p ∣ w.length)
    (hn : n ≠ 0) :
    (replicate n w).flatten.HasPeriod p ↔ w.HasPeriod p := by
  refine ⟨fun h ↦ h.infix ?_, fun hw ↦ hw.flatten_replicate hp n⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [replicate_succ]
  exact (prefix_append _ _).isInfix

/-- A list with period `p` and length `r * p` is the `r`-fold repetition of its
length-`p` prefix. -/
lemma HasPeriod.eq_flatten_replicate {w : List α} {p r : ℕ} (hper : w.HasPeriod p)
    (hlen : w.length = r * p) : w = (replicate r (w.take p)).flatten := by
  induction r generalizing w with
  | zero => simp_all
  | succ r ih =>
    obtain rfl | hr := r.eq_zero_or_pos
    · simp
      lia
    · have hdrop_per : (w.drop p).HasPeriod p := hper.infix (drop_suffix p w).isInfix
      have hdrop_len : (w.drop p).length = r * p := by
        rw [length_drop, hlen, Nat.succ_mul, Nat.add_sub_cancel]
      have hp_le : p ≤ (w.drop p).length := by
        rw [hdrop_len]; exact Nat.le_mul_of_pos_left p hr
      have hroot : (w.drop p).take p = w.take p := by
        rw [prefix_iff_eq_take.mp (hper.drop_prefix p), take_take, min_eq_left hp_le]
      calc w = w.take p ++ w.drop p := (take_append_drop p w).symm
        _ = w.take p ++ (replicate r ((w.drop p).take p)).flatten := by
          rw [← ih hdrop_per hdrop_len]
        _ = w.take p ++ (replicate r (w.take p)).flatten := by rw [hroot]
        _ = (replicate (r + 1) (w.take p)).flatten := by rw [replicate_succ, flatten_cons]

end List
