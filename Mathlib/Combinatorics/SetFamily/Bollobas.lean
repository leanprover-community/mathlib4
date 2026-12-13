/-
Copyright (c) 2026 HABAI182. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HABAI182
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bollobás's Two Families Theorem

This file proves Bollobás's Two Families Theorem (1965) in its general weighted (LYM-type) form,
together with its classical uniform corollary.

## Main declarations

* `Finset.sum_one_div_choose_le_one_of_disjoint_of_not_disjoint`: Bollobás's Two Families Theorem.
  For any finite family of pairs of finite sets `(A i, B i)` (`i ∈ s`) with `Disjoint (A i) (B i)`
  and `¬ Disjoint (A i) (B j)` for all distinct `i, j ∈ s`,
  `∑ i ∈ s, (1 : ℚ) / ((A i).card + (B i).card).choose (A i).card ≤ 1`.
* `Finset.card_le_choose_of_disjoint_of_not_disjoint`: The uniform corollary: if `(A i).card ≤ a`
  and `(B i).card ≤ b` for all `i ∈ s`, then `s.card ≤ (a + b).choose a`.

## Proof idea

We proceed by strong induction on the size of the ground set `U = s.biUnion (fun i ↦ A i ∪ B i)`.
Deleting each element `x ∈ U` restricts to `s_x = s.filter (fun i ↦ x ∉ A i)` with `B_x i =
(B i).erase x`, preserving both hypotheses. Summing over `x ∈ U`, swapping the double sum, and
applying the binomial absorption identity `choose (a + b) a * b = (a + b) * choose (a + b - 1) a`
yields the result without permutations or probability spaces.

## References

* B. Bollobás, *On generalized graphs*, Acta Mathematica Academiae Scientiarum Hungaricae
  **16** (3–4), 1965, pp. 447–452. <https://doi.org/10.1007/BF01904851>
-/

public section

namespace Finset

private lemma add_one_mul_choose (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      rw [Nat.choose_succ_succ n k] at *
      linarith

private lemma choose_mul_right (a b : ℕ) (hb : 1 ≤ b) :
    (a + b).choose a * b = (a + b) * (a + (b - 1)).choose a := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h1 : (a + (b' + 1)).choose a = (a + (b' + 1)).choose (b' + 1) := by
    rw [← Nat.choose_symm (by omega : a ≤ a + (b' + 1))]
    congr 1
    omega
  have h2 : (a + b').choose a = (a + b').choose b' := by
    rw [← Nat.choose_symm (by omega : a ≤ a + b')]
    congr 1
    omega
  have h3 : (a + b' + 1) * (a + b').choose b' = (a + b' + 1).choose (b' + 1) * (b' + 1) :=
    add_one_mul_choose (a + b') b'
  have h4 : a + (b' + 1 - 1) = a + b' := by omega
  rw [h4, h1, h2]
  have h5 : a + (b' + 1) = a + b' + 1 := by omega
  rw [h5]
  linarith

private lemma choose_pos_add (a b : ℕ) : (0 : ℚ) < (((a + b).choose a : ℕ) : ℚ) := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)

private lemma term_sum_identity (a b N : ℕ) (hb : 1 ≤ b) (hab : a + b ≤ N) :
    (b : ℚ) / (((a + (b - 1)).choose a : ℕ) : ℚ) +
      ((N - a - b : ℕ) : ℚ) / (((a + b).choose a : ℕ) : ℚ) =
      (N : ℚ) / (((a + b).choose a : ℕ) : ℚ) := by
  have hpos1 : (0 : ℚ) < (((a + (b - 1)).choose a : ℕ) : ℚ) := choose_pos_add a (b - 1)
  have hpos2 : (0 : ℚ) < (((a + b).choose a : ℕ) : ℚ) := choose_pos_add a b
  have hmul : (((a + b).choose a : ℕ) : ℚ) * (b : ℚ) =
      ((a : ℚ) + (b : ℚ)) * (((a + (b - 1)).choose a : ℕ) : ℚ) := by
    exact_mod_cast choose_mul_right a b hb
  have hsub : ((N - a - b : ℕ) : ℚ) = (N : ℚ) - (a : ℚ) - (b : ℚ) := by
    have h2 : ((N - (a + b) : ℕ) : ℚ) + ((a + b : ℕ) : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hab
    have h3 : N - a - b = N - (a + b) := by omega
    rw [h3]
    push_cast at h2
    linarith
  rw [hsub]
  field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
  nlinarith

private lemma bollobas_aux.{u, v} :
    ∀ N : ℕ, ∀ {α : Type u} {ι : Type v} (U : Finset α) (s : Finset ι)
      (A B : ι → Finset α),
      U.card = N →
      (∀ i ∈ s, A i ⊆ U) →
      (∀ i ∈ s, B i ⊆ U) →
      (∀ i ∈ s, Disjoint (A i) (B i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Disjoint (A i) (B j)) →
      ∑ i ∈ s, (1 : ℚ) / ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ) ≤ 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro α ι U s A B hU hAU hBU hdisj hndisj
    classical
    by_cases hs : s.card ≤ 1
    · rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · rw [Finset.sum_empty]
        norm_num
      · have hseq : s = {i₀} := by
          ext i
          constructor
          · intro hi
            exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hs i hi i₀ hi₀)
          · intro hi
            rw [Finset.mem_singleton.mp hi]
            exact hi₀
        rw [hseq, Finset.sum_singleton]
        have h1 : (1 : ℚ) ≤ ((((A i₀).card + (B i₀).card).choose (A i₀).card : ℕ) : ℚ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_right (A i₀).card (B i₀).card)
        exact div_le_one_of_le₀ h1 (by linarith)
    · have hs2 : 2 ≤ s.card := by omega
      have hBne : ∀ i ∈ s, 1 ≤ (B i).card := by
        intro i hi
        have hne : (s.erase i).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
          omega
        obtain ⟨j, hj⟩ := hne
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
        have hnd := hndisj j hjs i hi hji
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, _, hxB⟩ := hnd
        exact Finset.card_pos.mpr ⟨x, hxB⟩
      have hUpos : 0 < U.card := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        have hBi : 0 < (B i).card := by have := hBne i hi; omega
        exact lt_of_lt_of_le hBi (Finset.card_le_card (hBU i hi))
      have hstep : ∀ x ∈ U,
          ∑ i ∈ s.filter (fun i ↦ x ∉ A i),
            (1 : ℚ) / ((((A i).card + ((B i).erase x).card).choose (A i).card : ℕ) : ℚ) ≤ 1 := by
        intro x hxU
        have hcard_lt : (U.erase x).card < N := by
          rw [Finset.card_erase_of_mem hxU, hU]
          omega
        refine ih (U.erase x).card hcard_lt (U.erase x) (s.filter (fun i ↦ x ∉ A i))
          A (fun i ↦ (B i).erase x) rfl ?_ ?_ ?_ ?_
        · intro i hi
          have his := (Finset.mem_filter.mp hi).1
          have hxnA := (Finset.mem_filter.mp hi).2
          intro y hy
          exact Finset.mem_erase.mpr ⟨fun hyx ↦ hxnA (hyx ▸ hy), hAU i his hy⟩
        · intro i hi
          have his := (Finset.mem_filter.mp hi).1
          exact Finset.erase_subset_erase x (hBU i his)
        · intro i hi
          have his := (Finset.mem_filter.mp hi).1
          exact (hdisj i his).mono_right (Finset.erase_subset x (B i))
        · intro i hi j hj hij
          have his := (Finset.mem_filter.mp hi).1
          have hxnAi := (Finset.mem_filter.mp hi).2
          have hjs := (Finset.mem_filter.mp hj).1
          have hnd := hndisj i his j hjs hij
          rw [Finset.not_disjoint_iff] at hnd ⊢
          obtain ⟨y, hyAi, hyBj⟩ := hnd
          exact ⟨y, hyAi, Finset.mem_erase.mpr ⟨fun hyx ↦ hxnAi (hyx ▸ hyAi), hyBj⟩⟩
      have hsum_le :
          ∑ x ∈ U, ∑ i ∈ s.filter (fun i ↦ x ∉ A i),
            (1 : ℚ) / ((((A i).card + ((B i).erase x).card).choose (A i).card : ℕ) : ℚ)
          ≤ (U.card : ℚ) := by
        calc
          ∑ x ∈ U, ∑ i ∈ s.filter (fun i ↦ x ∉ A i),
              (1 : ℚ) / ((((A i).card + ((B i).erase x).card).choose (A i).card : ℕ) : ℚ)
            ≤ ∑ _x ∈ U, (1 : ℚ) := Finset.sum_le_sum hstep
          _ = (U.card : ℚ) := by simp
      have hswap :
          ∑ x ∈ U, ∑ i ∈ s.filter (fun i ↦ x ∉ A i),
            (1 : ℚ) / ((((A i).card + ((B i).erase x).card).choose (A i).card : ℕ) : ℚ)
          = ∑ i ∈ s, ∑ x ∈ U \ A i,
            (1 : ℚ) / ((((A i).card + ((B i).erase x).card).choose (A i).card : ℕ) : ℚ) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sdiff_eq_filter, Finset.sum_filter]
      have hinner : ∀ i ∈ s,
          ∑ x ∈ U \ A i,
            (1 : ℚ) / ((((A i).card + ((B i).erase x).card).choose (A i).card : ℕ) : ℚ)
          = (U.card : ℚ) / ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ) := by
        intro i hi
        have hBsub : B i ⊆ U \ A i := by
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hBU i hi hx, Finset.disjoint_right.mp (hdisj i hi) hx⟩
        rw [← Finset.sum_sdiff hBsub]
        have hpart1 :
            ∑ x ∈ B i,
              (1 : ℚ) / ((((A i).card + ((B i).erase x).card).choose (A i).card : ℕ) : ℚ)
            = ((B i).card : ℚ) / ((((A i).card + ((B i).card - 1)).choose (A i).card : ℕ) : ℚ) := by
          have hcongr : ∀ x ∈ B i,
              (1 : ℚ) / ((((A i).card + ((B i).erase x).card).choose (A i).card : ℕ) : ℚ)
              = (1 : ℚ) / ((((A i).card + ((B i).card - 1)).choose (A i).card : ℕ) : ℚ) := by
            intro x hx
            rw [Finset.card_erase_of_mem hx]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hpart2 :
            ∑ x ∈ (U \ A i) \ B i,
              (1 : ℚ) / ((((A i).card + ((B i).erase x).card).choose (A i).card : ℕ) : ℚ)
            = (((U.card - (A i).card - (B i).card : ℕ) : ℚ)) /
                ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ) := by
          have hcongr : ∀ x ∈ (U \ A i) \ B i,
              (1 : ℚ) / ((((A i).card + ((B i).erase x).card).choose (A i).card : ℕ) : ℚ)
              = (1 : ℚ) / ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ) := by
            intro x hx
            rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hx).2]
          have hcard2 : ((U \ A i) \ B i).card = U.card - (A i).card - (B i).card := by
            rw [Finset.card_sdiff_of_subset hBsub, Finset.card_sdiff_of_subset (hAU i hi)]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard2, nsmul_eq_mul, mul_one_div]
        have hab_le : (A i).card + (B i).card ≤ U.card := by
          have hunion : A i ∪ B i ⊆ U := Finset.union_subset (hAU i hi) (hBU i hi)
          rw [← Finset.card_union_of_disjoint (hdisj i hi)]
          exact Finset.card_le_card hunion
        rw [hpart1, hpart2, add_comm]
        exact term_sum_identity (A i).card (B i).card U.card (hBne i hi) hab_le
      rw [hswap, Finset.sum_congr rfl hinner] at hsum_le
      have hfactor :
          ∑ i ∈ s, (U.card : ℚ) / ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ)
          = (U.card : ℚ) *
              ∑ i ∈ s, (1 : ℚ) / ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hfactor] at hsum_le
      have hUq : (0 : ℚ) < (U.card : ℚ) := by exact_mod_cast hUpos
      nlinarith

/-- **Bollobás's Two Families Theorem** (1965):
If `(A i, B i)` for `i ∈ s` is a finite family of pairs of finite sets such that
`Disjoint (A i) (B i)` for all `i ∈ s` and `¬ Disjoint (A i) (B j)` for all distinct `i, j ∈ s`,
then `∑ i ∈ s, (1 : ℚ) / ((A i).card + (B i).card).choose (A i).card ≤ 1`. -/
theorem sum_one_div_choose_le_one_of_disjoint_of_not_disjoint
    {α ι : Type*} (s : Finset ι) (A B : ι → Finset α)
    (hdisj : ∀ i ∈ s, Disjoint (A i) (B i))
    (hndisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Disjoint (A i) (B j)) :
    ∑ i ∈ s, (1 : ℚ) / ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ) ≤ 1 := by
  classical
  let U : Finset α := s.biUnion fun i ↦ A i ∪ B i
  refine bollobas_aux U.card U s A B rfl ?_ ?_ hdisj hndisj
  · intro i hi x hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_left _ hx⟩
  · intro i hi x hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_right _ hx⟩

private lemma choose_add_le_choose_add {a a' b b' : ℕ} (ha : a' ≤ a) (hb : b' ≤ b) :
    (a' + b').choose a' ≤ (a + b).choose a := by
  have h1 : (a' + b').choose a' ≤ (a' + b).choose a' :=
    Nat.choose_le_choose a' (Nat.add_le_add_left hb a')
  have h2 : (a' + b).choose a' = (a' + b).choose b := by
    rw [← Nat.choose_symm (by omega : a' ≤ a' + b)]
    congr 1
    omega
  have h3 : (a' + b).choose b ≤ (a + b).choose b :=
    Nat.choose_le_choose b (Nat.add_le_add_right ha b)
  have h4 : (a + b).choose b = (a + b).choose a := by
    rw [← Nat.choose_symm (by omega : b ≤ a + b)]
    congr 1
    omega
  omega

/-- Uniform corollary of **Bollobás's Two Families Theorem** (1965):
If `(A i, B i)` for `i ∈ s` satisfies `(A i).card ≤ a`, `(B i).card ≤ b`,
`Disjoint (A i) (B i)`, and `¬ Disjoint (A i) (B j)` for all distinct `i, j ∈ s`,
then `s.card ≤ (a + b).choose a`. -/
theorem card_le_choose_of_disjoint_of_not_disjoint
    {α ι : Type*} (s : Finset ι) (A B : ι → Finset α) (a b : ℕ)
    (hA : ∀ i ∈ s, (A i).card ≤ a)
    (hB : ∀ i ∈ s, (B i).card ≤ b)
    (hdisj : ∀ i ∈ s, Disjoint (A i) (B i))
    (hndisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Disjoint (A i) (B j)) :
    s.card ≤ (a + b).choose a := by
  have hmain := sum_one_div_choose_le_one_of_disjoint_of_not_disjoint s A B hdisj hndisj
  have hpos_ab : (0 : ℚ) < (((a + b).choose a : ℕ) : ℚ) := choose_pos_add a b
  have hterm : ∀ i ∈ s,
      (1 : ℚ) / (((a + b).choose a : ℕ) : ℚ) ≤
        (1 : ℚ) / ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ) := by
    intro i hi
    have hpos_i : (0 : ℚ) < ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ) :=
      choose_pos_add (A i).card (B i).card
    have hle : (((A i).card + (B i).card).choose (A i).card : ℚ) ≤
        (((a + b).choose a : ℕ) : ℚ) := by
      exact_mod_cast choose_add_le_choose_add (hA i hi) (hB i hi)
    rw [div_le_div_iff₀ hpos_ab hpos_i]
    linarith
  have hsum : (s.card : ℚ) / (((a + b).choose a : ℕ) : ℚ) ≤ 1 := by
    calc
      (s.card : ℚ) / (((a + b).choose a : ℕ) : ℚ)
        = ∑ _i ∈ s, (1 : ℚ) / (((a + b).choose a : ℕ) : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ i ∈ s, (1 : ℚ) / ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ) :=
            Finset.sum_le_sum hterm
      _ ≤ 1 := hmain
  have hq : (s.card : ℚ) ≤ (((a + b).choose a : ℕ) : ℚ) := by
    have h1 := (div_le_iff₀ hpos_ab).mp hsum
    linarith
  exact_mod_cast hq

end Finset
