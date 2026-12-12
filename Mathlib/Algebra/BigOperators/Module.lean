/-
Copyright (c) 2022 Dylan MacKenzie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan MacKenzie, Dmitriy Shultsev
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Tactic.Abel

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Summation by parts
-/

public section

namespace Finset
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (f : ℕ → R) (g : ℕ → M) {m n : ℕ}

-- The partial sum of `g`, starting from zero
local notation "G " n:80 => ∑ i ∈ range n, g i

/-- **Summation by parts**, also known as **Abel's lemma** or an **Abel transformation** -/
theorem sum_Ico_by_parts (hmn : m < n) :
    ∑ i ∈ Ico m n, f i • g i =
      f (n - 1) • G n - f m • G m - ∑ i ∈ Ico m (n - 1), (f (i + 1) - f i) • G (i + 1) := by
  have h₁ : (∑ i ∈ Ico (m + 1) n, f i • G i) = ∑ i ∈ Ico m (n - 1), f (i + 1) • G (i + 1) := by
    rw [← Nat.sub_add_cancel (Nat.one_le_of_lt hmn), ← sum_Ico_add']
    simp only [add_tsub_cancel_right]
  have h₂ :
    (∑ i ∈ Ico (m + 1) n, f i • G (i + 1)) =
      (∑ i ∈ Ico m (n - 1), f i • G (i + 1)) + f (n - 1) • G n - f m • G (m + 1) := by
    rw [← sum_Ico_sub_bot _ hmn, ← sum_Ico_succ_sub_top _ (Nat.le_sub_one_of_lt hmn),
      Nat.sub_add_cancel (pos_of_gt hmn), sub_add_cancel]
  rw [sum_eq_sum_Ico_succ_bot hmn]
  conv in (occs := 3) (f _ • g _) => rw [← sum_range_succ_sub_sum g]
  simp_rw [smul_sub, sum_sub_distrib, h₂, h₁]
  conv_lhs => enter [2]; rw [← add_sub, add_comm, ← add_sub, ← sum_sub_distrib]
  have : ∀ i, f i • G (i + 1) - f (i + 1) • G (i + 1) = -((f (i + 1) - f i) • G (i + 1)) := by
    intro i
    rw [sub_smul]
    abel
  simp_rw [this, sum_neg_distrib, sum_range_succ, smul_add]
  abel

theorem sum_Ioc_by_parts (hmn : m < n) :
    ∑ i ∈ Ioc m n, f i • g i =
      f n • G (n + 1) - f (m + 1) • G (m + 1)
        - ∑ i ∈ Ioc m (n - 1), (f (i + 1) - f i) • G (i + 1) := by
  simpa only [← Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (Nat.one_le_of_lt hmn),
    add_tsub_cancel_right] using! sum_Ico_by_parts f g (Nat.succ_lt_succ hmn)

variable (n)

/-- **Summation by parts** for ranges -/
theorem sum_range_by_parts :
    ∑ i ∈ range n, f i • g i =
      f (n - 1) • G n - ∑ i ∈ range (n - 1), (f (i + 1) - f i) • G (i + 1) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [range_eq_Ico]
    rw [sum_Ico_by_parts f g (Nat.pos_of_ne_zero hn), sum_range_zero, smul_zero, sub_zero]
    simp only [← range_eq_Ico]

/-- **Summation by parts** for ranges, differencing the second (module) factor instead of the
first: the mirror image of `sum_range_by_parts`. -/
theorem sum_range_by_parts' :
    ∑ i ∈ range n, f i • g i =
      (∑ i ∈ range n, f i) • g (n - 1) -
        ∑ i ∈ range (n - 1), (∑ j ∈ range (i + 1), f j) • (g (i + 1) - g i) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ (f := fun i ↦ f i • g i), ih]
      simp only [sum_range_succ, smul_sub, add_smul]
      abel

/-- **Second-order summation by parts** (**Abel–Cesàro identity**) for `Finset.Ico`: iterating
`Finset.sum_Ico_by_parts` expresses `∑ i ∈ Ico m n, f i • g i` in terms of the boundary partial
sums, the boundary Cesàro sums, and the second forward differences
`f (i + 2) - f (i + 1) - (f (i + 1) - f i)` paired against the Cesàro partial sums
`∑ j ∈ range (i + 1), G (j + 1)`. -/
theorem sum_Ico_by_parts₂ {m n : ℕ} (hmn : m + 1 < n) :
    ∑ i ∈ Ico m n, f i • g i =
      f (n - 1) • G n - f m • G m -
        (f (n - 1) - f (n - 2)) • (∑ j ∈ range (n - 1), G (j + 1)) +
        (f (m + 1) - f m) • (∑ j ∈ range m, G (j + 1)) +
        ∑ i ∈ Ico m (n - 2),
          (f (i + 2) - f (i + 1) - (f (i + 1) - f i)) • ∑ j ∈ range (i + 1), G (j + 1) := by
  rw [sum_Ico_by_parts f g (by omega : m < n)]
  have h₂ := sum_Ico_by_parts (fun i ↦ f (i + 1) - f i) (fun i ↦ G (i + 1)) (by omega : m < n - 1)
  have hn1 : n - 1 - 1 + 1 = n - 1 := by omega
  have hn2 : n - 1 - 1 = n - 2 := by omega
  rw [hn1, hn2] at h₂
  rw [h₂]
  abel

/-- **Second-order summation by parts** (**Abel–Cesàro identity**) for `Finset.range`: iterating
`Finset.sum_range_by_parts` expresses `∑ i ∈ range n, f i • g i` in terms of the terminal partial
sum, the boundary Cesàro sum, and the second forward differences
`f (i + 2) - f (i + 1) - (f (i + 1) - f i)` paired against the Cesàro partial sums
`∑ j ∈ range (i + 1), G (j + 1)`. -/
theorem sum_range_by_parts₂ {n : ℕ} (hn : 1 < n) :
    ∑ i ∈ range n, f i • g i =
      f (n - 1) • G n -
        (f (n - 1) - f (n - 2)) • (∑ j ∈ range (n - 1), G (j + 1)) +
        ∑ i ∈ range (n - 2),
          (f (i + 2) - f (i + 1) - (f (i + 1) - f i)) • ∑ j ∈ range (i + 1), G (j + 1) := by
  simp only [range_eq_Ico]
  rw [sum_Ico_by_parts₂ f g (by omega : 0 + 1 < n)]
  simp only [← range_eq_Ico, sum_range_zero, smul_zero, sub_zero, add_zero]

/-- Telescoping of second forward differences over `Finset.Ico`. -/
theorem sum_Ico_second_diff {A : Type*} [AddCommGroup A] (f : ℕ → A) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Ico m n, (f (i + 2) - f (i + 1) - (f (i + 1) - f i)) =
      (f (n + 1) - f n) - (f (m + 1) - f m) :=
  sum_Ico_sub (fun i ↦ f (i + 1) - f i) hmn

/-- Telescoping of second forward differences over `Finset.range`. -/
theorem sum_range_second_diff {A : Type*} [AddCommGroup A] (f : ℕ → A) (n : ℕ) :
    ∑ i ∈ range n, (f (i + 2) - f (i + 1) - (f (i + 1) - f i)) =
      (f (n + 1) - f n) - (f 1 - f 0) :=
  sum_range_sub (fun i ↦ f (i + 1) - f i) n

end Finset
