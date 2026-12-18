/-
Copyright (c) 2026 Joshua Elfers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Elfers
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Dynamics.PeriodicOperands
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Synchronized Collatz dynamics

The standard (non-shortcut) Collatz map on `ℕ`, iterated simultaneously on
every operand of a finite alternating Dirichlet expression.

Once every operand `1, …, N` (`N` even) has reached the cycle `{1, 2, 4}`, the
operands are periodic with period dividing three, and the expression is
governed by the *signed terminal populations* `A, B, C`: the sums of the
alternating signs `(-1)^(n-1)` over the operands sitting at `1`, `2`, `4`
respectively. These populations satisfy `A + B + C = 0`, which is what makes
the terminal polynomial reduction
`A + Bz + Cz² = (1 - z)(A - Cz)` (in
`Mathlib/Algebra/Polynomial/TerminalReduction.lean`) and the logarithmic
coordinate invariant (in
`Mathlib/Analysis/SpecialFunctions/SynchronizedCollatz.lean`) work.

Reaching the cycle is an explicit hypothesis on the finitely many operands
involved; the Collatz conjecture is not assumed.

AI assistance disclosure: the Lean formalization in this file was produced
with substantial AI assistance (Muse, by Meta) from the author's manuscript,
and was reviewed and verified by the author before submission.
-/

@[expose] public section

open Finset

namespace SynchronizedCollatz

/-- The standard (non-shortcut) Collatz map on the natural numbers:
halve when even, `3n + 1` when odd. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Collatz map fixes zero. -/
theorem collatz_zero : collatz 0 = 0 := rfl

theorem collatz_one : collatz 1 = 4 := rfl

theorem collatz_four : collatz 4 = 2 := rfl

theorem collatz_two : collatz 2 = 1 := rfl

/-- The third iterate of the Collatz map fixes each member of `{1, 2, 4}`. -/
theorem collatz_iterate_three_of_mem {n : ℕ} (h : n = 1 ∨ n = 2 ∨ n = 4) :
    collatz^[3] n = n := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- If one operand has stabilized into `{1, 2, 4}` at phase `K`, its value is
unchanged three phases later. -/
theorem collatz_stabilize_period_three {n K : ℕ}
    (h : collatz^[K] n = 1 ∨ collatz^[K] n = 2 ∨ collatz^[K] n = 4) :
    collatz^[K + 3] n = collatz^[K] n := by
  rw [add_comm K 3, Function.iterate_add_apply]
  exact collatz_iterate_three_of_mem h

/-- If every operand of a tuple has stabilized into `{1, 2, 4}` at phase `K`,
the whole operand tuple is unchanged three phases later; hence any expression
in those operands is periodic with period dividing three from phase `K` on. -/
theorem collatz_stabilize_tuple {ι : Type*} {v : ι → ℕ} {K : ℕ}
    (h : ∀ j, collatz^[K] (v j) = 1 ∨ collatz^[K] (v j) = 2 ∨ collatz^[K] (v j) = 4) :
    (fun j => collatz^[K + 3] (v j)) = (fun j => collatz^[K] (v j)) :=
  iterate_tuple_eq_of_forall collatz v (fun j => collatz_stabilize_period_three (h j))

/-- The signed terminal population at value `v`, for operands `1, …, N` at
phase `K`: the operand `n + 1` (for `n ∈ Finset.range N`) carries the
alternating sign `(-1)^n`. -/
def signedPopulation (N K v : ℕ) : ℤ :=
  ∑ n ∈ Finset.range N, if collatz^[K] (n + 1) = v then (-1 : ℤ) ^ n else 0

/-- The three signed terminal populations partition the alternating sum,
provided every operand has stabilized into `{1, 2, 4}`. -/
theorem signedPopulation_partition {N K : ℕ}
    (h : ∀ n < N, collatz^[K] (n + 1) = 1 ∨ collatz^[K] (n + 1) = 2
      ∨ collatz^[K] (n + 1) = 4) :
    signedPopulation N K 1 + signedPopulation N K 2 + signedPopulation N K 4
      = ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n := by
  rw [signedPopulation, signedPopulation, signedPopulation,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n < N := Finset.mem_range.mp hn
  rcases h n hn' with h1 | h2 | h4
  · have h12 : collatz^[K] (n + 1) ≠ 2 := by omega
    have h14 : collatz^[K] (n + 1) ≠ 4 := by omega
    rw [ite_eq_left h1, ite_eq_right h12, ite_eq_right h14]; ring
  · have h21 : collatz^[K] (n + 1) ≠ 1 := by omega
    have h24 : collatz^[K] (n + 1) ≠ 4 := by omega
    rw [ite_eq_right h21, ite_eq_left h2, ite_eq_right h24]; ring
  · have h41 : collatz^[K] (n + 1) ≠ 1 := by omega
    have h42 : collatz^[K] (n + 1) ≠ 2 := by omega
    rw [ite_eq_right h41, ite_eq_right h42, ite_eq_left h4]; ring

/-- The alternating sum over an even number of terms is zero. -/
theorem alternating_sum_even (m : ℕ) :
    ∑ n ∈ Finset.range (2 * m), (-1 : ℤ) ^ n = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (-1 : ℤ) ^ (2 * m) = 1 := by
      rw [pow_mul]; norm_num
    have h2 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, h1]; norm_num
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, h1, h2]; norm_num

/-- The three signed terminal populations of an even-length alternating
expression sum to zero. -/
theorem signedPopulation_sum_zero {m K : ℕ}
    (h : ∀ n < 2 * m, collatz^[K] (n + 1) = 1 ∨ collatz^[K] (n + 1) = 2
      ∨ collatz^[K] (n + 1) = 4) :
    signedPopulation (2 * m) K 1 + signedPopulation (2 * m) K 2
      + signedPopulation (2 * m) K 4 = 0 := by
  rw [signedPopulation_partition h, alternating_sum_even]

end SynchronizedCollatz
