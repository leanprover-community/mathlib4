/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

/-!
# Finite descent plateaus in the shortcut Collatz map

For each positive `m`, the seed `2 ^ (2 * m) - 1` is the least positive representative of
its class modulo `2 ^ d` and has no strict descent through step `d` whenever
`2 * m ≤ d ≤ 3 * m`. The proof evaluates the initial odd steps and then uses the fact
that one shortcut step reduces a positive input by at most a factor of two.

This is the finite result from Ilakkuvaselvi Manoharan's
[*The Backward Collatz Fractal and the Problem of Descent*](https://sci-layer.vercel.app/articles/backward-collatz-fractal-descent)
and [research PR #12](https://github.com/ilakkmanoharan/open-math-agents/pull/12).
-/

public section

open Function

namespace Collatz.ResiduePlateaus

/-- The shortcut Collatz map combines the odd step with one halving. -/
def shortcut (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem iterate_all_odd (k t : ℕ) (ht : 0 < t) :
    shortcut^[k] (2 ^ k * t - 1) = 3 ^ k * t - 1 := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hp : 2 ^ (k + 1) * t = 2 ^ k * (2 * t) := by rw [Nat.pow_succ, Nat.mul_assoc]
    rw [iterate_succ_apply', hp, ih (2 * t) (by omega)]
    have he : 3 ^ k * (2 * t) = 2 * (3 ^ k * t) := by ac_rfl
    have hpos : 0 < 3 ^ k * t := Nat.mul_pos (Nat.pow_pos (by decide)) ht
    have hodd : (2 * (3 ^ k * t) - 1) % 2 ≠ 0 := by omega
    have hr : 3 ^ (k + 1) * t = 3 * (3 ^ k * t) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [he, shortcut, ite_eq_right hodd, hr]
    omega

private theorem le_pow_mul_iterate (j n : ℕ) : n ≤ 2 ^ j * shortcut^[j] n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : shortcut^[j] n ≤ 2 * shortcut (shortcut^[j] n) := by
      unfold shortcut
      split <;> omega
    calc
      n ≤ 2 ^ j * shortcut^[j] n := ih
      _ ≤ 2 ^ j * (2 * shortcut (shortcut^[j] n)) := Nat.mul_le_mul_left _ h
      _ = 2 ^ (j + 1) * shortcut^[j + 1] n := by
        rw [Nat.pow_succ, iterate_succ_apply', Nat.mul_assoc]

private theorem all_odd_no_descent (k d : ℕ) (hk : k ≤ d) :
    2 ^ d - 1 ≤ shortcut^[k] (2 ^ d - 1) := by
  have hpow : 2 ^ d = 2 ^ k * 2 ^ (d - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  have hfactor : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) _
  have hvalue : shortcut^[k] (2 ^ d - 1) = 3 ^ k * 2 ^ (d - k) - 1 := by
    rw [hpow, iterate_all_odd k (2 ^ (d - k)) (Nat.two_pow_pos _)]
  exact hvalue ▸ Nat.sub_le_sub_right (hpow ▸ Nat.mul_le_mul_right (2 ^ (d - k)) hfactor) 1

private theorem even_depth_power_gap (m : ℕ) :
    2 ^ m * (2 ^ (2 * m) - 1) ≤ 3 ^ (2 * m) - 1 := by
  have h8 : 2 ^ m * 2 ^ (2 * m) = 8 ^ m := by
    rw [Nat.pow_mul, ← Nat.mul_pow]
  have h9 : 3 ^ (2 * m) = 9 ^ m := by rw [Nat.pow_mul]
  have h89 : 8 ^ m ≤ 9 ^ m := Nat.pow_le_pow_left (by decide) _
  have hp : 0 < 2 ^ m := Nat.two_pow_pos _
  have hx : 2 ^ m * (2 ^ (2 * m) - 1) + 2 ^ m = 8 ^ m := by
    rw [← h8, ← Nat.mul_succ]
    congr 1
    have := Nat.two_pow_pos (2 * m)
    omega
  omega

/-- The seed `2 ^ (2 * m) - 1` does not descend through the first `3 * m` steps. -/
theorem plateau_no_descent (m k : ℕ) (hk : k ≤ 3 * m) :
    2 ^ (2 * m) - 1 ≤ shortcut^[k] (2 ^ (2 * m) - 1) := by
  by_cases he : k ≤ 2 * m
  · exact all_odd_no_descent k (2 * m) he
  · let j := k - 2 * m
    have hj : j ≤ m := by dsimp [j]; omega
    have hsplit : j + 2 * m = k := by dsimp [j]; omega
    have ho : shortcut^[2 * m] (2 ^ (2 * m) - 1) = 3 ^ (2 * m) - 1 := by
      simpa using iterate_all_odd (2 * m) 1 (by decide)
    rw [← hsplit, iterate_add_apply, ho]
    have hg : 2 ^ j * (2 ^ (2 * m) - 1) ≤ 3 ^ (2 * m) - 1 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj))
        (even_depth_power_gap m)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hg (le_pow_mul_iterate j _)) (Nat.two_pow_pos _)

/-- From depth `2 * m` onward the seed is its own residue modulo `2 ^ d`. -/
theorem plateau_representative (m d : ℕ) (hd : 2 * m ≤ d) :
    (2 ^ (2 * m) - 1) % 2 ^ d = 2 ^ (2 * m) - 1 := by
  apply Nat.mod_eq_of_lt
  have hp := Nat.two_pow_pos (2 * m)
  have hle : 2 ^ (2 * m) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  omega

/-- Every depth from `2 * m` through `3 * m` has the same positive representative,
which survives without strict descent through that depth. -/
theorem plateau_survives (m d : ℕ) (hm : 1 ≤ m) (hl : 2 * m ≤ d) (hu : d ≤ 3 * m) :
    let n := 2 ^ (2 * m) - 1
    1 < n ∧ n % 2 ^ d = n ∧ ∀ k ≤ d, n ≤ shortcut^[k] n := by
  have hpow : 2 ^ 2 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨by omega, plateau_representative m d hl,
    fun k hk => plateau_no_descent m k (Nat.le_trans hk hu)⟩

end Collatz.ResiduePlateaus
