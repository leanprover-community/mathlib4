/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# A ternary Collatz-type map

The orbit of four has least period seven. A block of three expanding branches followed by the
contracting branch strictly decreases its seed except at four, where its endpoint is five.
The proofs develop the [seven-cycle result](https://sci-layer.vercel.app/articles/ternary-seven-cycle-least-period)
and the [short mixed-block result](https://sci-layer.vercel.app/articles/ternary-mixed-block-descent).
-/

public section

open Function

namespace Collatz.Ternary

/-- The ternary Collatz-type map uses branches `n / 3`, `(4 * n + 8) / 3`, and
`(4 * n + 1) / 3` on the three residue classes modulo 3, respectively. -/
@[expose] def step (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 else if n % 3 = 1 then (4 * n + 8) / 3 else (4 * n + 1) / 3

/-- The first eight states of the orbit of four, including the first return. -/
theorem cycle_trace : (List.range 8).map (fun k ↦ step^[k] 4) = [4, 8, 11, 15, 5, 7, 12, 4] := by
  decide

/-- The distinguished point four first returns to itself after seven steps. -/
theorem minimalPeriod_step_four : minimalPeriod step 4 = 7 := by
  have hperiod : IsPeriodicPt step 7 4 := by decide
  refine le_antisymm (hperiod.minimalPeriod_le (by decide)) (le_of_not_gt ?_)
  intro hlt
  have hearly : ∀ k : Fin 7, 0 < k.val → step^[k.val] 4 ≠ 4 := by decide
  exact hearly ⟨minimalPeriod step 4, hlt⟩
    (hperiod.minimalPeriod_pos (by decide)) (isPeriodicPt_minimalPeriod step 4)

/-- The first three inputs use expanding branches and the fourth uses the contracting branch. -/
@[expose] def ThreeExpansionsThenContraction (n : ℕ) : Prop :=
  n % 3 ≠ 0 ∧ step n % 3 ≠ 0 ∧ step^[2] n % 3 ≠ 0 ∧ step^[3] n % 3 = 0

private instance (n : ℕ) : Decidable (ThreeExpansionsThenContraction n) := by
  unfold ThreeExpansionsThenContraction
  infer_instance

private theorem step_upper (n : ℕ) : 3 * step n ≤ 4 * n + 8 := by
  unfold step
  split
  · omega
  · split <;> omega

/-- A three-expansion block followed by one contraction descends exactly when the seed is not
four. -/
theorem fourth_iterate_lt_iff_ne_four {n : ℕ} (h : ThreeExpansionsThenContraction n) :
    step^[4] n < n ↔ n ≠ 4 := by
  by_cases hn : 18 ≤ n
  · have h₁ := step_upper n
    have h₂ := step_upper (step n)
    have h₃ := step_upper (step (step n))
    have hD : step (step (step (step n))) = step (step (step n)) / 3 := ite_eq_left h.2.2.2
    change step (step (step (step n))) < n ↔ n ≠ 4
    rw [hD]
    omega
  · have hsmall : ∀ a : Fin 18, ThreeExpansionsThenContraction a.val →
        (step^[4] a.val < a.val ↔ a.val ≠ 4) := by decide
    exact hsmall ⟨n, by omega⟩ h

/-- The exceptional three-expansion block starts at four and ends at five. -/
theorem four_exception : ThreeExpansionsThenContraction 4 ∧ step^[4] 4 = 5 := by decide

end Collatz.Ternary
