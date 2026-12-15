/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# The initial basin of the Hilbert octant map

The proof uses the shifted variable `n + 15` from Section 4.1 of
Ilakkuvaselvi Manoharan's *Fifty-Nine Fractal-Inspired Collatz Cycle-Entry Conjectures*.
-/

@[expose] public section

namespace HilbertOctant

/-- The three branch types of the Hilbert octant rule. -/
def step (n : ℕ) : ℕ :=
  if n % 8 = 0 then n / 8 else
    if n % 8 = 1 then 9 * (n / 8) + 3 else 8 * (n / 8) + 8

private theorem step_pos (n : ℕ) (hn : 0 < n) : 0 < step n := by
  unfold step
  split
  · omega
  · split <;> omega

private theorem iterate_pos (k n : ℕ) (hn : 0 < n) : 0 < step^[k] n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => simpa only [Function.iterate_succ_apply] using ih (step n) (step_pos n hn)

private theorem factor_eight (x : ℕ) (hx : 0 < x) :
    ∃ k u : ℕ, 0 < u ∧ u % 8 ≠ 0 ∧ x = 8 ^ k * u := by
  induction x using Nat.strong_induction_on
  rename_i x ih
  by_cases hmod : x % 8 = 0
  · have hpos : 0 < x / 8 := by omega
    have hlt : x / 8 < x := by omega
    obtain ⟨k, u, hu, hunit, he⟩ := ih (x / 8) hlt hpos
    refine ⟨k + 1, u, hu, hunit, ?_⟩
    calc
      x = 8 * (x / 8) := by omega
      _ = 8 * (8 ^ k * u) := by rw [he]
      _ = 8 ^ (k + 1) * u := by
        rw [Nat.pow_succ]
        ac_rfl
  · exact ⟨0, x, hx, hmod, by simp⟩

private theorem growth (n k u : ℕ) (hx : n + 15 = 8 ^ k * u) :
    step^[k] n + 15 = 9 ^ k * u := by
  induction k generalizing n u with
  | zero => simpa using hx
  | succ k ih =>
    have hscaled : n + 15 = 8 * (8 ^ k * u) := by
      rw [hx, Nat.pow_succ]
      ac_rfl
    have hr : n % 8 = 1 := by omega
    have hstep : step n + 15 = 9 * (8 ^ k * u) := by
      simp [step, hr]
      omega
    calc
      step^[k + 1] n + 15 = step^[k] (step n) + 15 := by
        rw [Function.iterate_succ_apply]
      _ = 9 ^ k * (9 * u) := ih (step n) (9 * u) (by
        rw [hstep]
        ac_rfl)
      _ = 9 ^ (k + 1) * u := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem nine_pow_mul_mod (k u : ℕ) : (9 ^ k * u) % 8 = u % 8 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, show 9 ^ k * 9 * u = 9 * (9 ^ k * u) by ac_rfl, ← ih]
    omega

private theorem return_step (n : ℕ) (h : (n + 15) % 8 ≠ 0) :
    ∃ j : ℕ, step^[j] n + 15 = (n + 15 + 112 - (n + 15) % 8) / 8 := by
  by_cases h0 : n % 8 = 0
  · refine ⟨1, ?_⟩
    simp [step, h0]
    omega
  · have h1 : n % 8 ≠ 1 := by omega
    have hstep : step n = 8 * (n / 8) + 8 := by simp [step, h0, h1]
    have h2 : (step n) % 8 = 0 := by omega
    have hstep2 : step (step n) = n / 8 + 1 := calc
      step (step n) = step n / 8 := by
        change (if (step n) % 8 = 0 then step n / 8 else _) = step n / 8
        simp [h2]
      _ = n / 8 + 1 := by
        rw [hstep]
        omega
    refine ⟨2, ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_one, hstep2]
    omega

private theorem power_gap (k : ℕ) (hlo : 2 ≤ k) (hhi : k < 18) :
    9 ^ k + 111 < 8 ^ (k + 1) := by
  have h : ∀ j : Fin 16, 9 ^ (j.val + 2) + 111 < 8 ^ (j.val + 2 + 1) := by decide
  let j : Fin 16 := ⟨k - 2, by omega⟩
  have hj : j.val + 2 = k := by
    dsimp [j]
    omega
  simpa only [hj] using h j

private theorem descent (n : ℕ) (hn : 1 < n) (hupper : n + 15 < 8 ^ 18) :
    ∃ t : ℕ, step^[t] n < n := by
  obtain ⟨k, u, hu, hunit, hfactor⟩ := factor_eight (n + 15) (by omega)
  have hk : k < 18 := by
    by_contra h
    have hp : 8 ^ 18 ≤ 8 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 8 ^ k ≤ 8 ^ k * u := by
      simpa using Nat.mul_le_mul_left (8 ^ k) (show 1 ≤ u by omega)
    omega
  have hg := growth n k u hfactor
  have hmod : (step^[k] n + 15) % 8 ≠ 0 := by
    rw [hg, nine_pow_mul_mod]
    exact hunit
  obtain ⟨j, hj⟩ := return_step (step^[k] n) hmod
  refine ⟨j + k, ?_⟩
  rw [Function.iterate_add_apply]
  have hformula : step^[j] (step^[k] n) + 15 = (9 ^ k * u + 112 - u % 8) / 8 := by
    rwa [hg, nine_pow_mul_mod] at hj
  rcases k with _ | k
  · simp at hfactor hformula
    omega
  rcases k with _ | k
  · simp at hfactor hformula
    omega
  have hgap := power_gap (k + 1 + 1) (by omega) hk
  have hprod := Nat.mul_lt_mul_of_pos_right hgap hu
  rw [Nat.add_mul] at hprod
  have h111 : 111 ≤ 111 * u := by
    simpa using Nat.mul_le_mul_left 111 (show 1 ≤ u by omega)
  have hy : 8 ^ (k + 1 + 1 + 1) * u = 8 * (8 ^ (k + 1 + 1) * u) := by
    rw [Nat.pow_succ]
    ac_rfl
  rw [hy] at hprod
  omega

/-- Every positive seed strictly below the boundary enters the designated cycle. -/
theorem exists_iterate_mem_cycle_of_lt (n : ℕ) (hn : 0 < n)
    (hupper : n < 8 ^ 18 - 15) : ∃ t : ℕ, step^[t] n ∈ ([1, 3, 8] : List ℕ) := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  by_cases h1 : n = 1
  · subst n
    exact ⟨0, by simp⟩
  · obtain ⟨j, hj⟩ := descent n (by omega) (by omega)
    obtain ⟨k, hk⟩ := ih (step^[j] n) hj (iterate_pos j n hn) (Nat.lt_trans hj hupper)
    exact ⟨k + j, by rwa [Function.iterate_add_apply]⟩

end HilbertOctant
