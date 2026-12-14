/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Archive.Collatz.ParityCertificate

/-!
# Endpoints of Collatz halving blocks

A run of odd steps each followed by one halving has an exact affine formula at its endpoint.
Factoring the resulting even endpoint then specifies the remaining halvings. This file ports the
parity and endpoint theorems from [Left to Solve #278116](https://github.com/lefttosolve2/open-math-agents/pull/278116).
-/

@[expose] public section

open Function

namespace Collatz

private theorem odd_pair (x : ℕ) (hx : x % 2 = 1) :
    ordinaryStep^[2] x + 1 = 3 * (x + 1) / 2 := by
  have hs : ordinaryStep x = 3 * x + 1 := by
    have hodd : ¬ Even x := fun h ↦ by have := Nat.even_iff.mp h; omega
    exact ite_eq_right hodd
  have ht : ordinaryStep (3 * x + 1) = (3 * x + 1) / 2 :=
    ite_eq_left (Nat.even_iff.mpr (by omega))
  rw [show 2 = 1 + 1 by decide, iterate_add_apply, iterate_one, hs, ht]
  omega

private theorem odd_run (x r u : ℕ) (hx : x + 1 = 2 ^ r * u) :
    ordinaryStep^[2 * r] x + 1 = 3 ^ r * u := by
  induction r generalizing x u with
  | zero => simpa using hx
  | succ r ih =>
    have hfactor : x + 1 = 2 * (2 ^ r * u) := by
      rw [hx, pow_succ]
      ac_rfl
    have hnext : ordinaryStep^[2] x + 1 = 2 ^ r * (3 * u) := by
      rw [odd_pair x (by omega), hfactor, show 2 ^ r * (3 * u) = 3 * (2 ^ r * u) by ac_rfl]
      omega
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, iterate_add_apply, ih _ _ hnext, pow_succ]
    ac_rfl

/-- If `x + 1 = 2 ^ r * u` with odd `u`, the starts of the first `r` two-step pairs
are odd and the state after `2 * r` steps is even. -/
theorem shortcut_odd_run_parities (x r u : ℕ) (hx : x + 1 = 2 ^ r * u)
    (hu : u % 2 = 1) :
    (∀ t : ℕ, t < r → ordinaryStep^[2 * t] x % 2 = 1) ∧
      ordinaryStep^[2 * r] x % 2 = 0 := by
  constructor
  · intro t ht
    obtain ⟨d, hd⟩ : ∃ d : ℕ, r = t + d + 1 := ⟨r - t - 1, by omega⟩
    have hfactor : x + 1 = 2 ^ t * (2 * (2 ^ d * u)) := by
      rw [hx, hd, pow_succ, pow_add]
      ac_rfl
    have heq := odd_run x t _ hfactor
    rw [show 3 ^ t * (2 * (2 ^ d * u)) = 2 * (3 ^ t * (2 ^ d * u)) by ac_rfl] at heq
    omega
  · have hpow : Odd ((3 : ℕ) ^ r) := (show Odd (3 : ℕ) by decide).pow
    have hodd := hpow.mul (Nat.odd_iff.mpr hu)
    have hmod := Nat.odd_iff.mp hodd
    have heq := odd_run x r u hx
    omega

private theorem even_run (s v : ℕ) : ordinaryStep^[s] (2 ^ s * v) = v := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hfactor : 2 ^ (s + 1) * v = 2 * (2 ^ s * v) := by
      rw [pow_succ]
      ac_rfl
    have hstep : ordinaryStep (2 * (2 ^ s * v)) = 2 ^ s * v := by
      rw [ordinaryStep, ite_eq_left (even_two_mul _)]
      omega
    rw [iterate_succ_apply, hfactor, hstep]
    exact ih

/-- The factorizations `x + 1 = 2 ^ r * u` and `3 ^ r * u = 2 ^ s * v + 1`
determine the endpoint after `2 * r + s` ordinary Collatz steps. -/
theorem block_endpoint (x r u s v : ℕ) (hx : x + 1 = 2 ^ r * u)
    (hcontract : 3 ^ r * u = 2 ^ s * v + 1) :
    ordinaryStep^[2 * r + s] x = v := by
  have hrun := odd_run x r u hx
  have hend : ordinaryStep^[2 * r] x = 2 ^ s * v := by omega
  rw [Nat.add_comm (2 * r) s, iterate_add_apply, hend, even_run]

end Collatz
