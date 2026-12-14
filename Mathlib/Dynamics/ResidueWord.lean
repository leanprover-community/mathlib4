/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Logic.Function.Iterate
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Congruences along iterates of an integer map

Some integer maps divide differences by a fixed modulus, up to multiplication by an integer
coprime to the modulus, on each residue class. For such maps the first `n` orbit residues determine
the initial residue modulo the `n`th power of the modulus.
-/

public section

open Function

namespace Int

/-- Agreement of the first `n` orbit residues modulo `m` is equivalent to congruence of the initial
states modulo `m ^ n` when each step divides differences on the same residue class by `m` up to
a multiplier coprime to `m`. -/
theorem modEq_pow_iff_iterate_modEq {f : ℤ → ℤ} {m : ℤ} (hm : m ≠ 0)
    (step : ∀ ⦃x y : ℤ⦄, x ≡ y [ZMOD m] →
      ∃ a : ℤ, IsCoprime m a ∧ m * (f y - f x) = a * (y - x))
    (n : ℕ) {x y : ℤ} :
    x ≡ y [ZMOD m ^ n] ↔ ∀ k < n, f^[k] x ≡ f^[k] y [ZMOD m] := by
  have step_iff {u v : ℤ} (huv : u ≡ v [ZMOD m]) (k : ℕ) :
      u ≡ v [ZMOD m ^ (k + 1)] ↔ f u ≡ f v [ZMOD m ^ k] := by
    obtain ⟨a, ha, hgap⟩ := step huv
    rw [modEq_iff_dvd, modEq_iff_dvd]
    constructor
    · intro h
      apply Int.dvd_of_mul_dvd_mul_left hm
      rw [← pow_succ', hgap]
      exact dvd_mul_of_dvd_right h
    · intro h
      refine (ha.pow_left (m := k + 1)).dvd_of_dvd_mul_left ?_
      rw [← hgap, pow_succ']
      exact Int.mul_dvd_mul_left _ h
  induction n generalizing x y with
  | zero => simp [modEq_iff_dvd]
  | succ n ih =>
    constructor
    · intro h
      have hxy : x ≡ y [ZMOD m] := h.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero n))
      have htail := ih.mp ((step_iff hxy n).mp h)
      intro k hk
      cases k with
      | zero => exact hxy
      | succ k => simpa only [iterate_succ_apply] using htail k (Nat.lt_of_succ_lt_succ hk)
    · intro h
      have hxy : x ≡ y [ZMOD m] := h 0 (Nat.succ_pos n)
      apply (step_iff hxy n).mpr (ih.mpr ?_)
      intro k hk
      simpa only [iterate_succ_apply] using h (k + 1) (Nat.succ_lt_succ hk)

end Int
