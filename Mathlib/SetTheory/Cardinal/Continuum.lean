/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Cardinality of continuum

The material formerly in this file has been moved, mostly to `SetTheory.Cardinal.Aleph`.
-/

deprecated_module (since := "2026-12-13")

@[expose] public section

namespace Cardinal

universe u v

open Cardinal

/-- Cardinality of the continuum. -/
@[deprecated "write `beth 1` instead, using the same notation" (since := "2026-12-13")]
def continuum : Cardinal.{u} :=
  2 ^ ℵ₀

@[deprecated lift_beth +typeChanged (since := "2026-12-13")]
theorem lift_continuum : lift.{v} 𝔠 = 𝔠 := by
  simp

@[deprecated aleph0_le_beth +typeChanged (since := "2026-12-13")]
theorem aleph0_le_continuum : ℵ₀ ≤ 𝔠 :=
  aleph0_le_beth _

@[deprecated "Now a syntactic tautology" (since := "2026-12-13"), nolint synTaut]
theorem beth_one : ℶ_ 1 = 𝔠 := rfl

@[deprecated natCast_lt_beth +typeChanged (since := "2026-12-13")]
theorem nat_lt_continuum (n : ℕ) : ↑n < 𝔠 :=
  natCast_lt_beth n 1

@[deprecated beth_pos +typeChanged (since := "2026-12-13")]
theorem continuum_pos : 0 < 𝔠 :=
  beth_pos 1

@[deprecated beth_ne_zero +typeChanged (since := "2026-12-13")]
theorem continuum_ne_zero : 𝔠 ≠ 0 :=
  beth_ne_zero 1

@[deprecated aleph_le_beth +typeChanged (since := "2026-12-13")]
theorem aleph_one_le_continuum : ℵ₁ ≤ 𝔠 :=
  aleph_le_beth 1

@[deprecated beth_toNat +typeChanged (since := "2026-12-13")]
theorem continuum_toNat : toNat 𝔠 = 0 := by
  simp

@[deprecated beth_toENat +typeChanged (since := "2026-12-13")]
theorem continuum_toENat : toENat 𝔠 = ⊤ := by
  simp

@[deprecated aleph0_add_eq +typeChanged (since := "2026-12-13")]
theorem aleph0_add_continuum : ℵ₀ + 𝔠 = 𝔠 := by
  simp

@[deprecated add_aleph0_eq +typeChanged (since := "2026-12-13")]
theorem continuum_add_aleph0 : 𝔠 + ℵ₀ = 𝔠 := by
  simp

@[deprecated add_eq_self +typeChanged (since := "2026-12-13")]
theorem continuum_add_self : 𝔠 + 𝔠 = 𝔠 := by
  simp

@[deprecated nat_add_eq +typeChanged (since := "2026-12-13")]
theorem nat_add_continuum (n : ℕ) : ↑n + 𝔠 = 𝔠 := by
  simp

@[deprecated add_nat_eq +typeChanged (since := "2026-12-13")]
theorem continuum_add_nat (n : ℕ) : 𝔠 + n = 𝔠 := by
  simp

@[deprecated ofNat_add_eq +typeChanged (since := "2026-12-13")]
theorem ofNat_add_continuum {n : ℕ} [Nat.AtLeastTwo n] : ofNat(n) + 𝔠 = 𝔠 := by
  simp

@[deprecated add_ofNat_eq +typeChanged (since := "2026-12-13")]
theorem continuum_add_ofNat {n : ℕ} [Nat.AtLeastTwo n] : 𝔠 + ofNat(n) = 𝔠 := by
  simp

@[deprecated mul_eq_self +typeChanged (since := "2026-12-13")]
theorem continuum_mul_self : 𝔠 * 𝔠 = 𝔠 := by
  simp

@[deprecated mul_aleph0_eq +typeChanged (since := "2026-12-13")]
theorem continuum_mul_aleph0 : 𝔠 * ℵ₀ = 𝔠 := by
  simp

@[deprecated aleph0_mul_eq +typeChanged (since := "2026-12-13")]
theorem aleph0_mul_continuum : ℵ₀ * 𝔠 = 𝔠 := by
  simp

@[deprecated nat_mul_eq +typeChanged (since := "2026-12-13")]
theorem nat_mul_continuum {n : ℕ} (hn : n ≠ 0) : ↑n * 𝔠 = 𝔠 := by
  simp [hn]

@[deprecated mul_nat_eq +typeChanged (since := "2026-12-13")]
theorem continuum_mul_nat {n : ℕ} (hn : n ≠ 0) : 𝔠 * n = 𝔠 := by
  simp [hn]

@[deprecated ofNat_mul_eq +typeChanged (since := "2026-12-13")]
theorem ofNat_mul_continuum {n : ℕ} [Nat.AtLeastTwo n] : ofNat(n) * 𝔠 = 𝔠 := by
  simp

@[deprecated mul_ofNat_eq +typeChanged (since := "2026-12-13")]
theorem continuum_mul_ofNat {n : ℕ} [Nat.AtLeastTwo n] : 𝔠 * ofNat(n) = 𝔠 := by
  simp

end Cardinal
