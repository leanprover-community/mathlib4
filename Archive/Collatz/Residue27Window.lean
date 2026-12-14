/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Mathlib.Data.Nat.Notation

import Mathlib.Tactic.IntervalCases

/-!
# A finite shortcut parity window for Collatz seeds `27 mod 4096`

For a seed `27 + 4096 * q`, a prefix of at most 16 shortcut steps has positive
parity credit exactly in five cofactor classes modulo 16. This finite certificate
reduces every `q` to its least residue modulo 16.

The source proof is in
[Left to Solve #277443](https://github.com/lefttosolve2/open-math-agents/pull/277443).
-/

namespace Collatz.Residue27

/-- The shortcut Collatz map combines an odd step and its first halving. -/
@[expose] public def shortcut (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Number of odd inputs in the first `t` shortcuts, counting the starting state as the
first input when `t > 0`. -/
@[expose] public def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => (if x % 2 = 0 then 0 else 1) + oddCount t (shortcut x)

private theorem shortcut_add_even (x k : ℕ) :
    shortcut (x + 2 * k) =
      shortcut x + (if x % 2 = 0 then 1 else 3) * k := by
  unfold shortcut
  rw [show (x + 2 * k) % 2 = x % 2 by omega]
  split <;> omega

private theorem oddCount_add_pow (t x k : ℕ) :
    oddCount t (x + 2 ^ t * k) = oddCount t x := by
  induction t generalizing x k with
  | zero => rfl
  | succ t ih =>
    rw [show 2 ^ (t + 1) * k = 2 * (2 ^ t * k) by rw [pow_succ]; ac_rfl]
    simp only [oddCount, show (x + 2 * (2 ^ t * k)) % 2 = x % 2 by omega,
      shortcut_add_even]
    rw [Nat.mul_left_comm (if x % 2 = 0 then 1 else 3), ih]

private theorem count_reduce (q t : ℕ) (ht : t ≤ 16) :
    oddCount t (27 + 4096 * q) = oddCount t (27 + 4096 * (q % 16)) := by
  have hrepr : 27 + 4096 * q = 27 + 4096 * (q % 16) + 2 ^ 16 * (q / 16) := by omega
  rw [hrepr, show (16 : ℕ) = t + (16 - t) by omega, pow_add, Nat.mul_assoc, oddCount_add_pow]

private theorem count_exact_table (r : ℕ) (hr : r < 16) :
    (oddCount 16 (27 + 4096 * r) = 10 ↔ r ∈ [4, 5, 9, 11]) ∧
    (oddCount 16 (27 + 4096 * r) = 9 ↔ r = 13) ∧
    (oddCount 16 (27 + 4096 * r) ≤ 10 ↔ r ∈ [4, 5, 9, 11, 13]) := by
  interval_cases r <;> decide

/-- At shortcut time 16 the parity credit is 2 in classes 4, 5, 9, and 11, and 29
in class 13. The other cofactor classes have negative credit at this time. -/
public theorem credit_at_sixteen (q : ℕ) :
    (oddCount 16 (27 + 4096 * q) = 10 ↔ q % 16 ∈ [4, 5, 9, 11]) ∧
    (oddCount 16 (27 + 4096 * q) = 9 ↔ q % 16 = 13) ∧
    (oddCount 16 (27 + 4096 * q) ≤ 10 ↔ q % 16 ∈ [4, 5, 9, 11, 13]) := by
  rw [count_reduce q 16 (by decide)]
  exact count_exact_table _ (by omega)

private theorem credit_exists_table (r : ℕ) (hr : r < 16) :
    (∃ t : Fin 17, 27 * oddCount (t : ℕ) (27 + 4096 * r) < 17 * (t : ℕ)) ↔
      r ∈ [4, 5, 9, 11, 13] := by
  interval_cases r <;> decide

/-- The five cofactor classes with positive parity credit at some shortcut prefix
of length at most 16 for the starting value `27 + 4096 * q`. -/
public theorem credit_by_sixteen (q : ℕ) :
    (∃ t : ℕ, t ≤ 16 ∧ 27 * oddCount t (27 + 4096 * q) < 17 * t) ↔
      q % 16 ∈ [4, 5, 9, 11, 13] := by
  have htable := credit_exists_table (q % 16) (Nat.mod_lt _ (by decide))
  constructor
  · rintro ⟨t, ht, hcredit⟩
    rw [count_reduce q t ht] at hcredit
    exact htable.mp ⟨⟨t, Nat.lt_succ_of_le ht⟩, hcredit⟩
  · intro h
    obtain ⟨t, hcredit⟩ := htable.mpr h
    have ht : (t : ℕ) ≤ 16 := Nat.le_of_lt_succ t.isLt
    refine ⟨t, ht, ?_⟩
    simpa only [count_reduce q t ht] using hcredit

end Collatz.Residue27
