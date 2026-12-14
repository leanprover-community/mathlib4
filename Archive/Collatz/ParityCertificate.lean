/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases

/-!
# A finite parity certificate for the Collatz map

We record the 240-step certificate for the residual seed classes between 10000 and 32768
from [Left to Solve PR #231185](https://github.com/lefttosolve2/open-math-agents/pull/231185).
The computation checks the selected residues in each block of 1024 seeds in the kernel.
-/

@[expose] public section

namespace Collatz

open Function

/-- The ordinary Collatz step divides an even input by two and sends an odd input to `3 * n + 1`. -/
def ordinaryStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

private def evenCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => (if n % 2 = 0 then 1 else 0) + evenCount m (ordinaryStep n)

private theorem evenCount_eq (m n : ℕ) :
    evenCount m n = ((Finset.range m).filter (fun i => ordinaryStep^[i] n % 2 = 0)).card := by
  induction m generalizing n with
  | zero => simp [evenCount]
  | succ m ih =>
    rw [evenCount, ih]
    simp only [Finset.card_filter]
    rw [show m + 1 = 1 + m by omega, Finset.sum_range_add, Finset.sum_range_one]
    simp only [Function.iterate_zero_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]

/-- The residue classes modulo 1024 selected by the finite parity certificate. -/
def parityCertificateResidues : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283,
    303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623,
    639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927,
    935, 959, 991, 1007, 1019, 1023]

/-- The residue classes modulo 4096 excluded from the finite parity certificate. -/
def parityCertificateExcludedResidues : List ℕ :=
  [231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031,
    2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063]

private abbrev Certified (n : ℕ) : Prop :=
  n % 4096 ∉ parityCertificateExcludedResidues → n % 3 ≠ 2 →
    27 * 240 ≤ 44 * evenCount 240 n

set_option maxHeartbeats 0 in
-- Kernel decision evaluates the 240-step trace for the selected residues in each block.
set_option maxRecDepth 4096 in
private theorem finite_certificate (n : ℕ) (hlo : 10000 ≤ n) (hhi : n < 32768)
    (hmem : n % 1024 ∈ parityCertificateResidues) : Certified n := by
  let q := n / 1024
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  have hqlo : 9 ≤ q := by
    dsimp [q]
    omega
  have hqhi : q < 32 := by
    dsimp [q]
    omega
  have hn : 1024 * q + parityCertificateResidues.get r = n := by
    rw [hr]
    exact Nat.div_add_mod n 1024
  suffices h : ∀ a : Fin parityCertificateResidues.length,
      Certified (1024 * q + parityCertificateResidues.get a) by
    simpa only [hn] using h r
  interval_cases q <;> decide +kernel

/-- At least 148 of the first 240 ordinary Collatz inputs are even for eligible seeds in
the finite interval from 10000 through 32767. -/
theorem even_count_240 (n : ℕ) (hlo : 10000 ≤ n) (hhi : n < 32768)
    (hmem : n % 1024 ∈ parityCertificateResidues)
    (hexcl : n % 4096 ∉ parityCertificateExcludedResidues) (hmod : n % 3 ≠ 2) :
    27 * 240 ≤ 44 * ((Finset.range 240).filter fun i ↦ ordinaryStep^[i] n % 2 = 0).card := by
  rw [← evenCount_eq]
  exact finite_certificate n hlo hhi hmem hexcl hmod

end Collatz
