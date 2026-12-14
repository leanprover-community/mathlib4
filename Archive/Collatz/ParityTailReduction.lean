/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Archive.Collatz.ParityCertificate

/-!
# A parity-window reduction for the ordinary Collatz map

The merged [Left to Solve reduction #225197](https://github.com/lefttosolve2/open-math-agents/pull/225197)
separates the finite certificate below 32768 from a shifted parity-window hypothesis above that
cutoff. The finite certificate was proved in [Left to Solve #231185](https://github.com/lefttosolve2/open-math-agents/pull/231185).

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416).
OpenAI Codex assisted with the adaptation to the Mathlib Archive API.
-/

@[expose] public section

open Function

namespace Collatz

private theorem even_count_add_two_of_odd (n m : ℕ) (hodd : n % 2 = 1) :
    ((Finset.range (2 + m)).filter (fun i ↦ ordinaryStep^[i] n % 2 = 0)).card =
      1 + ((Finset.range m).filter
        (fun i ↦ ordinaryStep^[i] ((3 * n + 1) / 2) % 2 = 0)).card := by
  have hn : ¬ Even n := by rw [Nat.even_iff]; omega
  have hs : ordinaryStep n = 3 * n + 1 := ite_eq_right hn
  have he : Even (3 * n + 1) := by rw [Nat.even_iff]; omega
  have htwo : ordinaryStep^[2] n = (3 * n + 1) / 2 := by
    rw [show 2 = 1 + 1 by decide, Function.iterate_add_apply]
    simp only [Function.iterate_one, hs]
    exact ite_eq_left he
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range 2, if ordinaryStep^[i] n % 2 = 0 then 1 else 0) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Function.iterate_zero_apply, Function.iterate_one, hs, hodd]
    simp [Nat.even_iff.mp he]
  rw [hp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm, Function.iterate_add_apply, htwo]

/-- The finite certificate and the shifted parity-window hypothesis for eligible seeds at least
32768 imply existence of a nonempty ordinary parity window for all eligible seeds at least 10000.
The shifted hypothesis is an explicit premise. -/
theorem exists_even_count_window_of_shifted_tail
    (tail : ∀ n : ℕ, 32768 ≤ n →
      n % 1024 ∈ parityCertificateResidues → n % 4096 ∉ parityCertificateExcludedResidues →
      n % 3 ≠ 2 → ∃ m : ℕ,
        27 * m + 10 ≤ 44 * ((Finset.range m).filter
          (fun i ↦ ordinaryStep^[i] ((3 * n + 1) / 2) % 2 = 0)).card)
    (n : ℕ) (hn : 10000 ≤ n) (hr : n % 1024 ∈ parityCertificateResidues)
    (hx : n % 4096 ∉ parityCertificateExcludedResidues) (h3 : n % 3 ≠ 2) :
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i ↦ ordinaryStep^[i] n % 2 = 0)).card := by
  by_cases hsmall : n < 32768
  · exact ⟨240, by decide, even_count_240 n hn hsmall hr hx h3⟩
  · have hall : parityCertificateResidues.all (fun r ↦ decide (r % 2 = 1)) = true := by
      decide
    have hresidue : n % 1024 % 2 = 1 := of_decide_eq_true (List.all_eq_true.mp hall _ hr)
    have hodd : n % 2 = 1 := by omega
    obtain ⟨m, hm⟩ := tail n (by omega) hr hx h3
    refine ⟨2 + m, by omega, ?_⟩
    rw [even_count_add_two_of_odd n m hodd]
    omega

end Collatz
