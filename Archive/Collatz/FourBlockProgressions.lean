/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Logic.Function.Iterate
import Lean.Elab.Tactic.Omega

/-!
# Arithmetic progressions in aligned expanding Collatz blocks

The shortcut Collatz map has four specified expanding blocks of length five, determined by
residues modulo 32. Starts that follow only these blocks forever form a set with no
nonconstant three-term arithmetic progression. The proof follows a progression through
successive blocks and shows that its gap is divisible by arbitrarily large powers of two.

The finite gap theorem and its all-depth consequence come from
[Left to Solve PR #277424](https://github.com/lefttosolve2/open-math-agents/pull/277424).
-/

public section

namespace Collatz.FourBlock

/-- The shortcut Collatz map, combining each odd step with one halving. -/
def shortcut (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The four start residues of the selected five-step blocks. -/
def allowed (n : ℕ) : Prop :=
  n % 32 = 7 ∨ n % 32 = 9 ∨ n % 32 = 15 ∨ n % 32 = 27

/-- One aligned block of five shortcut Collatz steps. -/
def block (n : ℕ) : ℕ := shortcut^[5] n

/-- Each of the first `k` aligned blocks of the orbit starting at `n` is allowed. -/
def survives : ℕ → ℕ → Prop
  | 0, _ => True
  | k + 1, n => allowed n ∧ survives k (block n)

private def multiplier : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => multiplier k (shortcut n) * (if n % 2 = 0 then 1 else 3)

private theorem shortcut_lift (n q : ℕ) :
    shortcut (n + 2 * q) = shortcut n + (if n % 2 = 0 then 1 else 3) * q := by
  unfold shortcut
  rw [show (n + 2 * q) % 2 = n % 2 by omega]
  split <;> omega

private theorem iterate_lift (k n q : ℕ) :
    shortcut^[k] (n + 2 ^ k * q) = shortcut^[k] n + multiplier k n * q := by
  induction k generalizing n q with
  | zero => simp [multiplier]
  | succ k ih =>
    rw [show 2 ^ (k + 1) * q = 2 * (2 ^ k * q) by rw [pow_succ]; ac_rfl]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, shortcut_lift,
      Nat.mul_left_comm (if n % 2 = 0 then 1 else 3), ih]
    simp only [multiplier, Nat.mul_assoc]

private theorem block_formula (n : ℕ) (h : allowed n) :
    block n = 81 * (n / 32) + block (n % 32) := by
  have hn : n = n % 32 + 2 ^ 5 * (n / 32) := by omega
  have hm : multiplier 5 (n % 32) = 81 := by
    rcases h with h | h | h | h <;> rw [h] <;> decide
  conv_lhs => rw [hn]
  rw [block, iterate_lift, hm, Nat.add_comm]
  rfl

private theorem block_values :
    block 7 = 20 ∧ block 9 = 26 ∧ block 15 = 40 ∧ block 27 = 71 := by decide

private theorem allowed_odd (n : ℕ) (h : allowed n) : n % 2 = 1 := by
  unfold allowed at h
  omega

private theorem lifted_residues (n : ℕ) (h : allowed n) (hnext : (block n) % 2 = 1) :
    n % 64 = 27 ∨ n % 64 = 39 ∨ n % 64 = 41 ∨ n % 64 = 47 := by
  have hf := block_formula n h
  rcases block_values with ⟨h7, h9, h15, h27⟩
  rcases h with h | h | h | h <;> simp only [h, h7, h9, h15, h27] at hf <;> omega

private theorem final_gap (a d : ℕ) (ha : allowed a) (hb : allowed (a + d))
    (hc : allowed (a + 2 * d)) : 4 ∣ d := by
  unfold allowed at *
  omega

/-- If all three terms of an arithmetic progression follow two allowed blocks, its gap is
`32 * q` for some `q`. The first block sends the progression to one with gap `81 * q`. -/
theorem midpoint_propagates (a d : ℕ) (ha : survives 2 a)
    (hb : survives 2 (a + d)) (hc : survives 2 (a + 2 * d)) :
    ∃ q : ℕ, d = 32 * q ∧
      block (a + d) = block a + 81 * q ∧
      block (a + 2 * d) = block a + 2 * (81 * q) := by
  obtain ⟨ha0, ha1, _⟩ := ha
  obtain ⟨hb0, hb1, _⟩ := hb
  obtain ⟨hc0, hc1, _⟩ := hc
  have ha64 := lifted_residues a ha0 (allowed_odd _ ha1)
  have hb64 := lifted_residues _ hb0 (allowed_odd _ hb1)
  have hc64 := lifted_residues _ hc0 (allowed_odd _ hc1)
  have hd : d % 32 = 0 := by omega
  have hab : (a + d) % 32 = a % 32 := by omega
  have hac : (a + 2 * d) % 32 = a % 32 := by omega
  have hfa := block_formula a ha0
  have hfb := block_formula (a + d) hb0
  have hfc := block_formula (a + 2 * d) hc0
  rw [hab] at hfb
  rw [hac] at hfc
  exact ⟨d / 32, by omega, by omega, by omega⟩

/-- For a progression whose terms each follow `b + 1` allowed blocks, its gap is divisible by
`4 * 32 ^ b`. -/
theorem surviving_progression_gap (b a d : ℕ) (ha : survives (b + 1) a)
    (hb : survives (b + 1) (a + d)) (hc : survives (b + 1) (a + 2 * d)) :
    4 * 32 ^ b ∣ d := by
  induction b generalizing a d with
  | zero => simpa using final_gap a d ha.1 hb.1 hc.1
  | succ b ih =>
    obtain ⟨q, hq, hmiddle, hright⟩ := midpoint_propagates a d
      ⟨ha.1, ha.2.1, trivial⟩ ⟨hb.1, hb.2.1, trivial⟩ ⟨hc.1, hc.2.1, trivial⟩
    have hgap : 4 * 32 ^ b ∣ 81 * q :=
      ih (block a) (81 * q) ha.2 (hmiddle ▸ hb.2) (hright ▸ hc.2)
    have hcop : Nat.Coprime (4 * 32 ^ b) 81 :=
      (by decide : Nat.Coprime 4 81).mul_left
        ((by decide : Nat.Coprime 32 81).pow_left b)
    obtain ⟨z, hz⟩ := hcop.dvd_of_dvd_mul_left hgap
    refine ⟨z, ?_⟩
    rw [hq, hz, pow_succ]
    ac_rfl

/-- Three equally spaced starts with a positive gap cannot all follow the four allowed blocks
forever. -/
theorem no_infinite_surviving_progression (a d : ℕ) (hd : 0 < d)
    (ha : ∀ b, survives b a) (hb : ∀ b, survives b (a + d))
    (hc : ∀ b, survives b (a + 2 * d)) : False := by
  have hpow : ∀ b : ℕ, b + 1 ≤ 32 ^ b := by
    intro b
    induction b with
    | zero => decide
    | succ b ih => rw [pow_succ]; omega
  have hdiv := surviving_progression_gap d a d (ha (d + 1)) (hb (d + 1)) (hc (d + 1))
  have hle := Nat.le_of_dvd hd hdiv
  have hbound := hpow d
  omega

/-- The set of starts that always follow the four allowed blocks has no nonconstant
three-term arithmetic progression. -/
theorem threeAPFree_survives : ThreeAPFree {n | ∀ b, survives b n} := by
  rw [threeAPFree_iff_eq_right]
  intro a ha b hb c hc h
  have oriented {x y z : ℕ} (hx : ∀ k, survives k x) (hy : ∀ k, survives k y)
      (hz : ∀ k, survives k z) (hxyz : x + z = y + y) (hxz : x < z) : False := by
    have hd : 0 < y - x := by omega
    have hxy : x + (y - x) = y := by omega
    have hxz' : x + 2 * (y - x) = z := by omega
    exact no_infinite_surviving_progression x (y - x) hd hx
      (fun k ↦ by simpa only [hxy] using hy k) (fun k ↦ by simpa only [hxz'] using hz k)
  rcases lt_trichotomy a c with hac | hac | hca
  · exact (oriented ha hb hc h hac).elim
  · exact hac
  · exact (oriented hc hb ha (by omega) hca).elim

end Collatz.FourBlock
