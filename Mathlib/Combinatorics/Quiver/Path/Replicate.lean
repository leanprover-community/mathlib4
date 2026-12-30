/-
Copyright (c) 2025 Matteo Cipollina, Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Michail Karatarakis
-/
module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Logic.Function.Iterate

/-!
# Iterated composition of quiver paths

This file defines `Quiver.Path.replicate`, the `n`-fold composition of a loop with itself.
-/

@[expose] public section

namespace Quiver.Path

variable {V : Type*} [Quiver V] {a : V}

/-- Compose a loop with itself `n` times: `replicate n p` is `p.comp (p.comp (... p))`.
For `n = 0` this is the nil path. -/
def replicate (n : ℕ) (p : Path a a) : Path a a := p.comp^[n] .nil

@[simp] lemma replicate_zero (p : Path a a) : replicate 0 p = .nil := rfl

lemma replicate_succ' (n : ℕ) (p : Path a a) :
    replicate (n + 1) p = p.comp (replicate n p) :=
  Function.iterate_succ_apply' ..

lemma replicate_succ (n : ℕ) (p : Path a a) :
    replicate (n + 1) p = (replicate n p).comp p := by
  induction n with
  | zero => simp [replicate_succ']
  | succ k ih => rw [replicate_succ', ih, ← comp_assoc, ← replicate_succ', ih]

@[simp]
lemma length_replicate (n : ℕ) (p : Path a a) : (replicate n p).length = n * p.length := by
  induction n with
  | zero => simp
  | succ k ih => simp [replicate_succ, ih, Nat.succ_mul]

end Quiver.Path
