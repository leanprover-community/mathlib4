/-
Copyright (c) 2025 Concordance Inc. dba Harmonic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

import Mathlib.Init

/-!
# Definition of `Nat.nthRoot`

In this file we define `Nat.nthRoot n a` to be the floor of the `n`th root of `a`.
The function is defined in terms of natural numbers with no dependencies outside of prelude.
-/

@[expose] public section

/-- `Nat.nthRoot n a = ⌊(a : ℝ) ^ (1 / n : ℝ)⌋₊` defined in terms of natural numbers.

For `n ≥ 2`, if `a < 2 ^ n`, then the root is `min a 1`.
Otherwise, we use Newton's method to find a root of $`x^n = a`,
starting from a power of two that is greater than the root and at most twice as large. -/
def Nat.nthRoot : Nat → Nat → Nat
  | 0, _ => 1
  | 1, a => a
  | n + 2, a =>
    if a.log2 < n + 2 then min a 1 else
      -- `a < 2 ^ (a.log2 + 1) ≤ guess ^ (n + 2)`,
      -- since `a.log2 < (a.log2 / (n + 2) + 1) * (n + 2)`
      let guess := 2 ^ (a.log2 / (n + 2) + 1)
      go n a guess guess
    where
      /-- Auxiliary definition for `Nat.nthRoot`.

      Given natural numbers `n`, `a`, `fuel`, `guess`
      such that `⌊(a : ℝ) ^ (1 / (n + 2) : ℝ)⌋₊ ≤ guess ≤ fuel`,
      returns `⌊(a : ℝ) ^ (1 / (n + 2) : ℝ)⌋₊`.

      The auxiliary number `guess` is the current approximation in Newton's method,
      tracked in the arguments so that the definition uses a tail recursion
      which is unfolded into a loop by the compiler.

      The auxiliary number `fuel` is an upper estimate on the number of steps in Newton's method.
      Any number `fuel ≥ guess` is guaranteed to work, but smaller numbers may work as well.
      If `fuel` is too small, then `Nat.nthRoot.go` returns the result of the `fuel`th step
      of Newton's method.
      -/
      go (n a : Nat)
      | 0, guess => guess
      | fuel + 1, guess =>
        let next := (a / guess ^ (n + 1) + (n + 1) * guess) / (n + 2)
        if next < guess then go n a fuel next else guess
