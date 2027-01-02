/-
Copyright (c) 2026 dringsim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dringsim
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Primitive recursive functions on `ℕ`

This file provides more examples of primitive recursive functions on `ℕ`.
-/

@[expose] public section

namespace Nat

namespace Primrec

protected theorem factorial : Nat.Primrec (·!) :=
  (prec1 1 (mul.comp (pair (Primrec.succ.comp left) right))).of_eq fun n ↦ by
    simp; induction n <;> simp [*, Nat.factorial_succ]

protected theorem fib : Nat.Primrec Nat.fib :=
  let fibaux (n) := Nat.pair (Nat.fib n) (Nat.fib (n + 1))
  have fib_eq_fibaux {n} : Nat.fib n = (Nat.unpair (fibaux n)).1 := by
    unfold fibaux
    simp
  have fibaux_succ {n} : fibaux (n + 1) = Nat.pair
      (unpair (fibaux n)).2 ((unpair (fibaux n)).1 + (unpair (fibaux n)).2) := by
    unfold fibaux
    simp [Nat.fib_add_two]
  have fibaux_rec : Nat.Primrec fibaux :=
    (prec1 (Nat.pair (Nat.fib 0) (Nat.fib 1))
      (pair (right.comp right) (add.comp (pair (left.comp right) (right.comp right))))).of_eq
      fun n ↦ by simp; induction n <;> simp [*]; rfl
  (left.comp fibaux_rec).of_eq fun _ ↦ fib_eq_fibaux.symm

end Primrec

end Nat

namespace Primrec

theorem nat_dist : Primrec₂ Nat.dist :=
  nat_add.comp nat_sub nat_sub.swap

theorem nat_factorial : Primrec Nat.factorial :=
  nat_iff.2 Nat.Primrec.factorial

theorem nat_fib : Primrec Nat.fib :=
  nat_iff.2 Nat.Primrec.fib

theorem nat_prime : PrimrecPred Nat.Prime := by
  refine PrimrecPred.of_eq ?_ fun n ↦ Nat.prime_def_lt.symm
  have hR : PrimrecRel fun m n : ℕ ↦ m ∣ n → m = 1 :=
    nat_dvd.imp (Primrec.eq.comp fst (const 1))
  exact (nat_le.comp (const 2) .id).and <| hR.forall_lt.comp .id .id

end Primrec
