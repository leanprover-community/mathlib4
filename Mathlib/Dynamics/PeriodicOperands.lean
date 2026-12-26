/-
Copyright (c) 2026 Joshua Elfers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Elfers
-/
module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Common

/-!
# Periodic operand transformations

If a function `f` is iterated simultaneously on every component of a tuple of
operands, and at some phase `K` every component has become periodic with
period dividing `L`, then the whole operand tuple — and hence any expression
built from those operands, with its operations and operand positions held
fixed — is periodic with period dividing `L` from phase `K` on.

This is the general dynamical fact behind synchronized transformations of
finite expressions; the Collatz instance is in
`Mathlib/NumberTheory/SynchronizedCollatz.lean`.
-/

@[expose] public section

/-- If `f^[K + L] (v j) = f^[K] (v j)` for every component `j`, then the whole
operand tuple at phase `K + L` equals the tuple at phase `K`. -/
theorem iterate_tuple_eq_of_forall {α ι : Type*} (f : α → α) (v : ι → α)
    {K L : ℕ} (h : ∀ j, f^[K + L] (v j) = f^[K] (v j)) :
    (fun j => f^[K + L] (v j)) = (fun j => f^[K] (v j)) :=
  funext h

/-- If every component value at phase `K` is fixed by `f^[L]`, then the whole
operand tuple at phase `K + L` equals the tuple at phase `K`. -/
theorem iterate_tuple_eq_of_forall_fixed {α ι : Type*} (f : α → α) (v : ι → α)
    {K L : ℕ} (h : ∀ j, f^[L] (f^[K] (v j)) = f^[K] (v j)) :
    (fun j => f^[K + L] (v j)) = (fun j => f^[K] (v j)) := by
  apply iterate_tuple_eq_of_forall
  intro j
  rw [Nat.add_comm K L, Function.iterate_add_apply]
  exact h j
