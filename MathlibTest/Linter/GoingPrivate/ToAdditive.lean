module

public import Mathlib.Tactic.ToAdditive

set_option doc.verso true
set_option doc.verso.suggestions false

/-! This file tests that `@[going_private]` works together with `to_additive`. -/

public section

namespace GoingPrivateTest

@[to_additive (attr := going_private (since := "2026-12-31"))]
theorem mul_foo {M : Type*} [Mul M] (a b : M) : a * b = a * b := rfl

/-- warning: `mul_foo` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] def mulExposed : {n : Nat // n * 1 = n * 1} := ⟨3, mul_foo 3 1⟩

/-- warning: `add_foo` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] def addExposed : {n : Nat // n + 0 = n + 0} := ⟨3, add_foo 3 0⟩

end GoingPrivateTest
