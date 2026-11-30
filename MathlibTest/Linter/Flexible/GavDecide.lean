import Mathlib.Tactic.Gavrilovich.Tactics

set_option linter.flexible true

/-! `gav_decide` may follow a flexible tactic. -/

def gavDecideFoo (n : Nat) : Nat := n + 1

#guard_msgs in
example : 0 + gavDecideFoo 1 = 2 := by
  simp
  gav_decide
