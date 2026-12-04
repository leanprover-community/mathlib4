module

import Mathlib.Util.ChainRel

/-! Tests for chained relations. -/

/-- info: 1 < 2 ∧ 2 = 2 ∧ 2 ≤ 3 ∧ 3 > 0 : Prop -/
#guard_msgs in
#check (1 < 2 = 2 ≤ 3 > 0 : Prop)

/-- info: 1 ≤ 2 ∧ 2 ≤ 4 ∧ 4 ≥ 0 : Prop -/
#guard_msgs in
#check (1 <= 2 <= 4 >= 0 : Prop)

/-- info: 1 + 2 < 3 + 4 ∧ 3 + 4 = 7 : Prop -/
#guard_msgs in
#check (1 + 2 < 3 + 4 = 7 : Prop)

/-- info: (1 < 2) = True : Prop -/
#guard_msgs in
#check ((1 < 2) = True)

/-- info: 1 + 2 + 3 : Nat -/
#guard_msgs in
#check (1 + 2 + 3)

example : 1 < 2 = 2 ≤ 3 > 0 := by decide

example : ∀ n : Nat, n < n + 1 ≤ n + 2 := by
  intro n
  omega

/--
error: failed to synthesize instance of type class
  LT Prop
-/
#guard_msgs (substring := true) in
#check ((1 < 2) < 3)

/-- info: 1 ∈ [1, 2] ∧ [1, 2] ∈ [[1, 2]] : Prop -/
#guard_msgs in
#check (1 ∈ [1, 2] ∈ [[1, 2]] : Prop)

/-- A test relation, used to check `register_chain_rel` on a fresh symbol. -/
def ChainRelTest.Prec (a b : Nat) : Prop := a < b

local infix:50 " ≺ " => ChainRelTest.Prec

register_chain_rel "≺"

/-- info: 1 ≺ 2 ∧ 2 ≺ 3 : Prop -/
#guard_msgs in
#check (1 ≺ 2 ≺ 3 : Prop)

/-- error: `≺` is already a chainable relation. -/
#guard_msgs in
register_chain_rel "≺"
