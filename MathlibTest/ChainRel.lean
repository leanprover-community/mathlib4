module

public import Mathlib.Util.ChainRel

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

-- A following token must not be pulled into a failed chain.
example : 1 < 2 := by decide

/-- A binary function, so `a < m > b` can denote `m a b`. -/
def ChainRelTest.constLeft (a _b : Nat) : Nat := a

-- `a < m > b` is its own notation, not the chain `a < m ∧ m > b`.
local notation a " <" m:51 "> " b => m a b

/-- info: ChainRelTest.constLeft 1 2 : Nat -/
#guard_msgs in
#check (1 <ChainRelTest.constLeft> 2)

-- `=Q` is a longer token than `=`.
local syntax:50 term:51 " =Q " term:51 : term
local macro_rules | `($a =Q $b) => `($a = $b)

/-- info: 1 = 2 : Prop -/
#guard_msgs in
#check (1 =Q 2)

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
