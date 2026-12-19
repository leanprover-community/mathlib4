module
import Mathlib.Tactic.Linter.EllipsisPlaceholders

set_option linter.style.ellipsisPlaceholders true
set_option linter.unusedVariables false

/-! Tests for the `ellipsisPlaceholders` linter (default threshold `≥ 5`). -/

private def fiveArg (a b c d e : Nat) : Nat := a + b + c + d + e
private def sixArg (a b c d e f : Nat) : Nat := a

/--
warning: Replace 5 trailing `_` placeholders with `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisPlaceholders false`
-/
#guard_msgs(warning, drop info) in
#check fiveArg _ _ _ _ _

#guard_msgs(warning, drop info) in
#check fiveArg 1 _ _ _ _

/--
warning: Replace 6 trailing `_` placeholders with `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisPlaceholders false`
-/
#guard_msgs(warning, drop info) in
#check sixArg _ _ _ _ _ _

-- Below default threshold: no warning
#guard_msgs(warning, drop info) in
#check fiveArg 1 2 3 _ _

-- Already uses `..`
#guard_msgs(warning, drop info) in
#check fiveArg 1 ..

-- `@f` is ignored: `@f ..` would fill implicits as well as the explicit holes.
#guard_msgs(warning, drop info) in
#check @fiveArg _ _ _ _ _

-- Five holes on a function of seven arguments. `..` would also fill `f` and `g`.
private def sevenArg (a b c d e f g : Nat) : Nat := a

#guard_msgs(warning, drop info) in
#check sevenArg _ _ _ _ _

/--
warning: Replace 5 trailing `_` placeholders with `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisPlaceholders false`
-/
#guard_msgs(warning, drop info) in
#check sevenArg 1 2 _ _ _ _ _

-- Field notation. Five holes match `..`; the sixth is a defaulted argument, which `..` would not leave open.
structure NatBox where
  n : Nat

def NatBox.take (b : NatBox) (a c d e f : Nat) (h : a = a := by rfl) : Nat := a + b.n

/--
warning: Replace 5 trailing `_` placeholders with `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisPlaceholders false`
-/
#guard_msgs(warning, drop info) in
#check (NatBox.mk 0).take _ _ _ _ _

#guard_msgs(warning, drop info) in
#check (NatBox.mk 0).take _ _ _ _ _ _

-- Syntax quotations are not applications in this file.
#guard_msgs(warning, drop info) in
run_cmd do
  let _ ← `(fiveArg _ _ _ _ _)
  pure ()
