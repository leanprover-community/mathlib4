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
