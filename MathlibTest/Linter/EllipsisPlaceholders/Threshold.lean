module
import Mathlib.Tactic.Linter.EllipsisPlaceholders

set_option linter.style.ellipsisPlaceholders true
set_option linter.unusedVariables false

/-! Threshold boundary tests for `ellipsisPlaceholders` (default `5`; later expected `4`). -/

private def fourArg (a b c d : Nat) : Nat := a + b + c + d
private def fiveArg (a b c d e : Nat) : Nat := a + b + c + d + e

-- Default threshold 5: four trailing holes are silent
#guard_msgs(warning, drop info) in
#check fourArg _ _ _ _

/--
warning: Replace 5 trailing `_` placeholders with `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisPlaceholders false`
-/
#guard_msgs(warning, drop info) in
#check fiveArg _ _ _ _ _

/--
warning: Replace 4 trailing `_` placeholders with `..`.

Note: This linter can be disabled with `set_option linter.style.ellipsisPlaceholders false`
-/
#guard_msgs(warning, drop info) in
set_option linter.style.ellipsisPlaceholders.minTrailingHoles 4 in
#check fourArg _ _ _ _

#guard_msgs(warning, drop info) in
set_option linter.style.ellipsisPlaceholders.minTrailingHoles 4 in
#check fourArg 1 _ _ _
