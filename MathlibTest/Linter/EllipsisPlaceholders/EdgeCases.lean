module
import Mathlib.Tactic.Linter.EllipsisPlaceholders

set_option linter.style.ellipsisPlaceholders true
set_option linter.unusedVariables false

/-! Edge cases: synthetic holes and existing ellipsis. -/

private def sixArg (a b c d e f : Nat) : Nat := a

-- `?_` in the hole suffix: do not suggest `..`
#guard_msgs(warning, drop info) in
#check sixArg 1 _ _ _ ?_ ?_

#guard_msgs(warning, drop info) in
#check sixArg _ _ _ ?_ _ _

-- Already ends in `..`
#guard_msgs(warning, drop info) in
#check sixArg 1 2 ..

#guard_msgs(warning, drop info) in
#check sixArg _ _ ..
