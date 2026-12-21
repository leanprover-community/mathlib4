module
import Mathlib.Tactic.Widget.Calc

set_option doc.verso true
set_option doc.verso.suggestions false

set_option doc.verso.suggestions false

/-!
Note that while the suggestions look incorrectly indented here,
this is an artifact of the rendering to a string for `guard_msgs` ({url}`https://github.com/leanprover/lean4/issues/7191`).

When used from the widget that appears in VSCode, they insert correctly-indented code.
-/

/--
info: Create calc tactic:
  [apply] calc
    1 = 1 := by sorry
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example : 1 = 1 := by
  have := 0
  calc?

/--
info: Create calc tactic:
  [apply] calc
    a ≤ a := by sorry
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (a : Nat) : a ≤ a := by
  calc?

-- an indented `calc?`

/--
info: Create calc tactic:
  [apply] calc
    a ≤ a := by sorry
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (a : Nat) : a ≤ a := by
  focus
    calc?

-- a deliberately long line
/--
info: Create calc tactic:
  [apply] calc
    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
              1 +
            1 +
          1 =
        8 + 8 + 8 + 8 :=
      by sorry
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example :
    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 + 8 + 8 + 8 := by
  calc?
