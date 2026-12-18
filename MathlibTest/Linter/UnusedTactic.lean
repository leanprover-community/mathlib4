module
import Batteries.Tactic.PermuteGoals
import Batteries.Tactic.SeqFocus
import Mathlib.Tactic.Linter.UnusedTactic
import Mathlib.Tactic.AdaptationNote

set_option doc.verso true
set_option doc.verso.suggestions false

example (h : 0 + 1 = 0) : False := by
  change 1 = 0 at h
  simp at h

example : 0 + 1 = 1 := by
  change 1 = 1
  rfl

/--
warning: Unused tactic linter: `change 1 = 1` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : 1 = 1 := by
  change 1 = 1
  rfl

set_option linter.defProp false in
def why2 : True → True := (by refine ·)

example : True := by
  #adaptation_note /-- hi -/
  exact .intro

-- `;` is unseen by the linter
example : True ∧ True := by
  constructor; all_goals trivial;

set_option linter.unusedTactic true
/--
warning: Unused tactic linter: `congr` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
---
warning: Unused tactic linter: there are no goals left for `done`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
-- the linter notices that `congr` is unused
example : True := by
  congr
  constructor
  done

/--
warning: Unused tactic linter: `<;>` can be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
---
warning: Unused tactic linter: `show False` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True := by
  show True -- `show` does not warn.
  guard_target = True -- `guard_target` also does not warn
  trivial <;> show False -- But, if it doesn't run at all, `show` does warn.

/--
warning: Unused tactic linter: `simp` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True := by
  conv =>
    skip -- `skip` in `conv` mode does not warn.
    guard_target = True -- `guard_target` also does not warn
    simp -- other tactics in `conv` mode do warn
  trivial

example (a b : Nat) (h : a + 1 ≤ b + 1) : max a b ≤ b := by
  -- The linter does not look inside of dischargers, no matter whether it's actually used or not.
  have : True := by simp (disch := grind)
  simp (disch := grind) [Nat.max_eq_right]

-- The linter works correctly with `on_goal`.
/--
warning: Unused tactic linter: `skip` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True ∧ True := by
  constructor
  on_goal 1 => skip; trivial
  trivial

/--
@ +2:2...3
warning: Unused tactic linter: `.` can be removed.
In case `.` follows `<;>`, you might have to use `all_goals` instead of `<;>`.
In case the goal wasn't closed, `.` may still be necessary.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs (positions := true) in
example : True := by
  . trivial

-- Terminal focus dots are allowed.
example : 1 = 1 ∧ 1 = 1 ∧ 1 = 1 := by
  constructor
  · rfl
  · constructor
    · rfl;
    · rfl;

-- But terminal `focus` or `{ }` aren't.
/--
warning: Unused tactic linter: the `{}` brackets can be removed or replaced with `()` brackets.
In case the goal wasn't closed, the brackets may still be necessary.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : 1 = 1 ∧ 1 = 1 := by
  constructor
  { rfl }
  { rfl }

-- But terminal `focus` or `{ }` aren't.
/--
warning: Unused tactic linter: `focus` can be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : 1 = 1 ∧ 1 = 1 := by
  constructor
  focus rfl
  focus rfl

/--
warning: Unused tactic linter: `·` can be removed.
In case `·` follows `<;>`, you might have to use `all_goals` instead of `<;>`.
In case the goal wasn't closed, `·` may still be necessary.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True ∧ True := by
  constructor
  all_goals
  · simp

/--
warning: Unused tactic linter: `·` can be removed.
In case `·` follows `<;>`, you might have to use `all_goals` instead of `<;>`.
In case the goal wasn't closed, `·` may still be necessary.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True ∧ True := by
  constructor <;>
    · simp

-- A focus dot that causes an error should be allowed, but unfortunately we cannot detect this.
/--
warning: Unused tactic linter: `·` can be removed.
In case `·` follows `<;>`, you might have to use `all_goals` instead of `<;>`.
In case the goal wasn't closed, `·` may still be necessary.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example (h : False = True) : False = True := by
  try · simp
  exact h

-- A focus dot that looks terminal but isn't is allowed
example : True ∧ True := by
  constructor
  (· simp)
  simp

-- A terminal focus dot is allowed when it actually focuses.
example (p : Nat → Prop) (h0 : p 0) : ∃ n, p n := by
  constructor
  · apply h0

-- The linter works correctly with `first`
/--
warning: Unused tactic linter: `rfl` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True := by
  first | rfl | simp

-- The linter works correctly with `try`
/--
warning: Unused tactic linter: `rfl` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True := by
  try rfl
  simp

-- `<;>` leaving 0 goals
/--
warning: Unused tactic linter: `<;>` can be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
---
warning: Unused tactic linter: `simp` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True ∧ True := by simp <;> simp

-- `<;>` leaving 1 goal
/--
@ +1:45...48
warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs (positions := true) in
example : True ∧ True := by show True ∧ True <;> simp

-- `<;>` leaving 2 goals
example : True ∧ True := by constructor <;> simp

-- `<;>` leaving 1 and 2 goals in the two different branches.
example : True ∧ True ∧ True := by
  constructor
  all_goals (try apply And.intro) <;> simp

-- `conv` mode `<;>` leaving 0 goals
/--
warning: Unused tactic linter: `<;>` can be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
---
warning: Unused tactic linter: `simp` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True ∧ True := by
  conv => rfl <;> simp
  simp

-- `conv` mode `<;>`  leaving 1 goal
/--
@ +2:15...18
warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs (positions := true) in
example : True ∧ True := by
  conv => skip <;> simp
  simp

-- `conv` mode `<;>` leaving 2 goals
example : 1 = 1 ∧ 1 = 1 := by
  conv => congr <;> simp
  exact ⟨trivial, trivial⟩

/--
@ +2:2...11
warning: Unused tactic linter: `all_goals` can be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs (positions := true) in
example : True := by
  all_goals simp

/--
@ +2:2...5
warning: Unused tactic linter: `try` can be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs (positions := true) in
example : True := by
  try simp

/--
@ +2:2...11
warning: Unused tactic linter: `any_goals` can be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs (positions := true) in
example : True := by
  any_goals simp

example : True ∧ True := by
  constructor
  all_goals simp

/--
@ +3:2...11
warning: Unused tactic linter: `any_goals` can be replaced with `all_goals`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs (positions := true) in
example : True ∧ True := by
  constructor
  any_goals simp

/--
warning: Unused tactic linter: there are no goals left for `all_goals simp`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True ∧ True ∧ True := by
  constructor
  all_goals
    try exact trivial
    all_goals simp

example : True ∧ True ∧ True := by
  constructor <;> ((try apply And.intro); all_goals simp)

/--
warning: Unused tactic linter: `try` can be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
---
warning: Unused tactic linter: `any_goals` can be replaced with `all_goals`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
---
warning: Unused tactic linter: `any_goals` can be replaced with `on_goal 1 =>`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True ∧ (1 : Rat) + 1 = 2 := by
  try constructor
  any_goals have := trivial
  any_goals trivial
  grind

/--
warning: Unused tactic linter: `rfl` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True ∧ True := by
  constructor
  try all_goals rfl
  all_goals trivial

-- TODO: this warning message is weird because `any_goals` behaves weirdly when throwing an error.
/--
warning: Unused tactic linter: `any_goals` can be replaced with `on_goal 1 =>`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True ∧ True := by
  constructor
  try
    any_goals rfl
  all_goals trivial

-- Lint subtactics in `t <;> [t1, ...]`, ignore padding `skip`s
/--
warning: Unused tactic linter: `all_goals` can be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True ∧ True := by
  constructor <;> [skip; all_goals trivial]
  trivial

-- The linter is not affected by `set option ... in`
/--
warning: Unused tactic linter: `change 1 = 1` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
set_option maxHeartbeats 1000 in
example : 1 = 1 := by
  change 1 = 1
  rfl

section allowing_more_unused_tactics

/-- info: The `Lean.SyntaxNodeKind` is `Lean.Parser.Tactic.refine`. -/
#guard_msgs in
#show_kind refine _

/-- info: The `Lean.SyntaxNodeKind` is `Lean.Parser.Tactic.skip`. -/
#guard_msgs in
#show_kind skip

/--
error: Unknown constant `skip`
The command `#show_kind skip` may help to find the correct `SyntaxNodeKind`.
-/
#guard_msgs in
allow_unused_tactic rfl skip

--  test that allowing more unused tactics has the desired effect of silencing the linter
allow_unused_tactic Lean.Parser.Tactic.done Lean.Parser.Tactic.skip

#guard_msgs in
example : True := by
  skip
  constructor
  done

end allowing_more_unused_tactics

section ignore_tactic_kind

syntax (name := doEmitWarningStx) "doEmitWarning" tactic : command
macro_rules
  | `(command| doEmitWarning $tac) => `(command| example : True := by $tac ; constructor)

syntax (name := doNotEmitWarningStx) "doNotEmitWarning" tactic : command
macro_rules
  | `(command| doNotEmitWarning $tac) => `(command| example : True := by $tac ; constructor)

-- `#eval` instead of `initialize` so that the effect can be tested in this file
#eval Mathlib.Linter.UnusedTactic.addIgnoreTacticKind ``doNotEmitWarningStx

/--
warning: Unused tactic linter: `congr` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in doEmitWarning congr

#guard_msgs in doNotEmitWarning congr

end ignore_tactic_kind
