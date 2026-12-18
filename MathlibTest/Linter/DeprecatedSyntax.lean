module

public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.Linter.DeprecatedSyntaxLinter

set_option doc.verso true
set_option doc.verso.suggestions false

set_option trustEvalAsAxioms true

-- TODO: clean up this test when fully deprecating all of the primed tactics (https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/Fully.20deprecating.20.60refine.27.60.2C.20.60induction.27.60.20and.20.60cases.27.60/near/645128746)

set_option linter.style.refine true
/--
warning: syntax 'Lean.Parser.Tactic.refine'' has been deprecated: use `refine` instead, writing `?_` for the holes that should become new goals

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
---
warning: syntax 'Lean.Parser.Tactic.refine'' has been deprecated: use `refine` instead, writing `?_` for the holes that should become new goals

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
---
warning: The `refine'` tactic is discouraged: please strongly consider using `refine` or `apply` instead.

Note: This linter can be disabled with `set_option linter.style.refine false`
---
warning: The `refine'` tactic is discouraged: please strongly consider using `refine` or `apply` instead.

Note: This linter can be disabled with `set_option linter.style.refine false`
-/
#guard_msgs in
example : True := by
  refine' (by refine' .intro)

set_option linter.style.refine false
-- This is quiet because `linter.style.refine` is now false
/--
warning: syntax 'Lean.Parser.Tactic.refine'' has been deprecated: use `refine` instead, writing `?_` for the holes that should become new goals

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
---
warning: syntax 'Lean.Parser.Tactic.refine'' has been deprecated: use `refine` instead, writing `?_` for the holes that should become new goals

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs in
example : True := by
  refine' (by refine' .intro)

set_option linter.style.refine false in
-- This is quiet because `linter.style.refine` is now false, even using `in`.
/--
warning: syntax 'Lean.Parser.Tactic.refine'' has been deprecated: use `refine` instead, writing `?_` for the holes that should become new goals

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
---
warning: syntax 'Lean.Parser.Tactic.refine'' has been deprecated: use `refine` instead, writing `?_` for the holes that should become new goals

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs in
example : True := by
  refine' (by refine' .intro)

set_option linter.style.cases true
/--
warning: The `cases'` tactic is discouraged: please strongly consider using `obtain`, `rcases` or `cases` instead.

Note: This linter can be disabled with `set_option linter.style.cases false`
---
warning: The `cases'` tactic is discouraged: please strongly consider using `obtain`, `rcases` or `cases` instead.

Note: This linter can be disabled with `set_option linter.style.cases false`
-/
#guard_msgs in
example (a : (True ∨ True) ∨ (True ∨ True)): True := by
  cases' a with b b <;> cases' b <;> trivial

set_option linter.style.cases false
-- This is quiet because `linter.style.cases` is now false
example (a : (True ∨ True) ∨ (True ∨ True)): True := by
  cases' a with b b <;> cases' b <;> trivial

set_option linter.style.induction true
/--
warning: The `induction'` tactic is discouraged: please strongly consider using `induction` instead.

Note: This linter can be disabled with `set_option linter.style.induction false`
-/
#guard_msgs in
example {n : Nat} : n < 2 ^ n := by
  induction' n with n ih
  · simp
  · grind

set_option linter.style.induction false
-- This is quiet because `linter.style.induction` is now false
example {n : Nat} : n < 2 ^ n := by
  induction' n with n ih
  · simp
  · grind

set_option linter.style.admit true
/--
warning: declaration uses `sorry`
---
warning: The `admit` tactic is discouraged: please strongly consider using the synonymous `sorry` instead.

Note: This linter can be disabled with `set_option linter.style.admit false`
-/
#guard_msgs in
example : False := by admit

/--
warning: declaration uses `sorry`
---
warning: The `admit` tactic is discouraged: please strongly consider using the synonymous `sorry` instead.

Note: This linter can be disabled with `set_option linter.style.admit false`
---
warning: The `admit` tactic is discouraged: please strongly consider using the synonymous `sorry` instead.

Note: This linter can be disabled with `set_option linter.style.admit false`
---
warning: The `admit` tactic is discouraged: please strongly consider using the synonymous `sorry` instead.

Note: This linter can be disabled with `set_option linter.style.admit false`
---
warning: The `admit` tactic is discouraged: please strongly consider using the synonymous `sorry` instead.

Note: This linter can be disabled with `set_option linter.style.admit false`
-/
#guard_msgs in
example : True ∧ True := by
  have : True := by
    admit
  let foo : Nat := by admit
  refine ⟨?_, ?_⟩
  · admit
  · admit

set_option linter.style.admit false
/--
warning: declaration uses `sorry`
-/
#guard_msgs in
example : False := by admit

set_option linter.style.native true

/--
warning: Using `native_decide` is not allowed in mathlib: because it trusts the entire Lean compiler (not just the Lean kernel), it could quite possibly be used to prove `False`.

Note: This linter can be disabled with `set_option linter.style.native false`
-/
#guard_msgs in
example : 1 + 1 = 2 := by native_decide

/--
warning: Using `+native` is not allowed in mathlib: because it trusts the entire Lean compiler (not just the Lean kernel), it could quite possibly be used to prove `False`.

Note: This linter can be disabled with `set_option linter.style.native false`
-/
#guard_msgs in
example : 1 + 1 = 2 := by decide +native
#guard_msgs in
example : 1 + 1 = 2 := by decide -native

/--
warning: Using `+native` is not allowed in mathlib: because it trusts the entire Lean compiler (not just the Lean kernel), it could quite possibly be used to prove `False`.

Note: This linter can be disabled with `set_option linter.style.native false`
-/
#guard_msgs in
theorem foo : 1 + 1 = 2 := by decide -native +native
-- We warn on `+native -native` even though this ends up using `-native`.
-- This is an implementation convenience.
/--
warning: Using `+native` is not allowed in mathlib: because it trusts the entire Lean compiler (not just the Lean kernel), it could quite possibly be used to prove `False`.

Note: This linter can be disabled with `set_option linter.style.native false`
-/
#guard_msgs in
example : 1 + 1 = 2 := by decide +native -native

/--
warning: Using `+native` is not allowed in mathlib: because it trusts the entire Lean compiler (not just the Lean kernel), it could quite possibly be used to prove `False`.

Note: This linter can be disabled with `set_option linter.style.native false`
-/
#guard_msgs in
example : 1 + 1 = 2 := by decide (native := true)
#guard_msgs in
example : 1 + 1 = 2 := by decide (native := false)

/--
warning: Using `+native` is not allowed in mathlib: because it trusts the entire Lean compiler (not just the Lean kernel), it could quite possibly be used to prove `False`.

Note: This linter can be disabled with `set_option linter.style.native false`
-/
#guard_msgs in
example : 1 + 1 = 2 := by decide (config := { native := true })
example : 1 + 1 = 2 := by decide (config := { native := false })
/--
warning: Using `+native` is not allowed in mathlib: because it trusts the entire Lean compiler (not just the Lean kernel), it could quite possibly be used to prove `False`.

Note: This linter can be disabled with `set_option linter.style.native false`
-/
#guard_msgs in
example : 1 + 1 = 2 := by decide (config := { native := true, kernel := false })

set_option linter.style.native false

set_option linter.style.includeStr true
/--
warning: Using `include_str` is not allowed in mathlib.

This is because the cache and Lake only track the Lean imports of any given module. If the module reads a file via `include_str` and that file is changed, `cache get` gives stale outputs for the module, and `lake build` fails to detect that the module should be rebuilt.

Hint: Define the content of the file as a string literal in a Lean file and use that constant instead.

Note: This linter can be disabled with `set_option linter.style.includeStr false`
-/
#guard_msgs in
example : String := include_str "DeprecatedSyntax.lean"

set_option linter.style.includeStr false in
-- This is quiet because `linter.style.includeStr` is false.
example : String := include_str "DeprecatedSyntax.lean"

set_option linter.style.maxHeartbeats true
-- The following tests intentionally exercise `set_option ... in section`.
set_option linter.style.inSection false
/--
warning: Please, add a comment explaining the need for modifying the maxHeartbeat limit, as in
set_option maxHeartbeats 10 in
-- reason for change
...

Note: This linter can be disabled with `set_option linter.style.maxHeartbeats false`
-/
#guard_msgs in
set_option maxHeartbeats 10 in
section

/--
warning: Please, add a comment explaining the need for modifying the maxHeartbeat limit, as in
set_option maxHeartbeats 10 in
-- reason for change
...

Note: This linter can be disabled with `set_option linter.style.maxHeartbeats false`
-/
#guard_msgs in
set_option maxHeartbeats 10 in
set_option maxHeartbeats 10 in
section

/--
warning: Please, add a comment explaining the need for modifying the maxHeartbeat limit, as in
set_option synthInstance.maxHeartbeats 10 in
-- reason for change
...

Note: This linter can be disabled with `set_option linter.style.maxHeartbeats false`
-/
#guard_msgs in
set_option synthInstance.maxHeartbeats 10 in
section

/--
warning: Please, add a comment explaining the need for modifying the maxHeartbeat limit, as in
set_option maxHeartbeats 10 in
-- reason for change
...

Note: This linter can be disabled with `set_option linter.style.maxHeartbeats false`
-/
#guard_msgs in
set_option maxHeartbeats 10 in
set_option synthInstance.maxHeartbeats 10 in
/- The comment here is not enough to silence the linter:
the *first* `maxHeartbeats` option should have a comment. -/
section

#guard_msgs in
set_option maxHeartbeats 10 in
/- The comment here is enough to silence the linter:
the *first* `maxHeartbeats` has a comment, to remaining ones are free to be commentless. -/
set_option synthInstance.maxHeartbeats 10 in
section

#guard_msgs in
set_option maxHeartbeats 10 in
-- no reason, but has a comment
section

/--
warning: Please, add a comment explaining the need for modifying the maxHeartbeat limit, as in
set_option maxHeartbeats 10 in
-- reason for change
...

Note: This linter can be disabled with `set_option linter.style.maxHeartbeats false`
-/
#guard_msgs in
set_option maxHeartbeats 10 in
/-- Doc-strings for the following command do not silence the linter. -/
example : True := trivial
