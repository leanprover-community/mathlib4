/-
Copyright (c) 2025 Jovan Gerbscheid. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jovan Gerbscheid
-/
module

public meta import Batteries.Tactic.PermuteGoals
public import Mathlib.Tactic.Push

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The `by_cases!` tactic

The `by_cases!` tactic is a variant of the `by_cases` tactic that also calls `push Not`
on the generated hypothesis that is a negation.
-/

public meta section

namespace Mathlib.Tactic.ByCases
open Lean.Parser.Tactic

/--
`by_cases! h : p` runs the `by_cases h : p` tactic, followed by
`push Not at h` in the second subgoal. For example,
* `by_cases! h : a < b` creates one goal with hypothesis `h : a < b` and
  another with `h : b ≤ a`.
* `by_cases! h : a ≠ b` creates one goal with hypothesis `h : a ≠ b` and
  another with `h : a = b`.
-/
syntax (name := byCases!) "by_cases! " optConfig (atomic(ident " : "))? term : tactic

local elab "try_push_not_at" cfg:optConfig ppSpace h:ident : tactic => do
  Push.push (← Push.elabPushConfig cfg) none (.const ``Not) (.targets #[h] false)
    (ifUnchanged := .silent)

macro_rules
  | `(tactic| by_cases! $cfg:optConfig $e) => `(tactic| by_cases! $cfg h : $e)
  | `(tactic| by_cases! $cfg:optConfig $h : $e) =>
    `(tactic| by_cases $h : $e; on_goal 2 => try_push_not_at $cfg $h:ident)

end Mathlib.Tactic.ByCases
