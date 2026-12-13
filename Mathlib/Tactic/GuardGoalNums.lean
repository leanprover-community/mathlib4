/-
Copyright (c) 2022 Robert Y. Lewis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Y. Lewis
-/
module

public meta import Lean.Elab.Tactic.Basic

import Mathlib.Init
public import Mathlib.Init

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The `guard_goal_nums` tactic

A tactic stub file for the `guard_goal_nums` tactic.
-/

public meta section

open Lean Meta Elab Tactic

/-- `guard_goal_nums n` succeeds if there are exactly `n` goals and fails otherwise. -/
elab (name := guardGoalNums) "guard_goal_nums " n:num : tactic => do
  let numGoals := (← getGoals).length
  guard (numGoals = n.getNat) <|>
    throwError "expected {n.getNat} goals but found {numGoals}"
