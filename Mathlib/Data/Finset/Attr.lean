/-
Copyright (c) 2024 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public meta import Aesop.Frontend

meta import Aesop.Frontend.Basic
import Mathlib.Init

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Aesop rule set for finsets

This file defines `finsetNonempty`, an aesop rule set to prove that a given finset is nonempty.
-/

-- `finsetNonempty` rules try to prove that a given finset is nonempty,
-- for use in positivity extensions.
-- The rule set is not enabled by default, so it does not slow down plain `aesop` calls.
declare_aesop_rule_sets [finsetNonempty] (default := false)
