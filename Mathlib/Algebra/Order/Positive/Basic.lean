/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public meta import Lean.PrettyPrinter.Delaborator.Builtins
public import Mathlib.Algebra.Order.Positive.Defs
public import Mathlib.Logic.Function.Defs
public import Mathlib.Tactic.Ext

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Basic lemmas about the type of positive elements
-/

public section

variable {α : Type*}

namespace Positive

open Lean.PrettyPrinter.Delaborator in
/-- This prevents `mk x hx` being printed as `{ val := x, val_pos := hx }`
by `delabStructureInstance`. -/
@[app_delab mk] meta def delabMk : Delab := delabApp

attribute [ext (iff := false)] Positive.ext

lemma val_injective [Zero α] [LT α] : Function.Injective (val : Positive α → α) :=
  fun _ _ ↦ Positive.ext

end Positive
