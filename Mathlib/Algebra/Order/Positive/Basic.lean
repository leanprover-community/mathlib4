/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Positive.Defs
public import Mathlib.Logic.Function.Defs
public import Mathlib.Tactic.Ext

/-!
# Basic lemmas about the type of positive elements
-/

public section

variable {α : Type*}

namespace Positive

attribute [ext (iff := false)] Positive.ext

lemma val_injective [Zero α] [LT α] : Function.Injective (val : Positive α → α) :=
  fun _ _ ↦ Positive.ext

end Positive
