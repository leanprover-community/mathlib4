/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/
module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Group.WithOne.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Fintype instances for `WithZero α` and `WithOne α`
-/

public section

variable {α : Type*}

@[to_additive]
instance [Fintype α] : Fintype (WithOne α) := .ofEquiv _ (WithOne.toOption α).symm

@[to_additive]
instance [Finite α] : Finite (WithOne α) :=
  have := Fintype.ofFinite α
  Finite.of_fintype _
