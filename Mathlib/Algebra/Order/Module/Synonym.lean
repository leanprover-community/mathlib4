/-
Copyright (c) 2021 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Synonym

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Action instances for `OrderDual`

This PR transfers group action with zero instances from a type `α` to `αᵒᵈ` and `Lex α`. Note that
the `SMul` instances are already defined in `Mathlib/Algebra/Order/Group/Synonym.lean`.

## See also

* `Mathlib/Algebra/Order/Group/Action/Synonym.lean`
* `Mathlib/Algebra/Order/GroupWithZero/Action/Synonym.lean`
-/

public section

variable {α β : Type*}

namespace OrderDual

instance [Semiring α] [AddCommMonoid β] [Module α β] : Module αᵒᵈ β where
  add_smul _ _ _ := by rw [← ofDual_smul', ofDual_add, add_smul]; rfl
  zero_smul := zero_smul _

instance [Semiring α] [AddCommMonoid β] [Module α β] : Module α βᵒᵈ where
  add_smul _ _ _ := by rw [← toDual_smul, add_smul]; rfl
  zero_smul := zero_smul _

end OrderDual

namespace Lex

instance instModule [Semiring α] [AddCommMonoid β] [Module α β] : Module (Lex α) β :=
  ‹Module α β›

instance instModule' [Semiring α] [AddCommMonoid β] [Module α β] : Module α (Lex β) :=
  ‹Module α β›

end Lex
