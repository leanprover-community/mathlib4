module

public import Mathlib.Tactic.Linter.OfClassNop
public import Mathlib.Algebra.Ring.Hom.Defs

import Mathlib.Algebra.Ring.Equiv

public section

variable {α β : Type*} [NonAssocSemiring α] [NonAssocSemiring β]

abbrev MyHom := α →+* β

/-! Should warn -/

/--
warning: `↑f` is redundant: its argument already has type
  α →+* β
Use `f` directly.

Note: This linter can be disabled with `set_option linter.ringHomOfClass false`
-/
#guard_msgs in
example (f : α →+* β) : α →+* β := RingHomClass.toRingHom f

-- Uncomment once this is called RingHom.ofClass:
-- test that dot notation is supported.
-- #guard_msgs in
-- example (f : α →+* β) : α →+* β := .ofClass f

/--
warning: `↑f` is redundant: its argument already has type
  α →+* β
Use `f` directly.

Note: This linter can be disabled with `set_option linter.ringHomOfClass false`
-/
#guard_msgs in
example (f : α →+* β) : α →+* β := (RingHomClass.toRingHom f : α →+* β)

/--
warning: `↑f` is redundant: its argument already has type
  MyHom
Use `f` directly.

Note: This linter can be disabled with `set_option linter.ringHomOfClass false`
-/
#guard_msgs in
example (f : MyHom (α := α) (β := β)) : α →+* β := RingHomClass.toRingHom f

/--
error: Type mismatch
  (↑↑↑↑f).toFun
has type
  α → β
but is expected to have type
  α →+* β
-/
#guard_msgs in
example (f : α →+* β) : α →+* β := (RingHomClass.toRingHom (RingHomClass.toRingHom f)).toFun

/--
warning: `↑f` is redundant: its argument already has type
  α →+* β
Use `f` directly.

Note: This linter can be disabled with `set_option linter.ringHomOfClass false`
-/
#guard_msgs in
example : (α →+* β) → (α →+* β) := fun f => RingHomClass.toRingHom f

/--
warning: `↑f` is redundant: its argument already has type
  α →+* β
Use `f` directly.

Note: This linter can be disabled with `set_option linter.ringHomOfClass false`
---
warning: `↑f` is redundant: its argument already has type
  α →+* β
Use `f` directly.

Note: This linter can be disabled with `set_option linter.ringHomOfClass false`
-/
#guard_msgs in
theorem foo (f : α →+* β) (n : Nat) : (RingHomClass.toRingHom f).toFun n = f.toFun n := by
  show (RingHomClass.toRingHom f).toFun n = _
  rfl

/-! Should not warn -/

example (e : α ≃+* β) : α →+* β := RingHomClass.toRingHom e
example : (α ≃+* β) → (α →+* β) := RingHomClass.toRingHom
example (f : α →+* β) : α →+* β := f

set_option linter.ringHomOfClass false in
example (f : α →+* β) : α →+* β := RingHomClass.toRingHom f
