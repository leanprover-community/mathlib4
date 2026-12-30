module

import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.DocPrime
import Mathlib.Tactic.Linter.UnnecessarySetOptionIn

/-! Tests for the `unnecessarySetOptionIn` linter. -/

set_option autoImplicit false
set_option linter.unnecessarySetOptionIn true

/-! ## Options that affect elaboration -/

/-- warning: `set_option autoImplicit true in` is unnecessary: the result is the same without it. -/
#guard_msgs (substring := true) in
set_option autoImplicit true in
theorem unneeded : True := trivial

/-- warning: `set_option autoImplicit true in` is unnecessary: the result is the same without it. -/
#guard_msgs (substring := true) in
set_option autoImplicit true in
lemma unneededLemma : True := trivial

/-- warning: `set_option autoImplicit true in` is unnecessary: the result is the same without it. -/
#guard_msgs (substring := true) in
set_option autoImplicit true in
instance : Inhabited Nat := ⟨0⟩

/-- warning: `set_option autoImplicit true in` is unnecessary: the result is the same without it. -/
#guard_msgs (substring := true) in
open Nat in
set_option autoImplicit true in
example : True := trivial

/--
warning: `set_option backward.isDefEq.respectTransparency false in` is unnecessary: the result is
the same without it.
-/
#guard_msgs (substring := true, whitespace := lax) in
set_option backward.isDefEq.respectTransparency false in
theorem unneededBackward (a b : Nat) : a + b = b + a := Nat.add_comm a b

-- Without the option, there is an error.
#guard_msgs in
set_option autoImplicit true in
theorem needed (x : α) : x = x := rfl

-- Without the option, there is no error, but there is one more declaration.
#guard_msgs in
set_option genSizeOfSpec false in
structure NoSizeOfSpec where
  n : Nat

-- Without the option, these are not exported, so that public declarations cannot use them.
#guard_msgs in
set_option backward.privateInPublic true in
private theorem exportedTheorem : True := trivial

#guard_msgs in
set_option backward.privateInPublic true in
private def exportedDef : Nat := 0

/-! ## Options that affect warnings -/

@[deprecated "for testing" (since := "2026-12-30")]
theorem old : True := trivial

-- This warning is emitted during elaboration.
#guard_msgs in
set_option linter.deprecated false in
theorem usesOld : True := old

-- This warning is emitted by a linter that runs after elaboration.
#guard_msgs in
set_option linter.unusedVariables false in
theorem unusedVariable (n : Nat) : True := trivial

/--
warning: `set_option linter.unusedVariables false in` is unnecessary: the linter reports nothing
on this command.
-/
#guard_msgs (substring := true, whitespace := lax) in
set_option linter.unusedVariables false in
theorem usedVariable (n : Nat) : n = n := rfl

-- The `docPrime` linter is off by default, but it would have something to say here...
#guard_msgs in
set_option linter.docPrime false in
theorem primed' : True := trivial

-- ... and not here.
/--
warning: `set_option linter.docPrime false in` is unnecessary: the linter reports nothing
on this command.
-/
#guard_msgs (substring := true, whitespace := lax) in
set_option linter.docPrime false in
theorem notPrimed : True := trivial

/-! ## Several options -/

-- Only the first option is unnecessary. This test checks the whole output, to make sure that there
-- is a single warning.
/--
warning: `set_option autoImplicit true in` is unnecessary: the result is the same without it.

Hint: Remove it.
  [apply] (delete)

Note: This linter can be disabled with `set_option linter.unnecessarySetOptionIn false`
-/
#guard_msgs in
set_option autoImplicit true in
set_option linter.unusedVariables false in
theorem oneOfTwo (n : Nat) : True := trivial

/-! ## Options that are not tested -/

#guard_msgs in
set_option maxHeartbeats 300000 in
theorem heartbeats : True := trivial

/-- warning: `set_option maxHeartbeats 300000 in` is unnecessary -/
#guard_msgs (substring := true) in
set_option linter.unnecessarySetOptionIn.heartbeats true in
set_option maxHeartbeats 300000 in
theorem testedHeartbeats : True := trivial

#guard_msgs in
set_option pp.all true in
theorem onlyOutput : True := trivial

#guard_msgs in
set_option autoImplicit true in -- a comment
theorem commentAfter : True := trivial

#guard_msgs in
-- a comment
set_option autoImplicit true in
theorem commentBefore : True := trivial

#guard_msgs in
set_option linter.unnecessarySetOptionIn false in
set_option autoImplicit true in
theorem silenced : True := trivial
