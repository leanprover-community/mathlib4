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

/-! ## Options that change something, but may not be needed

Without `tryHarder`, the linter does not flag them: see `NoSizeOfSpec`, `exportedTheorem` and
`exportedDef` above. -/

section TryHarder

-- These options have an effect only later, on the equation lemmas...
/-- warning: `backward.eqns.nonrecursive` has been deprecated -/
#guard_msgs in
set_option backward.eqns.nonrecursive false in
def oneEquation : Nat → Nat
  | 0 => 1
  | _ + 1 => 2

def patternF (n : Nat) : Nat := n
def patternG (n : Nat) : Nat := n

-- ... on `grind`...
#guard_msgs in
set_option backward.grind.inferPattern true in
@[grind .] theorem oldPattern (n : Nat) : patternF (patternG n) = n := rfl

inductive Three where
  | a | b | c

-- This is a separate type, since otherwise `threeCases'` would reuse the definition for `match`.
inductive Three' where
  | a | b | c

-- ... and on an auxiliary definition.
#guard_msgs in
set_option backward.match.sparseCases false in
def threeCases : Three → Nat
  | .a => 1
  | _ => 0

set_option linter.unnecessarySetOptionIn.tryHarder true

/--
warning: `set_option genSizeOfSpec false in` may be unnecessary, but it changes something. Without
it, there are no errors or new warnings on this command, but
* there is also `NoSizeOfSpec'.mk.sizeOf_spec`

Hint: If nothing relies on this, then remove it.
  [apply] (delete)

Note: This linter can be disabled with
`set_option linter.unnecessarySetOptionIn.tryHarder false`
-/
#guard_msgs (whitespace := lax) in
set_option genSizeOfSpec false in
structure NoSizeOfSpec' where
  n : Nat

/-- * `exportedTheorem'` is not visible in other modules -/
#guard_msgs (substring := true) in
set_option backward.privateInPublic true in
private theorem exportedTheorem' : True := trivial

/-- * the equation lemmas of `oneEquation'` are different -/
#guard_msgs (substring := true) in
set_option backward.eqns.nonrecursive false in
def oneEquation' : Nat → Nat
  | 0 => 1
  | _ + 1 => 2

/-- * the data in `Lean.Meta.Grind.grindExt` is different -/
#guard_msgs (substring := true) in
set_option backward.grind.inferPattern true in
@[grind .] theorem oldPattern' (n : Nat) : patternF (patternG n) = n := rfl

/-- * the value of `threeCases'.match_1` is different -/
#guard_msgs (substring := true) in
set_option backward.match.sparseCases false in
def threeCases' : Three' → Nat
  | .a => 1
  | _ => 0

-- An option that does nothing still gets the other message, and an option that is needed gets none.
/-- warning: `set_option autoImplicit true in` is unnecessary: the result is the same without it. -/
#guard_msgs (substring := true) in
set_option autoImplicit true in
theorem unneeded' : True := trivial

#guard_msgs in
set_option autoImplicit true in
theorem needed' (x : α) : x = x := rfl

-- The two options are independent.
#guard_msgs in
set_option linter.unnecessarySetOptionIn false in
set_option autoImplicit true in
theorem onlyTryHarder : True := trivial

end TryHarder

-- Lean stores this option with the definition, for later use. This alone is not a difference.
/--
warning: `set_option backward.isDefEq.respectTransparency false in` is unnecessary: the result is
the same without it.
-/
#guard_msgs (substring := true, whitespace := lax) in
set_option backward.isDefEq.respectTransparency false in
def unneededBackwardDef (n : Nat) : Nat := n + 1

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
