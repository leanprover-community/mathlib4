module

public import Mathlib.Init

set_option doc.verso true
set_option doc.verso.suggestions false

/-! This file declares some `@[going_private]` declarations, and tests their use in the declaring
module. -/

public section

namespace GoingPrivateTest

@[going_private (since := "2026-12-31")]
theorem foo (n : Nat) : n + 0 = n := rfl

@[going_private "use `Nat.add_zero` instead" (since := "2026-12-31")]
theorem bar (n : Nat) : n + 0 = n := rfl

#guard_msgs in
@[going_private (since := "2026-12-31")]
opaque anOpaque : Nat

/-! There are no warnings in the private scope. -/

#guard_msgs in
theorem inProof : 3 + 0 = 3 := foo 3

#guard_msgs in
theorem inTacticProof : 3 + 0 = 3 := by rw [foo]

#guard_msgs in
def inBody : {n : Nat // n + 0 = n} := ⟨3, foo 3⟩

#guard_msgs in
private def inPrivate : {n : Nat // (⟨n, foo n⟩ : {n : Nat // n + 0 = n}) = ⟨3, rfl⟩} := ⟨3, rfl⟩

/-! A proof by tactics is elaborated in the private scope, even in an exposed definition. -/

#guard_msgs in
@[expose] def inExposedProof : {n : Nat // n + 0 = n} := ⟨3, by exact foo 3⟩

#guard_msgs in
@[expose] def inExposedProof' (p : Prop) (h : 3 + 0 = 3 → p) : PLift p := ⟨by exact h (foo 3)⟩

/-! There are warnings in the public scope. -/

/--
@ +1:56...59
warning: `foo` is going to be made private (announced on 2026-12-31), and will not be accessible here

Note: This linter can be disabled with `set_option linter.goingPrivate false`
-/
#guard_msgs (positions := true) in
@[expose] def inExposed : {n : Nat // n + 0 = n} := ⟨3, foo 3⟩

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
/-- The rest of a command with a docstring is linted. -/
@[expose] def documented : {n : Nat // n + 0 = n} := ⟨3, foo 3⟩

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] def besidesTacticProof : {n : Nat // n + 0 = n} × PLift (3 = 3) := (⟨3, foo 3⟩, ⟨by rfl⟩)

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] def inExposedTactic : {n : Nat // n + 0 = n} := by exact ⟨3, foo 3⟩

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
theorem inStatement : (⟨3, foo 3⟩ : {n : Nat // n + 0 = n}).1 = 3 := rfl

#guard_msgs in
set_option linter.goingPrivate false in
theorem inStatement' : (⟨3, foo 3⟩ : {n : Nat // n + 0 = n}).1 = 3 := rfl

#guard_msgs in
open Nat in
set_option linter.goingPrivate false in
@[expose] def inExposed' : {n : Nat // n + 0 = n} := ⟨3, foo 3⟩

#guard_msgs in
@[expose] def inExposed'' : {n : Nat // n + 0 = n} :=
  set_option linter.goingPrivate false in ⟨3, foo 3⟩

/-! A docstring is elaborated in the private scope, even for an exposed definition. -/

#guard_msgs in
/-- See {name}`foo` and {lean}`foo 3`. -/
@[expose] def docstring₁ : Nat := 3

#guard_msgs in
/-- See {name}`foo`. -/
structure Docstring₂ where

/-! A tagged declaration can be used in the statement of another tagged or deprecated one. -/

@[going_private (since := "2026-12-31")]
def two : Nat := 2

#guard_msgs in
@[going_private (since := "2026-12-31")]
theorem two_eq : two = 1 + 1 := by rw [two]

#guard_msgs in
@[deprecated "no replacement" (since := "2026-12-31")]
theorem two_eq' : two = 1 + 1 := two_eq

/-! Dot notation. -/

structure Str where
  n : Nat

@[going_private (since := "2026-12-31")]
def Str.double (s : Str) : Nat := s.n + s.n

@[going_private (since := "2026-12-31")]
def Str.one : Str := ⟨1⟩

@[going_private (since := "2026-12-31")]
theorem Str.conj (s : Str) : s.n = s.n ∧ True := ⟨rfl, trivial⟩

#guard_msgs in
def double (s : Str) : Nat := (s).double

/-- warning: `Str.double` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] def double' (s : Str) : Nat := (s).double

@[going_private (since := "2026-12-31")]
def Str.next (s : Str) : Str := ⟨s.n + 1⟩

/--
@ +1:41...45
warning: `Str.next` is going to be made private (announced on 2026-12-31), and will not be accessible here

Note: This linter can be disabled with `set_option linter.goingPrivate false`
---
@ +1:46...50
warning: `Str.next` is going to be made private (announced on 2026-12-31), and will not be accessible here

Note: This linter can be disabled with `set_option linter.goingPrivate false`
-/
#guard_msgs (positions := true) in
@[expose] def next₂ (s : Str) : Str := s.next.next

/-- warning: `Str.one` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] def one : Str := .one

/-! The variables of a `variable` command are elaborated in the public scope for every later
declaration in a `public section`, but there is only one warning. -/

@[going_private (since := "2026-12-31")]
def Ty : Type := Nat

section

/-- warning: `Ty` is going to be made private -/
#guard_msgs (substring := true) in
variable (x : Ty)

#guard_msgs in
theorem afterVariable (h : x = x) : x = x := have _ := foo 3; h

end

/-! A public theorem can be an alias of a private one, unless it is deprecated in favor of it. This
is not possible for definitions. -/

@[going_private (since := "2026-12-31")]
theorem fooIff (n : Nat) : n + 0 = n ↔ True := by simp

#guard_msgs in
alias alias₁ := foo

#guard_msgs in
alias ⟨alias₂, alias₃⟩ := fooIff

/-- warning: `two` is going to be made private -/
#guard_msgs (substring := true) in
alias alias₄ := two

#guard_msgs in
private alias alias₅ := two

#guard_msgs in
@[going_private (since := "2026-12-31")] alias alias₆ := two

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
@[deprecated (since := "2026-12-31")] alias alias₇ := foo

#guard_msgs in
@[deprecated Nat.add_zero (since := "2026-12-31")] alias alias₈ := foo

/-! The replacement for a deprecated declaration has to be accessible. -/

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
@[deprecated foo (since := "2026-12-31")]
theorem deprecated₁ (n : Nat) : n + 0 = n := foo n

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
@[deprecated foo (since := "2026-12-31")] alias deprecated₃ := Nat.add_zero

#guard_msgs in
@[deprecated foo (since := "2026-12-31")]
private theorem deprecated₂ (n : Nat) : n + 0 = n := foo n

/-! A `where finally` block is only elaborated in the private scope if all goals are propositions. -/

#guard_msgs in
@[expose] def finally₁ (h : 3 + 0 = 3 → Nat) : Nat := h ?_
where finally exact foo 3

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] def finally₂ (h : 3 + 0 = 3 → Nat → Nat) : Nat := h ?_ ?_
where finally
  · exact foo 3
  · exact 3

#guard_msgs in
@[expose] def decreasing (n : Nat) : Nat := if n = 0 then 0 else decreasing (n - 1)
decreasing_by have := foo 3; omega

/-! An omitted proof is filled in by a tactic, but this does not affect the rest of the term. -/

structure AutoParam where
  n : Nat
  h : n = n := by rfl

/-- warning: `two` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] def autoParam₁ : AutoParam where
  n := two

@[going_private (since := "2026-12-31")]
def withAutoParam (n : Nat) (_ : n = n := by rfl) : Nat := n

/-- warning: `withAutoParam` is going to be made private -/
#guard_msgs (substring := true) in
theorem autoParam₂ (h : withAutoParam 3 = 3) : withAutoParam 3 = 3 := h

local macro "byExact " t:term : term => `(by exact $t)

#guard_msgs in
@[expose] def byMacro : {n : Nat // n + 0 = n} := ⟨3, byExact foo 3⟩

/-! There is a warning if the same syntax is used in the private and in the public scope. -/

local macro "both " t:term : command => `(
  private def private₁ : Nat := $t
  @[expose] def public₁ : Nat := $t)

/-- warning: `two` is going to be made private -/
#guard_msgs (substring := true) in
both two

/-! There is no warning for the result of a macro. -/

local macro "myTwo" : term => `(two)

#guard_msgs in
@[expose] def fromMacro (two : Nat) : Nat := two + myTwo

/-! Automatically generated lemmas. -/

@[expose, going_private (since := "2026-12-31")]
def three : Nat := 3

#guard_msgs in
theorem equation₁ : ∃ n, n = 3 := ⟨_, three.eq_1⟩

/-- warning: `three` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] def equation₂ : PLift (∃ n, n = 3) := ⟨_, three.eq_1⟩

/-! Other declarations in the namespace of a tagged one are not affected. -/

theorem foo.other : 3 + 0 = 3 := rfl

#guard_msgs in
@[expose] def inNamespace : {n : Nat // n + 0 = n} := ⟨3, foo.other⟩

/-! Invalid uses of the attribute. -/

/-- error: Invalid `[going_private]` attribute: `baz` is already private -/
#guard_msgs in
@[going_private (since := "2026-12-31")]
private theorem baz : True := trivial

/-- error: Invalid attribute scope: Attribute `[going_private]` must be global, not `local` -/
#guard_msgs in
attribute [local going_private (since := "2026-12-31")] inProof

/--
error: Cannot add attribute `[going_private]` to declaration `Nat.add_comm` because it is in an imported module
-/
#guard_msgs in
attribute [going_private (since := "2026-12-31")] Nat.add_comm

/--
error: Invalid `[going_private]` attribute: `S` is neither a theorem nor a definition
-/
#guard_msgs in
@[going_private (since := "2026-12-31")]
structure S where

end GoingPrivateTest

end

/-! Outside of a `public section`, declarations are private by default. -/

open GoingPrivateTest

#guard_msgs in
@[deprecated (since := "2026-12-31")] alias alias₉ := foo

#guard_msgs in
@[expose] public def privateSection₁ : {n : Nat // n + 0 = n} := ⟨3, by exact foo 3⟩

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] public def privateSection₂ : {n : Nat // n + 0 = n} := ⟨3, foo 3⟩

#guard_msgs in
variable (x : Ty)
