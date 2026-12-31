module

public import MathlibTest.Linter.GoingPrivate.Source

set_option doc.verso true
set_option doc.verso.suggestions false

/-! This file tests that `@[going_private]` declarations cause warnings in other modules. -/

public section

open GoingPrivateTest

/--
@ +1:26...29
warning: `foo` is going to be made private (announced on 2026-12-31), and will not be accessible here

Note: This linter can be disabled with `set_option linter.goingPrivate false`
-/
#guard_msgs (positions := true) in
theorem t₁ : 3 + 0 = 3 := foo 3

/--
warning: `bar` is going to be made private (announced on 2026-12-31), and will not be accessible here: use `Nat.add_zero` instead

Note: This linter can be disabled with `set_option linter.goingPrivate false`
-/
#guard_msgs in
theorem t₂ : 3 + 0 = 3 := by simp only [bar]

#guard_msgs in
@[deprecated "no replacement" (since := "2026-12-31")]
theorem t₃ : 3 + 0 = 3 := foo 3

/-! Dot notation. -/

/-- warning: `Str.double` is going to be made private -/
#guard_msgs (substring := true) in
example (s : Str) : Nat := s.double

/-- warning: `Str.double` is going to be made private -/
#guard_msgs (substring := true) in
example (s : Str) : Nat := (s).double

/-- warning: `Str.one` is going to be made private -/
#guard_msgs (substring := true) in
example : Str := .one

/-- warning: `Str.conj` is going to be made private -/
#guard_msgs (substring := true) in
example (s : Str) : s.n = s.n := s.conj.1

/-! There is only one warning for a `variable` command. -/

section

/-- warning: `Ty` is going to be made private -/
#guard_msgs (substring := true) in
variable (x : Ty)

#guard_msgs in
theorem t₄ (h : x = x) : x = x :=
  have _ := set_option linter.goingPrivate false in foo 3
  h

end

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
alias t₅ := foo

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
@[deprecated foo (since := "2026-12-31")]
theorem t₆ (n : Nat) : n + 0 = n := rfl

/-! Names in docstrings. -/

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
/-- See {name}`foo`. -/
theorem t₇ : True := trivial

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
/-- See {lean}`foo 3`. -/
theorem t₈ : True := trivial
