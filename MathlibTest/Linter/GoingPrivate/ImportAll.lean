module

import all MathlibTest.Linter.GoingPrivate.Source
public import MathlibTest.Linter.GoingPrivate.Source

set_option doc.verso true
set_option doc.verso.suggestions false

/-! This file tests that `@[going_private]` declarations can be used in the private scope of a
module that imports their module with `import all`. -/

public section

open GoingPrivateTest

#guard_msgs in
theorem t₁ : 3 + 0 = 3 := foo 3

#guard_msgs in
theorem t₂ : 3 + 0 = 3 := by simp only [bar]

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
theorem t₃ : (⟨3, foo 3⟩ : {n : Nat // n + 0 = n}).1 = 3 := rfl

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
@[expose] def t₄ : {n : Nat // n + 0 = n} := ⟨3, foo 3⟩

#guard_msgs in
def t₅ (s : Str) : Nat := (s).double

#guard_msgs in
alias t₆ := foo
