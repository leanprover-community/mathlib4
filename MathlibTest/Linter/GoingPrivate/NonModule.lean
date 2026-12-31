import MathlibTest.Linter.GoingPrivate.Source

set_option doc.verso true
set_option doc.verso.suggestions false

/-! This file tests that `@[going_private]` declarations cause warnings in files that do not use
the module system. -/

open GoingPrivateTest

/-- warning: `foo` is going to be made private -/
#guard_msgs (substring := true) in
theorem t₁ : 3 + 0 = 3 := foo 3

/-! Everything is in the private scope of the declaring file. -/

public section

@[going_private (since := "2026-12-31")]
def T : Type := Nat

#guard_msgs in
variable (x : T)

#guard_msgs in
def usesT : T := (3 : Nat)

end
