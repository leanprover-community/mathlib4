module

import MathlibTest.FunProp.PrivateTheorems1

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Private `fun_prop` theorems from other modules are ignored

`fun_prop` used to fail with an unknown constant error when it tried to apply a private theorem
from another module.
-/

namespace FunPropPrivate

variable {α β : Type}

-- There is a private and a public theorem about `bar`, and the public one is used.
example : Fun (fun n ↦ bar n) := by fun_prop

-- The remaining goals only have a private theorem.

/--
error: `fun_prop` was unable to prove `Lam fun n => n`

Issues:
  missing identity rule to prove `Lam fun n => n`
-/
#guard_msgs in
example : Lam (fun n : Nat ↦ n) := by fun_prop

/--
error: `fun_prop` was unable to prove `Fun fun n => foo n`

Issues:
  No theorems found for `FunPropPrivate.foo` in order to prove `Fun fun n => foo n`
-/
#guard_msgs in
example : Fun (fun n ↦ foo n) := by fun_prop

/--
error: `fun_prop` was unable to prove `Mor fun x => f x`

Issues:
  No theorems found for `f` in order to prove `Mor fun x => f x`
-/
#guard_msgs in
example (f : Hom α β) : Mor (fun x ↦ f x) := by fun_prop

/--
error: `fun_prop` was unable to prove `Weak f`

Issues:
  No theorems found for `f` in order to prove `Weak fun a => f a`
-/
#guard_msgs in
example (f : α → β) (hf : Strong f) : Weak f := by fun_prop

end FunPropPrivate
