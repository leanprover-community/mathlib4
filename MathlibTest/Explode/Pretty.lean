import Mathlib.Tactic.Explode

-- Regression tests for #45920: column widths must match the displayed declaration names.
theorem explode_test (A : Prop) : A ∨ ¬A :=
  Classical.em A

/--
info: explode_test : ∀ (A : Prop), A ∨ ¬A

0│   │ A            ├ Prop
1│   │ Classical.em │ A ∨ ¬A
2│0,1│ ∀I           │ ∀ (A : Prop), A ∨ ¬A
-/
#guard_msgs (whitespace := exact) in #explode explode_test

namespace Classical

/--
info: explode_test : ∀ (A : Prop), A ∨ ¬A

0│   │ A  ├ Prop
1│   │ em │ A ∨ ¬A
2│0,1│ ∀I │ ∀ (A : Prop), A ∨ ¬A
-/
#guard_msgs (whitespace := exact) in #explode explode_test

end Classical

section

open Classical

/--
info: explode_test : ∀ (A : Prop), A ∨ ¬A

0│   │ A  ├ Prop
1│   │ em │ A ∨ ¬A
2│0,1│ ∀I │ ∀ (A : Prop), A ∨ ¬A
-/
#guard_msgs (whitespace := exact) in #explode explode_test

/--
info: explode_test : ∀ (A : Prop), A ∨ ¬A

0│   │ A            ├ Prop
1│   │ Classical.em │ A ∨ ¬A
2│0,1│ ∀I           │ ∀ (A : Prop), A ∨ ¬A
-/
#guard_msgs (whitespace := exact) in
set_option pp.fullNames true in
#explode explode_test

end
