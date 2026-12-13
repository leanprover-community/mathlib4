module

import Mathlib.Data.Set.Defs

/-!
# Tests for the pretty printing of set-builder notation
-/

section PatternMatching

/-!
With pattern matching, the type is always shown. Without it, `{(m, n) | m < n}` would be read
back as the extended binder notation `{x | ∃ m < n, (m, n) = x}`, which is a different set.
-/

/-- info: {(m, n) : Nat × Nat | m < n} : Set (Nat × Nat) -/
#guard_msgs in
#check {(m, n) : Nat × Nat | m < n}

/-- info: {(m, n) : Nat × Nat | m + n = 3} : Set (Nat × Nat) -/
#guard_msgs in
#check ({(m, n) | m + n = 3} : Set (Nat × Nat))

/-- info: {(a, b, c) : Nat × Nat × Nat | a + b = c} : Set (Nat × Nat × Nat) -/
#guard_msgs in
#check {(a, b, c) : Nat × Nat × Nat | a + b = c}

/-- info: fun s => {(m, n) : Nat × Nat | m + n ∈ s} : Set Nat → Set (Nat × Nat) -/
#guard_msgs in
#check fun s : Set Nat ↦ {(m, n) : Nat × Nat | m + n ∈ s}

/-- info: {(m, n) : Nat × Nat | m < n} : Set (Nat × Nat) -/
#guard_msgs in
set_option pp.funBinderTypes true in
#check {(m, n) : Nat × Nat | m < n}

-- The untyped form means something else, so the type is needed to read the output back.
example (n : Nat) : {(m, n) | m < n} = {x | ∃ m < n, (m, n) = x} := rfl

end PatternMatching

section NoPatternMatching

/-! Set-builder notation without pattern matching is printed as before. -/

/-- info: {x | x < 3} : Set Nat -/
#guard_msgs in
#check {x : Nat | x < 3}

/-- info: {x | x.fst < x.snd} : Set (Nat × Nat) -/
#guard_msgs in
#check {x : Nat × Nat | x.1 < x.2}

end NoPatternMatching
