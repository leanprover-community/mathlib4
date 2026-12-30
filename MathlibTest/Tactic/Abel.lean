module
import Mathlib.Tactic.Abel

set_option doc.verso true
set_option doc.verso.suggestions false

set_option linter.unusedVariables false

variable {α : Type _} {a b : α}

example [AddCommMonoid α] : a + (b + a) = a + a + b := by abel
example [AddCommGroup α] : (a + b) - ((b + a) + a) = -a := by abel
example [AddCommGroup α] (x : α) : x - 0 = x := by abel
example [AddCommMonoid α] : (3 : ℕ) • a = a + (2 : ℕ) • a := by abel
example [AddCommGroup α] : (3 : ℤ) • a = a + (2 : ℤ) • a := by abel
example [AddCommGroup α] (a b : α) : a-2•b = a -2•b := by abel

example [AddCommMonoid α] (a b : α) : a + (b + a) = a + a + b := by abel1
example [AddCommGroup α] (a b : α) : (a + b) - ((b + a) + a) = -a := by abel1
example [AddCommGroup α] (x : α) : x - 0 = x := by abel1
example [AddCommMonoid α] (a : α) : (3 : ℕ) • a = a + (2 : ℕ) • a := by abel1
example [AddCommGroup α] (a : α) : (3 : ℤ) • a = a + (2 : ℤ) • a := by abel1
example [AddCommGroup α] (a b : α) : a - 2•b = a - 2•b := by abel1
example [AddCommGroup α] (a : α) : 0 + a = a := by abel1
example [AddCommGroup α] (n : ℕ) (a : α) : n • a = n • a := by abel1
example [AddCommGroup α] (n : ℕ) (a : α) : 0 + n • a = n • a := by abel1

example [AddCommMonoid α] (a b c d e : α) :
  a + (b + (a + (c + (a + (d + (a + e)))))) = e + d + c + b + 4 • a := by abel1
example [AddCommGroup α] (a b c d e : α) :
  a + (b + (a + (c + (a + (d + (a + e)))))) = e + d + c + b + 4 • a := by abel1
example [AddCommGroup α] (a b c d : α) :
  a + b + (c + d - a) = b + c + d := by abel1
example [AddCommGroup α] (a b c : α) :
  a + b + c + (c - a - a) = (-1)•a + b + 2•c := by abel1

-- Make sure we fail on some non-equalities.
example [AddCommMonoid α] (a b c d e : α) :
    a + (b + (a + (c + (a + (d + (a + e)))))) = e + d + c + b + 3 • a ∨ True := by
  fail_if_success
    left; abel1
  right; trivial
example [AddCommGroup α] (a b c d e : α) :
    a + (b + (a + (c + (a + (d + (a + e)))))) = e + d + c + b + 3 • a ∨ True := by
  fail_if_success
    left; abel1
  right; trivial
example [AddCommGroup α] (a b c d : α) :
    a + b + (c + d - a) = b + c - d ∨ True := by
  fail_if_success
    left; abel1
  right; trivial
example [AddCommGroup α] (a b c : α) :
    a + b + c + (c - a - a) = (-1)•a + b + c ∨ True := by
  fail_if_success
    left; abel1
  right; trivial

/-- `MyTrue` should be opaque to `abel`. -/
def MyTrue := True

/--
error: `abel_nf` made no progress on the goal
-/
#guard_msgs in
example : MyTrue := by
  abel_nf

-- `abel!` should see through terms that are definitionally equal,
def id' (x : α) := x

/--
warning: The `!` variants of `abel` and the `red` configuration option
-/
#guard_msgs (substring := true) in
example [AddCommGroup α] (a b : α) : a + b - b - id' a = 0 := by
  fail_if_success
    abel1
  abel1!

/--
warning: The `!` variants of `abel` and the `red` configuration option
-/
#guard_msgs (substring := true) in
example [AddCommGroup α] (a b : α) : a + b - b - id' a = 0 := by
  abel!

/--
warning: The `!` variants of `abel` and the `red` configuration option
-/
#guard_msgs (substring := true) in
example [AddCommGroup α] (a b : α) : a + b = b + a := by
  abel_nf (red := .reducible)

-- https://leanprover.zulipchat.com/#narrow/stream/287929-mathlib4/topic/Interaction.20of.20abel.20with.20casting/near/319895001
example [AddCommGroup α] : True := by
  have : ∀ (p q r s : α), s + p - q = s - r - (q - r - p) := by
    intro p q r s
    abel
  trivial

-- https://leanprover.zulipchat.com/#narrow/stream/287929-mathlib4/topic/Interaction.20of.20abel.20with.20casting/near/319897374
example [AddCommGroup α] (x y z : α) : y = x + z - (x - y + z) := by
  have : True := trivial
  abel

-- https://leanprover.zulipchat.com/#narrow/stream/287929-mathlib4/topic/abel.20bug.3F/near/368707560
example [AddCommGroup α] (a b s : α) : -b + (s - a) = s - b - a := by abel_nf

-- inspired by automated testing
/-- error: `abel_nf` made no progress on the goal -/
#guard_msgs in
example : True := by
  have := 0
  abel_nf

/--
error: `abel_nf` made no progress on the goal
-/
#guard_msgs in
example : False := by abel_nf

/-- error: `abel_nf` made no progress at `w` -/
#guard_msgs in
example [AddCommGroup α] (x y z : α) (w : x = y + z) : False := by
  abel_nf at w

example [AddCommGroup α] (x y z : α) (h : False) (w : x - x = y + z) : False := by
  abel_nf at w
  guard_hyp w : 0 = y + z
  assumption

-- regression test for the issue fixed in PR #29778
example [AddCommGroup α] {a b : α} {P : α → Prop} (h : P a) : P (a - b + b) := by
  abel_nf
  guard_target = P a
  exact h

/-
Test that when `abel_nf` is run at multiple locations, it uses the same atom ordering in each
location.
-/
example [AddCommGroup α] {a b c : α} (h1 : a + b + c = 0) (h2 : b + a + c = 0) : c + a + b = 0 := by
  abel_nf at *
  guard_hyp h1 : a + (b + c) = 0
  guard_hyp h2 : a + (b + c) = 0
  guard_target = a + (b + c) = 0
  exact h1

/--
error: `abel_nf` made no progress anywhere
-/
#guard_msgs in
example [AddCommGroup α] (x y z : α) (_w : x = y + z) : False := by
  abel_nf at *

-- Prior to https://github.com/leanprover/lean4/pull/2917 this would fail
-- (the `at *` would close the goal,
-- and then error when trying to work on the hypotheses because there was no goal.)
example [AddCommGroup α] (x y z : α) (_w : x = y + z) : x - x = 0 := by
  abel_nf at *

/-- error: `abel_nf` made no progress at `w` -/
#guard_msgs in
example [AddCommGroup α] (x y z : α) (w : x = y + z) : x - x = 0 := by
  abel_nf at w ⊢

/--
error: `abel_nf` made no progress on the goal
-/
#guard_msgs in
example [AddCommGroup α] (x y z : α) (w : x - x = y + z) : x = 0 := by
  abel_nf at w ⊢

example [AddCommGroup α] (x y z : α) (h : False) (w : x - x = y + z) : False := by
  abel_nf at *
  guard_hyp w : 0 = y + z
  assumption

section
abbrev myId (a : ℤ) : ℤ := a

/-
Test that when `abel_nf` normalizes multiple expressions which contain a particular atom, it uses a
form for that atom which is consistent between expressions.

We can't use `guard_hyp h :ₛ` here, as while it does tell apart `x` and `myId x`, it also complains
about differing instance paths.
-/
/--
trace: α : Type _
a b : α
x : ℤ
R : ℤ → ℤ → Prop
inst✝ : Std.Refl R
h : R (2 • myId x) (2 • myId x)
⊢ True
-/
#guard_msgs (trace) in
example (x : ℤ) (R : ℤ → ℤ → Prop) [Std.Refl R] : True := by
  have h : R (myId x + x) (x + myId x) := refl _
  abel_nf at h
  trace_state
  trivial

end

-- Test that `abel_nf` doesn't unfold local let expressions, and `abel_nf!` does
#guard_msgs in
set_option warn.abelTransparency false in
example [AddCommGroup α] (x : α) (f : α → α) : True := by
  let y := x
  have : x = y := by
    fail_if_success abel_nf
    abel_nf!
  have : x - y = 0 := by
    abel_nf
    abel_nf!
  have : f x = f y := by
    fail_if_success abel_nf
    abel_nf!
  have : f x - f y = 0 := by
    abel_nf
    abel_nf!
  trivial

-- Closed coefficients use Lean's arithmetic certificates.
example [AddCommMonoid α] (a : α) : (2 + 3 : ℕ) • a = a + 4 • a := by abel
example [AddCommGroup α] (a : α) :
    ((2 + 3 : ℤ) * (-2)) • a = -(5 • a + 5 • a) := by abel

-- Other scalar actions remain atoms, and their arguments can still be normalized.
example {σ : Type*} [AddCommGroup α] [SMul σ α] (n : σ) (a b : α) :
    n • (a + b) + n • (b + a) = 2 • (n • (a + b)) := by abel

example {β : Type*} [AddCommMonoid α] [AddCommGroup β]
    (f : β → α) (x y : β) : f (x + y) + f (y + x) = 2 • f (x + y) := by abel_nf

example [AddCommGroup α] (a b : α) : a + b - b = a := by
  conv_lhs => abel_nf

-- Operation aliases are checked against the module instance by definitional equality.
private def subAlias [AddCommGroup α] (a b : α) : α := a - b
section
variable [AddCommGroup α]
local instance : Sub α := ⟨subAlias⟩
example (a b : α) : a - b = a + -b := by abel1
end

-- Equality proving unfolds local definitions, independently of the `abel_nf` configuration.
example [AddCommGroup α] (f : α → α) (a b : α) : f a + f b = f a + f b := by
  let g := f
  change f a + g b = g a + f b
  abel1

-- Normalization must not choose an existential witness through unification.
example (a : ℤ) : ∃ x : ℤ, x = a := by
  apply Exists.intro
  fail_if_success abel_nf
  rfl

-- The normal form uses numeral zero so subsequent simp rewrites can match it.
example [AddCommGroup α] (f : α → α) (h : f 0 = 0) (a : α) : f (a - a) = 0 := by
  abel_nf
  simp only [h]

-- Integer and natural constants combine independently of atom ordering.
example (n : ℤ) : n + 1 = 2 + (n - 1) := by abel
example (n : ℤ) : 1 + n = 2 + (n - 1) := by abel
example (n : ℕ) : n + 1 + 1 = 2 + n := by abel
