module
import Mathlib.Tactic.AddGroup

open scoped addCommutatorElement

variable {G : Type} [AddGroup G]

example (a b c : G) : c + (a + b) + (-b + -a) + c = c + c := by add_group

example (a b c : G) : (b + -c) + c + (a + b) + (-b + -a) + c = b + c := by add_group

example (a b c : G) : -c + (b + -c) + c + (a + b) + (-b + -a + -b) + c = 0 := by add_group

-- The following is known as the Hall-Witt identity,
-- see e.g.
-- https://en.wikipedia.org/wiki/Three_subgroups_lemma#Proof_and_the_Hall%E2%80%93Witt_identity
example (g h k : G) :
    g + ⁅⁅-g, h⁆, k⁆ + -g + k + ⁅⁅-k, g⁆, h⁆ + -k + h + ⁅⁅-h, k⁆, g⁆ + -h = 0 := by add_group

example (a : G) : 2 • a + a = 3 • a := by add_group

example (n m : ℕ) (a : G) : n • a + m • a = (n + m) • a := by add_group

example (a b c : G) : c + (a + 2 • b) + (-(b + b) + -a) + c = c + c := by add_group

example (n : ℕ) (a : G) : n • a + n • (-a) = 0 := by add_group

example (a : G) : 2 • a + -a + -a = 0 := by add_group

example (n m : ℕ) (a : G) : n • a + m • a = (m + n) • a := by add_group

example (n : ℕ) (a : G) : (n - n) • a = 0 := by add_group

example (n : ℤ) (a : G) : (n - n) • a = 0 := by add_group

example (b : G) {n : ℤ} : (-b) + n • b = (n - 1) • b := by add_group

example (b : G) : (-b) + (-b) = (-2) • b := by add_group

example (b : G) {n : ℤ} : n • b + (-b) = (n - 1) • b := by add_group

example (b : G) : -b = (-1) • b := by add_group

-- Two adjacent copies of the same element are combined.

example (b : G) : b + b = 2 • b := by add_group

example (a b : G) : a + b + b = a + 2 • b := by add_group

example (b : G) : b + b + b = 3 • b := by add_group

example (a b : G) : b + b + a = 2 • b + a := by add_group

example (b : G) (h : b + b = 0) : 2 • b = 0 := by
  add_group at h ⊢
  exact h

-- This also applies to the integer scalars, without looping.

example (n : ℤ) (b : G) (h : (n + n) • b = 0) : (2 * n) • b = 0 := by
  add_group at h ⊢
  exact h

example (n : ℤ) (a : G) (h : (n * (n + 1) - n - n ^ 2) • a = a) : a = 0 := by
  add_group at h
  exact h.symm

example (a b c d : G) (h : c = (a + 2 • b) + (-(b + b) + -a) + d) : a + c + -d = a := by
  add_group at h
  rw [h]
  add_group

-- The next example can be expanded to require an arbitrarily high number of alternations
-- between simp and ring

example (n m : ℤ) (a b : G) : (m - n) • a + (m - n) • b + (n - m) • b + (n - m) • a = 0 := by
  add_group

example (n : ℤ) (a b : G) :
    n • a + n • b + n • a + n • a + (-n) • a + (-n) • a + (-n) • b + (-n) • a = 0 := by add_group

-- Test that add_group deals with `-(0)` properly

example (x y : G) : -((-x) + (x + y) + (-y)) = 0 := by add_group

/- The next three example check that `add_group at h` does not loop forever when there's
an integer subtraction. `sub_eq_add_neg` is applied only as a preprocessing step
in `add_group` (rather than in the main loop) to ensure that these work. -/

example (n k : ℤ) (x : G) (h : (k - n) • x = 0) : (k - n) • x = 0 := by
  add_group at h
  exact h

example (n k : ℤ) (x : G) (h : (k - n) • x + 0 = 0) : (k - n) • x = 0 := by
  add_group at h
  exact h

example (m k : ℤ) (x : G) (h : k • (m • x + -(k • x)) = 0) : k • (m • x + -(k • x)) = 0 := by
  add_group at h ⊢
  exact h

/--
error: `add_group` made no progress
G : Type
inst✝ : AddGroup G
x : G
h : x = 0
⊢ x = 0
-/
#guard_msgs in
example (x : G) (h : x = 0) : x = 0 := by
  add_group
