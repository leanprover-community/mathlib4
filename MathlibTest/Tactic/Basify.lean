module

import Mathlib.Tactic.Basify
import Mathlib.Tactic

set_option doc.verso true
set_option doc.verso.suggestions false

open scoped NNReal ENNReal

set_option linter.unnecessarySeqFocus false

/-! # Operations of `ℝ≥0∞` and `ℝ≥0` -/

example (a : ℝ≥0∞) (h : a ≠ ⊤) : (0 : ℝ≥0∞) ≤ a := by
  basify

example (a : ℝ≥0∞) : a ≤ a + 1 := by
  basify
  linarith

example (a : ℝ≥0∞) (h : a ≠ ⊤) : a ≤ a + 2 := by
  basify
  linarith

example (a b : ℝ≥0∞) (h : a + 1.5 = b + 1.5) : a = b := by
  basify
  linarith

example (n : ℕ) : (n : ℝ≥0∞) ≠ ⊤ := by
  basify

example (a b c : ℝ≥0∞) (hc : c ≠ ⊤) (h : a + c = b + c) : a = b := by
  basify
  linarith

example (a b c : ℝ≥0∞) (hc : c ≠ 0) (hc' : c ≠ ⊤) (h : a * c = b * c) : a = b := by
  basify
  grind

example (a b : ℝ≥0∞) (hb : b ≠ ⊤) (h : a ≤ b) : a - b = 0 := by
  basify
  grind

example (a : ℝ≥0∞) (n : ℕ) (h : a ≠ ⊤) : a ^ n ≠ ⊤ := by
  basify

example (a : ℝ≥0∞) (h : a ≠ 0) (h' : a ≠ ⊤) : a * a⁻¹ = 1 := by
  basify
  field_simp

example (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hb0 : b ≠ 0) : a / b * b = a := by
  basify
  field_simp

example (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) : 2 * min a b ≤ a + b := by
  basify
  grind

example (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≤ 2 * max a b := by
  basify
  grind

example (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) : (a + b).toReal = a.toReal + b.toReal := by
  basify

/-! # Real powers -/

example (a : ℝ≥0∞) (y : ℝ) (hy : 0 ≤ y) (h : a ≠ ⊤) : a ^ y ≤ a ^ y + 1 := by
  basify
  linarith

example (a b : ℝ≥0∞) (y : ℝ) (hy : 0 ≤ y) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a ≤ b) :
    a ^ y ≤ b ^ y := by
  basify
  gcongr

example (a : ℝ≥0) (y : ℝ) (hy : 0 ≤ y) : ((a : ℝ≥0∞) ^ y).toReal = (a : ℝ) ^ y := by
  basify

/-! # Norms and distances -/

section Norm
variable {E : Type*} [NormedAddCommGroup E]

example (a b : E) : ‖a + b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := by
  basify
  exact norm_add_le a b

example (a : E) : ‖a‖ₑ ≠ ⊤ := by
  basify

example (a b : E) : ‖a‖₊ ≤ ‖a - b‖₊ + ‖b‖₊ := by
  basify
  exact norm_le_norm_sub_add a b

example (a b c : E) : nnDist a c ≤ nnDist a b + nnDist b c := by
  basify
  exact dist_triangle a b c

end Norm

/-! # Operations of `ℕ∞` -/

example (a : ℕ∞) : a + 0 = a := by
  basify
  lia

example (a : ℕ∞) : a ≤ a + 1 := by
  basify
  lia

example (a b : ℕ∞) (h : a ≤ b) : a ≤ b + 2 := by
  basify
  lia

example (a b : ℕ∞) (h : a = b) : a - b = b - a := by
  basify

example (a : ℕ∞) (h : a ≠ ⊤) : 2 * a = a + a := by
  basify
  lia

example (a : ℕ∞) : a + ∞ = ∞ := by
  basify

example (a : ℕ∞) : ∞ + a = ∞ := by
  basify

example (a : ℕ∞) : 2 ≤ a + 3 := by
  basify
  lia

example (a : ℕ∞) : (a + 1) + 1 ≤ a + 3 := by
  basify
  lia

/-! # Operations on `WithTop ℕ∞` -/

section

local notation "ℕ∞ω" => WithTop ℕ∞
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {k : WithTop ℕ∞}

/--
warning: declaration uses `sorry`
---
warning: Unused tactic linter: `basify` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : k ≤ k + 2 := by
  -- TODO: basify doesn't do anything yet
  basify
  sorry

example : k + 1 ≤ k + 2 := by
  -- basify makes no progress
  gcongr
  simp

set_option warn.sorry false in
example (hk : k ≠ ⊤) : k + (∞ : ℕ∞ω) = (∞ : ℕ∞ω) := by
  -- TODO: basify should reduce the goal to ℕ∞ (at least)
  sorry -- TODO: basify makes no progress; would want it to reduce to ℕ∞ (at least)

set_option warn.sorry false in
example : k + 1 + 1 ≤ k + 2 := by
  sorry -- TODO: neither basify nor norm_cast helps!

set_option warn.sorry false in
example : 2 ≤ k + 3 := by
  sorry -- TODO: basify does nothing yet

-- Analogous tests for something in ℕ∞ being cast to WithTop: these are already handled well.
example (k : ℕ∞) : (k : ℕ∞ω) ≤ k + 2 := by
  basify
  -- TODO: investigate why norm_cast is not idempotent, and how to fix this
  norm_cast; norm_cast; lia

example (k : ℕ∞) : (k : ℕ∞ω) + 1 ≤ k + 2 := by
  basify
  -- TODO: investigate why norm_cast is not idempotent, and how to fix this
  norm_cast; norm_cast; lia

example (k : ℕ∞) : k + 1 ≤ (k : ℕ∞ω) + 1 + 1 := by
  basify
  norm_cast; lia

example (k : ℕ∞) : (k : ℕ∞ω) + 2 ≤ k + 3 := by
  basify
  norm_cast; norm_cast; lia -- TODO: why is norm_cast not idempotent?

example (k : ℕ∞) : (k + 2 : ℕ∞ω) + 1 ≤ k + 3 := by
  basify
  norm_cast

example (k : ℕ∞) : (k : ℕ∞ω) + 1 + 1 ≤ k + 2 := by
  basify
  norm_cast

example (k : ℕ∞) : (k : ℕ∞ω) + 1 + 1 ≤ k + 3 := by
  basify
  norm_cast; norm_cast; lia -- TODO: why is norm_cast not idempotent?

example (k : ℕ∞) : 2 ≤ (k : ℕ∞ω) + 3 := by
  basify
  norm_cast; norm_cast; lia

example (k : ℕ∞) : k + (∞ : ℕ∞ω) = (∞ : ℕ∞ω) := by
  basify <;> norm_cast

end

/-! # Operations of `ℕ+` -/

example (a : ℕ+) : 1 ≤ a := by
  basify
  lia

example (a : ℕ+) (h : a = 2) : 2 ≤ a := by
  basify

example (a b : ℕ+) : a < a + b := by
  basify
  lia

example (a b : ℕ+) : a ≤ a * b := by
  basify
  nlinarith

example (a b : ℕ+) (h : b < a) : a - b < a := by
  basify
  lia

/-! # Atoms -/

/-- An atom that is not a variable is generalized before it can be split. -/
example (f : ℕ → ℝ≥0∞) (h1 : f 1 ≠ ⊤) (h : f 0 + f 1 = f 2 + f 1) : f 0 = f 2 := by
  basify
  linarith

/-- A reducible alias, used below to exercise deduplication of atoms up to unfolding. -/
abbrev two' : ℕ := 2

/-- Atoms are interned with `AtomM` at `instances` transparency -/
example (f : ℕ → ℝ≥0∞) : f two' ≤ f 2 + f two' := by
  basify
  linarith

def foo : ℝ≥0∞ := 1
def bar : ℝ≥0∞ := foo

/-- `foo` and `bar` are definitionally equal, but we collect atoms up to `instances` transparency -/
example : foo ≤ bar := by
  fail_if_success (basify; linarith)
  unfold bar
  basify

/-- Atom under a binder -/
example (a b c : ℝ≥0∞) (hc : c ≠ ⊤) (h : a + c = b + c) : ∀ _ : ℕ, a = b := by
  basify
  linarith

/-- An atom under a `let` -/
example (a b : ℝ≥0∞) (h : (let c : ℝ≥0∞ := a + b; c) = 0) : a = 0 := by
  basify; linarith

/-- A subterm with bvar is not an atom -/
example (f : ℕ → ℝ≥0∞) (h : ∀ i, f i ≤ 1) : f 0 ≤ 1 := by
  have := h 0
  basify

/-- Metadata should not affect atom formation. -/
example : ‖(2 : ℝ)‖ₑ = ofNat(2) := by
  basify
  guard_target = ‖(2 : ℝ)‖ = 2
  norm_num

/-- Metadata in an argument's type. An argument `(a : no_index ℝ≥0∞)` gets stripped of its metadata
before `basify` gets to it, so we hide it in a function type instead. -/
example (f : ℕ → no_index ℝ≥0∞) : f 0 ≤ f 0 + 1 := by
  basify
  linarith

/-- Metadata in a binder type, which `intro` puts on the new hypothesis. -/
example : ∀ a : no_index ℝ≥0∞, a ≤ a + 1 := by
  intro a
  basify
  linarith

/-- Type annotations such as `optParam` in a binder type, which `intro` keeps. -/
example : ∀ a : optParam ℝ≥0∞ 1, a ≤ a + 1 := by
  intro a
  basify
  linarith

/-! ## Numerals -/

section Numerals

/-- An eliminator for `ℕ`, so that `ℕ` counts as a registered type below. Mathlib registers none,
but a numeral carries a `ℕ` index whatever its own type, so one is needed to reach it. -/
@[elab_as_elim]
private def natRecToInt {C : ℕ → Sort*} (mk : ∀ (n : ℤ) (_nonneg : 0 ≤ n), C n.toNat) (t : ℕ) :
    C t :=
  Int.toNat_natCast t ▸ mk t (Int.natCast_nonneg t)

attribute [local basify_elim] natRecToInt

/-- A raw natural number literal is not an atom: case splitting the `3` of `@OfNat.ofNat ℕ 3 _`
turns the numeral into an opaque term. -/
example (a : ℕ) (h : 2 * a = 6) : a = 3 := by
  basify
  lia

end Numerals

/-! ## Complex examples -/

/-- The `ℝ≥0∞` arithmetic at the heart of `Wiedijk100Theorems.first_vote_neg`. The original proof
spelled out `ENNReal.eq_sub_of_add_eq`, `ENNReal.eq_div_iff`, `ENNReal.mul_sub`,
`ENNReal.mul_div_cancel` and `ENNReal.add_sub_cancel_left` by hand. -/
example (A : ℝ≥0∞) (p q : ℕ) (h : 0 < p + q) (hA : A + p / (p + q) = 1) : A = q / (p + q) := by
  have h' : (p + q : ℝ≥0∞) ≠ 0 := by
    basify
    rify at h
    grind
  basify
  grind
