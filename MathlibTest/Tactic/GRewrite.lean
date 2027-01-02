/-
Copyright (c) 2023 Sebastian Zimmer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Zimmer, Mario Carneiro, Heather Macbeth, Jovan Gerbscheid
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.NormNum

set_option doc.verso true
set_option doc.verso.suggestions false

/- In many examples in this module, we rewrite expressions which do not make it into the final term.

This only happens because we are writing tests where we resolve the goal with a universal axiom, it
would not happen in real proofs, so we disable the resulting linter warnings.
-/
set_option linter.unusedVariables false

private axiom test_sorry : ∀ {α}, α

section inequalities

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] (a b c d e : α)

example (h₁ : a ≤ b) (h₂ : b ≤ c) : a + 5 ≤ c + 6 := by
  grw [h₁, h₂]
  guard_target =ₛ c + 5 ≤ c + 6
  grw [show (5 : α) < 6 by norm_num]

example (h₁ : a ≤ b) (h₂ : b ≤ c) : c + 6 > a + 5 := by
  grw [h₁, h₂]
  guard_target =ₛ c + 6 > c + 5
  exact test_sorry

example (h₁ : c ≤ b) : a + 5 ≤ b + 6 := by
  grw [← h₁]
  guard_target =ₛ a + 5 ≤ c + 6
  exact test_sorry

example (h₁ : c ≤ b) (h₂ : a + 5 < c + 6) : a + 5 < b + 6 := by
  grw [← h₁]
  guard_target =ₛ a + 5 < c + 6
  exact h₂

example (h₁ : a + e ≤ b + e) (h₂ : b < c) (h₃ : c ≤ d) : a + e ≤ d + e := by
  grw [h₂, h₃] at h₁
  guard_hyp h₁ :ₛ a + e < d + e
  exact le_of_lt h₁

example (f g : α → α) (h : ∀ x : α, f x ≤ g x) (h₂ : g a + g b ≤ 5) : f a + f b ≤ 5 := by
  grw [h]
  guard_target =ₛ g a + f b ≤ 5
  grw [h]
  guard_target =ₛ g a + g b ≤ 5
  grw [h₂]

example (f g : α → α) (h : ∀ x : α, f x < g x) : f a ≤ g b := by
  grw [h, ← h b]
  guard_target =ₛ g a ≤ f b
  exact test_sorry

example (h₁ : a ≥ b) (h₂ : 0 ≤ c) : a * c ≥ 100 - a := by
  grw [h₁]
  guard_target =ₛ b * c ≥ 100 - b
  exact test_sorry

example {n : ℕ} (bound : n ≤ 5) : n ≤ 10 := by
  have h' : 5 ≤ 10 := by decide
  grw [h'] at bound
  assumption

example (h₁ : a ≤ b) : a + 5 ≤ b + 6 := by grw [h₁, show (5 : α) ≤ 6 by norm_num]

example (h₁ : a ≤ b) : a * 5 ≤ b * 5 := by grw [h₁]

example (h₁ : a ≤ b) (h₂ : c ≥ 0) : a * c ≤ b * c := by grw [h₁]

example (h₁ : a ≤ b) : a * c ≤ b * c := by
  grw [h₁]
  guard_target =ₛ 0 ≤ c
  exact test_sorry

example {x y z : ℤ} (hx : x < y) : 2 * x < z := by
  grw [hx]
  guard_target = 2 * y ≤ z
  exact test_sorry

end inequalities

section subsets

variable (X Y Z W : Set α)

example (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (h₃ : a ∈ X) : False := by
  grw [h₁] at h₃
  guard_hyp h₃ :ₛ a ∈ Y
  grw [h₂] at h₃
  guard_hyp h₃ :ₛ a ∈ Z
  exact test_sorry

example (h₁ : Y ⊇ W) : X ⊂ (Y ∪ Z) := by
  grw [h₁]
  guard_target = X ⊂ (W ∪ Z)
  exact test_sorry

example (h₁ : W ⊂ Y) (h₂ : X ⊂ (W ∪ Z)) : X ⊂ (Y ∪ Z) := by
  grw [← h₁]
  guard_target = X ⊂ (W ∪ Z)
  exact h₂

-- Binder names are preserved:
/--
trace: α : Type _
X Y Z W : Set α
a b : ℕ
h : a < b
f : ℕ → ℕ
hf : ∀ (i : ℕ), 0 ≤ f i
⊢ ∑ j ∈ {z | z < b}.toFinset, f j ≤ ∑ i ∈ {x | x < b}.toFinset, f i
-/
#guard_msgs in
example {a b : Nat} (h : a < b) (f : Nat → Nat) (hf : ∀ i, 0 ≤ f i) :
    ∑ j ∈ ({z | z ≤ a} : Set Nat), f j ≤ ∑ i ∈ ({x | x < b} : Set Nat), f i := by
  grewrite [h]
  trace_state
  rfl

/--
trace: α : Type _
X Y Z W : Set α
⊢ ∀ {α : Type u_1} [inst : LinearOrder α] (a b : α), max a b ≤ max a b
-/
#guard_msgs in
example : ∀ {α : Type*} [LinearOrder α] (a b : α), min a b ≤ max a b := by
  grw [@inf_le_sup]
  trace_state
  intros; rfl

end subsets

section rationals

example (x x' y z w : ℚ) (h0 : x' = x) (h₁ : x < z) (h₂ : w ≤ y + 4) (h₃ : z + 1 < 5 * w) :
    x' + 1 < 5 * (y + 4) := by
  grw [h0, h₁, ← h₂]
  exact le_of_lt h₃

example {x y z : ℚ} (f g : ℚ → ℚ) (h : ∀ t, f t = g t) : 2 * f x * f y * f x ≤ z := by
  grw [h]
  guard_target =ₛ 2 * g x * f y * g x ≤ z
  exact test_sorry

example {x y a b : ℚ} (h : x ≤ y) (h1 : a ≤ 3 * x) : 2 * x ≤ b := by
  grw [h] at h1
  guard_hyp h1 : a ≤ 3 * y
  exact test_sorry

end rationals

section modeq

example {n : ℤ} (hn : n ≡ 1 [ZMOD 3]) : n ^ 3 + 7 * n ≡ 2 [ZMOD 3] := by grw [hn]; decide

example {a b : ℤ} (h1 : a ≡ 3 [ZMOD 5]) (h2 : b ≡ a ^ 2 + 1 [ZMOD 5]) :
    a ^ 2 + b ^ 2 ≡ 4 [ZMOD 5] := by
  grw [h1] at h2 ⊢
  guard_hyp h2 :ₛ b ≡ 3 ^ 2 + 1 [ZMOD 5]
  guard_target =ₛ 3 ^ 2 + b ^ 2 ≡ 4 [ZMOD 5]
  grw [h2]
  decide

end modeq

section dvd

example {a b c : ℤ} (h₁ : a ∣ b) (h₂ : b ∣ a ^ 2 * c) : a ∣ b ^ 2 * c := by
  grw [h₁] at *
  exact h₂

end dvd

section wildcard

/-! Rewriting at a wildcard `*`, i.e. `grw [h] at *`, will sometimes include a rewrite at `h` itself
and sometimes not, according to whether the generalized rewrite is valid or not; this is the case
approximately (not exactly) when the relation in the type of `h` is an equivalence relation.  See
examples below of it occurring for `≡ [ZMOD 5]` and not occurring for `<`.

Having `grw [h] at *` rewrite at `h` itself is a bit weird, but is consistent with the behaviour of
`rw` (for the equivalence relation `=`).
-/

example {a b : ℤ} (h1 : a ≡ 3 [ZMOD 5]) (h2 : b ≡ a ^ 2 + 1 [ZMOD 5]) :
    a ^ 2 + b ^ 2 ≡ 4 [ZMOD 5] := by
  grw [h1] at *
  guard_hyp h1 :ₛ 3 ≡ 3 [ZMOD 5] -- `grw [h1] at *` rewrites at `h1`
  guard_hyp h2 :ₛ b ≡ 3 ^ 2 + 1 [ZMOD 5]
  guard_target =ₛ 3 ^ 2 + b ^ 2 ≡ 4 [ZMOD 5]
  grw [h2]
  decide

example {x y a b : ℚ} (h : x < y) (h1 : a ≤ 3 * x) : 2 * x ≤ b := by
  grw [h] at *
  guard_hyp h :ₛ x < y -- `grw [h] at *` does not rewrite at `h`
  guard_hyp h1 : a < 3 * y
  guard_target = 2 * y ≤ b
  exact test_sorry

end wildcard

section nontransitive_grw_lemmas

example {s s' t : Set ℕ} (h : s' ⊆ s) (h2 : BddAbove (s ∩ t)) : BddAbove (s' ∩ t) := by
  grw [h]; exact h2

example {s s' : Set ℕ} (h : s' ⊆ s) (h2 : BddAbove s) : BddAbove s' := by
  grw [h]; exact h2

example {s s' t : Set α} (h : s ⊆ s') : (s' ∩ t).Nonempty := by
  grw [← h]
  guard_target = (s ∩ t).Nonempty
  exact test_sorry

end nontransitive_grw_lemmas

section

/-! In the examples in this section, the proposed rewrite is not valid because the constructed
relation does not have its main goals proved by `gcongr` (in the two examples here this is because
the inequality goes in the wrong direction). -/

/--
error: Tactic `grewrite` failed: Did not find a rewrite with
  x ≥ _
in the target expression
  2 * x ≤ b

Use the command `set_option trace.Meta.grewrite true` to inspect this.

x y b : ℚ
h : x ≥ y
⊢ 2 * x ≤ b
-/
#guard_msgs in
example {x y b : ℚ} (h : x ≥ y) : 2 * x ≤ b := by
  grw [h]

example {s s' t : Set α} (h : s' ⊆ s) : (s' ∩ t).Nonempty := by
  fail_if_success grw [h]
  exact test_sorry

end

example {x y a b : ℤ} (h1 : |x| ≤ a) (h2 : |y| ≤ b) :
    |x ^ 2 + 2 * x * y| ≤ a ^ 2 + 2 * a * b := by
  have : 0 ≤ a := by grw [← h1]; positivity
  grw [abs_add_le, abs_mul, abs_mul, abs_pow, h1, h2, abs_of_nonneg]
  norm_num

example {a b : ℚ} {P : Prop} (hP : P) (h : P → a < b) : False := by
  have : 2 * a ≤ 2 * b := by grw [h]; exact hP
  exact test_sorry

example {a b : ℚ} {P Q : Prop} (hP : P) (hQ : Q) (h : P → Q → a < b) : False := by
  have : 2 * a ≤ 2 * b := by grw [h ?_ hQ]; exact hP
  exact test_sorry

example {a a' : ℕ} {X : Set ℕ} (h₁ : a + 1 ∈ X) (h₂ : a = a') : False := by
  grw [h₂] at h₁
  guard_hyp h₁ :ₛ a' + 1 ∈ X
  exact test_sorry

example {Prime : ℕ → Prop} {a a' : ℕ} (h₁ : Prime (a + 1)) (h₂ : a = a') : False := by
  grw [h₂] at h₁
  guard_hyp h₁ :ₛ Prime (a' + 1)
  exact test_sorry

example {a b c : ℚ} (h₁ : a ≤ b) (h₂ : 0 ≤ c) : a * c ≥ 100 + a := by
  grw [h₁]
  exact test_sorry

example {a b c : ℚ} (h₁ : a ≤ b) (h₂ : 0 ≤ c) : a * c ≥ 100 + a + a := by
  nth_grw 2 3 [h₁]
  guard_target =ₛ a * c ≥ 100 + b + b
  exact test_sorry
section apply

variable {p q r s : Prop}

example (n : Nat) (h : p → n=1) (h' : p) : n = 1 := by
  apply_rw [← h]
  exact h'

example (n : Nat) (h : p → n=1) (h' : r → s) : p ∧ r → n = 1 ∧ s := by
  apply_rw [h, h']
  exact id

example (n : Nat) (h : p → n=1) (h' : r → s) : p ∧ r → n = 1 ∧ s := by
  grw [h]
  apply_rw [h']
  gcongr
  intro _
  rfl
  exact test_sorry

example (h : p → q) (h' : q → r) : p → r := by
  apply_rw [← h] at h'
  exact h'

example (h : p → q) (h' : p ∧ p) : q ∧ q := by
  apply_rw [← h]
  exact h'

example (h : p → q) (h' : (False ∧ p) ∧ p) : (False ∧ q) ∧ q := by
  apply_rw [← h]
  exact h'

-- When rewriting in `_ ∧ _`, side goals created in the RHS get access to the LHS as a hypothesis
/--
trace: case a
p q r s : Prop
h : True → p → q
h' : (False ∧ p) ∧ p
a✝ : False ∧ p
⊢ True

case a
p q r s : Prop
h : True → p → q
h' : (False ∧ p) ∧ p
a✝ : False
⊢ True
-/
#guard_msgs in
example (h : True → p → q) (h' : (False ∧ p) ∧ p) : (False ∧ q) ∧ q := by
  apply_rw [← h, ← h]
  exact h'
  trace_state
  all_goals trivial

end apply

-- previously, `grw` failed to rewrite in expressions with syntheticOpaque metavariables
example : ∃ n, n < 2 := by
  refine ⟨?_, ?_⟩
  on_goal 2 => grw [← one_lt_two]
  exact 0
  refine zero_le_one

section zmod

variable {a b c d n : ℤ}

example (h : a ≡ b [ZMOD n]) : a ^ 2 ≡ b ^ 2 [ZMOD n] := by
  grw [h]

example (h₁ : a ∣ b) (h₂ : b ∣ a * d) : a ∣ b * d := by
  grw [h₁] at h₂ ⊢
  exact h₂

end zmod

namespace AntiSymmRelTest

variable {α : Type u} [Preorder α] {a b : α}

local infix:50 " ≈ " => AntisymmRel (· ≤ ·)

axiom f : α → α

@[gcongr]
axiom f_congr' : a ≤ b → f a ≤ f b

example (h : a ≈ b) : f a ≤ f b := by
  grw [h]

example (h : b ≈ a) : f a ≤ f b := by
  grw [h]

end AntiSymmRelTest

-- Test that `grw` works even in the presence of metadata.
example (a b : Nat) (h : Nat → no_index (a ≤ b)) : a ≤ b := by
  grw [h]
  exact 0

example (a b : Nat) (h : Nat → no_index (a ≤ b)) : a ≤ b := by
  grw [h 0]

section erw

example (h : 2 + 1 ≤ (3 : Int)) : 1 + 2 ≤ (4 : Int) := by
  grw (transparency := default) [h]
  guard_target = (3 : Int) ≤ 4
  simp

def double (x : Int) := x + x

example (h : double (double 2) ≤ 10) : double 4 ≤ 20 := by
  grw (transparency := default) [h]
  guard_target = (10 : Int) ≤ 20
  simp

-- `rw`/`grw` index based on the head constant, so the following fails.
/--
error: Tactic `grewrite` failed: Did not find a rewrite with
  double 2 ≤ _
in the target expression
  4 ≤ 20

Use the command `set_option trace.Meta.grewrite true` to inspect this.

h : double 2 ≤ 10
⊢ 4 ≤ 20
-/
#guard_msgs in
example (h : double 2 ≤ 10) : 4 ≤ 20 := by
  grw (transparency := default) [h]

end erw

section binders

lemma biSup_inf_le {α β : Type*} [CompleteLattice β] (f : α → β) (s : Set α) (b : β) :
    ⨆ a ∈ s, (f a ⊓ b) ≤ (⨆ a ∈ s, f a) ⊓ b := by
  grw [iSup_inf_le_iSup_inf, iSup_inf_le_iSup_inf]

example : ∅ ∪ { a : Int | a - 1 > 5 } ⊆ { b : Int | b - 1 < 5 } := by
  grw [sub_one_lt, sub_one_lt]
  exact test_sorry

-- The "Expected type" view includes `a` as a free variable in the local context.
example : ∅ ∪ { a : Int | a - 1 ≥ 5 } ⊆ Set.univ := by
  grw [sub_le_self _ (by positivity)]
  simp

example : ∅ ∪ { a : Int → Int | a - 1 ≥ 5 } ⊆ Set.univ := by
  grw [sub_le_self _ fun x ↦ by simp]
  simp

example : ∅ ∪ { a : Int → Int | 0 ≤ a → 1 - a ≥ 5 } ⊆ Set.univ := by
  grw [sub_le_self _ (by assumption)]
  simp

end binders

section cache
-- Test that `grw` can explore large expressions without a noticeable slowdown.
example {a b c d e f g h i j k : Rat} : a + b + c + d + e + f + g + h + i + j + k ≤ 1 := by
  grw [← show (0 : Rat) ≤ 1 by norm_num]
  exact test_sorry

example {a b c d e f g h i j k : Rat} : a * b * c * d * e * f * g * h * i * j * k ≤ 1 := by
  grw [← show (0 : Rat) ≤ 1 by norm_num]
  exact test_sorry

end cache

section strict

variable {α : Type u} [LinearOrder α] {a b c d : α}

example (h₁ : a < b) (h₂ : b ≤ c) : a < c := by
  grw [h₁, h₂]

example (h₁ : a < b) (h₂ : b ≤ c) : a < c := by
  grw [← h₂, ← h₁]

example (h₁ : a ≤ b) (h₂ : b < c) : a < c := by
  grw [h₁, h₂]

example (h₁ : a ≤ b) (h₂ : b < c) : a < c := by
  grw [← h₂, ← h₁]

example (h₁ : a < b) (h₂ : b ≤ c) : a < c := by
  by_contra!; grw [h₁, h₂] at this; contrapose! this; rfl

example (h₁ : a < b) (h₂ : b ≤ c) : a < c := by
  by_contra!; grw [← h₂, ← h₁] at this; contrapose! this; rfl

example (h₁ : a ≤ b) (h₂ : b < c) : a < c := by
  by_contra!; grw [h₁, h₂] at this; contrapose! this; rfl

example (h₁ : a ≤ b) (h₂ : b < c) : a < c := by
  by_contra!; grw [← h₂, ← h₁] at this; contrapose! this; rfl

example (h₁ : a < b) (h₂ : b ≤ c) : c > a := by
  grw [h₁, h₂]

example (h₁ : a < b) (h₂ : b ≤ c) : c > a := by
  grw [← h₂, ← h₁]

-- Strict inequalities can also be used as non-strict ones:
example (h₁ : a < b) (h₂ : b < c) : a ≤ c := by
  grw [h₁, h₂]

variable [CommRing α] [IsStrictOrderedRing α] in
example (h : a < b) (_ : 0 ≤ a) : 1 + 2 * a ^ 2 < 9 := by
  grw [h]
  guard_target = 1 + 2 * b ^ 2 ≤ 9
  exact test_sorry

example (h₁ : a < b) (h₂ : c < d) : Set.Icc b c ⊆ Set.Ioo a d := by
  grw [h₁, h₂]

example (h₁ : a < b) (h₂ : c < d) : Set.Icc b c ⊆ Set.Ioo a d := by
  grw [h₂, h₁]

example (h₁ : a < b) : Set.Iic a ⊆ Set.Iio b := by
  grw [h₁]

example (h₁ : a < b) : Set.Ici b ⊆ Set.Ioi a := by
  grw [h₁]

end strict

section universePolymorphic

universe u v w w'

axiom Cardinal : Type u

axiom liftEq : Cardinal.{u} → Cardinal.{v} → Prop
axiom liftLE : Cardinal.{u} → Cardinal.{v} → Prop

variable {a : Cardinal.{u}} {b : Cardinal.{v}} {c : Cardinal.{w}} {d : Cardinal.{w'}}

@[gcongr]
axiom liftLE_imp_liftLE_of_liftLE_of_liftLE (h₁ : liftLE a b) (h₂ : liftLE c d) :
    liftLE b c → liftLE a d

@[refl]
axiom liftEq_rfl : liftEq a a

@[symm]
axiom liftEq.comm (h : liftEq a b) : liftEq b a

axiom liftLE_of_liftEq (h : liftEq a b) : liftLE a b

@[refl]
theorem liftLE_rfl : liftLE a a := liftLE_of_liftEq liftEq_rfl
namespace Mathlib.Tactic.GCongr

/-- See if the term is `AntisymmRel r a b` and the goal is `r a b`. -/
@[gcongr_forward]
public meta def exactLiftLEOfLiftEq : ForwardExt where
  eval h goal := do goal.assignIfDefEq (← Lean.Meta.mkAppM ``liftLE_of_liftEq #[h])

end Mathlib.Tactic.GCongr

example (h : liftEq a b) (h' : liftLE b c) : liftLE a c := by
  grw [h, h']

example (h : liftEq b a) (h' : liftLE b c) : liftLE a c := by
  grw [← h, ← h']

end universePolymorphic

example (a : ℕ) (h : a ≤ 0) : a = 0 := by grw [h]
example (a : ℕ) (h : a ≤ 0) : 0 = a := by grw [h]
example (a : ℕ) (h : a ≤ ⊥) : a = ⊥ := by grw [h]
example (a : ℕ) (h : a ≤ ⊥) : ⊥ = a := by grw [h]
example (a : WithTop ℕ) (h : ⊤ ≤ a) : a = ⊤ := by grw [← h]
example (a : WithTop ℕ) (h : ⊤ ≤ a) : ⊤ = a := by grw [← h]

example (a : Set ℕ) (h : a ≤ ∅) : a = ∅ := by grw [h]
example (a : Set ℕ) (h : a ≤ ∅) : ∅ = a := by grw [h]
example (a : Set ℕ) (h : .univ ≤ a) : a = .univ := by grw [← h]
example (a : Set ℕ) (h : .univ ≤ a) : .univ = a := by grw [← h]

section badGCongrLemma

def myId : Nat → Nat := id

/-
This lemma has a type class that can't be synthesized.
This test shows that the lemma can still be used by `grw`,
leaving extra goals in the tactic state.
-/
@[gcongr]
axiom myId_le_myId (a b : Nat) {α : Type} [LE α] : a ≤ b → myId a ≤ myId b

/--
error: unsolved goals
case α
a b : ℕ
h : a ≤ b
⊢ Type

case inst
a b : ℕ
h : a ≤ b
⊢ LE ?α✝
-/
#guard_msgs in
example (a b : Nat) : a ≤ b → myId a ≤ myId b := by
  intro h
  grw [h]

end badGCongrLemma

theorem NeZero.one_lt_add_one (n : Nat) [NeZero n] : 1 < n + 1 := by simp [Nat.pos_of_neZero]

-- This used to fail with an unknown free variable error,
-- because in the instance search for `NeZero (f i)`, `i` was out of scope.
example (f : Nat → Nat) (hf : ∀ x, NeZero (f x)) : ∀ i, 1 < (f i) + 1 := by
  grw [← NeZero.one_lt_add_one]
  intro; rfl

-- When rewriting under an instance binder, it can be used in type class search.
example : ∀ n, [NeZero n] → 1 < n + 1 := by
  grw [← NeZero.one_lt_add_one]
  intros; rfl

example : ∀ n, [NeZero n] → 1 < n + 1 := by
  grw [← NeZero.one_lt_add_one _]
  intros; rfl

/--
trace: n : ℕ
a✝ : NeZero n
⊢ NeZero n
-/
#guard_msgs in
example : ∀ n, [NeZero n] → 1 < n + 1 := by
  grw [← @NeZero.one_lt_add_one _ (by trace_state; infer_instance)]
  intros; rfl
