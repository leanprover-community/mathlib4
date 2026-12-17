/-
Copyright (c) 2018 Simon Hudon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Hudon, Johan Commelin
-/
module
import Mathlib.Tactic.WLOG
import Mathlib.Algebra.Ring.Nat

example {x y : ℕ} : True := by
  wlog h : x ≤ y
  · guard_hyp h :ₛ ¬x ≤ y
    guard_hyp this :ₛ ∀ {x y : ℕ}, x ≤ y → True -- `wlog` generalizes by default
    guard_target =ₛ True
    trivial
  · guard_hyp h :ₛ x ≤ y
    guard_target =ₛ True
    trivial

example {x y : ℕ} : True := by
  wlog! h : x ≤ y
  · guard_hyp h : y < x
    guard_hyp this :ₛ ∀ {x y : ℕ}, x ≤ y → True -- `wlog` generalizes by default
    guard_target =ₛ True
    trivial
  · guard_hyp h :ₛ x ≤ y
    guard_target =ₛ True
    trivial

example {x y : ℕ} : True := by
  wlog h : x ≤ y generalizing x with H
  · guard_hyp h : ¬x ≤ y
    guard_hyp H :ₛ ∀ {x : ℕ}, x ≤ y → True -- only `x` was generalized
    guard_target =ₛ True
    trivial
  · guard_hyp h :ₛ x ≤ y
    guard_target =ₛ True
    trivial

example {x y : ℕ} : True := by
  wlog! h : x ≤ y generalizing x with H
  · guard_hyp h : y < x
    guard_hyp H :ₛ ∀ {x : ℕ}, x ≤ y → True -- only `x` was generalized
    guard_target =ₛ True
    trivial
  · guard_hyp h :ₛ x ≤ y
    guard_target =ₛ True
    trivial

example {x y z : ℕ} : True := by
  wlog h : x ≤ y + z with H
  · guard_hyp h : ¬ x ≤ y + z
    guard_hyp H :ₛ ∀ {x y z : ℕ}, x ≤ y + z → True -- wlog-claim is named `H` instead of `this`
    guard_target =ₛ True
    trivial
  · guard_hyp h :ₛ x ≤ y + z
    guard_target =ₛ True
    trivial

example {x y z : ℕ} : True := by
  wlog! h : x ≤ y + z with H
  · guard_hyp h : y + z < x
    guard_hyp H :ₛ ∀ {x y z : ℕ}, x ≤ y + z → True -- wlog-claim is named `H` instead of `this`
    guard_target =ₛ True
    trivial
  · guard_hyp h :ₛ x ≤ y + z
    guard_target =ₛ True
    trivial

example : ∀ _ _ : ℕ, True := by
  intro x y
  wlog h : x ≤ y -- `wlog` finds new variables
  · trivial
  · trivial

example : ∀ _ _ : ℕ, True := by
  intro x y
  wlog! h : x ≤ y -- `wlog` finds new variables
  · trivial
  · trivial

example {x y : ℕ} : True := by
  wlog h : x ≤ y generalizing y x with H
  · guard_hyp h : ¬ x ≤ y
    guard_hyp H :ₛ ∀ {x y : ℕ}, x ≤ y → True -- order of ids in `generalizing` is ignored
    trivial
  · trivial

example {x y : ℕ} : True := by
  wlog! h : x ≤ y generalizing y x with H
  · guard_hyp h : y < x
    guard_hyp H :ₛ ∀ {x y : ℕ}, x ≤ y → True -- order of ids in `generalizing` is ignored
    trivial
  · trivial

-- metadata doesn't cause a problem
example (α : Type := ℕ) (x : Option α := none) (y : Option α := by exact 0) : True := by
  wlog h : x = y with H
  · guard_hyp h :ₛ ¬ x = y
    guard_hyp H :ₛ ∀ (α : Type), ∀ {x y : Option α}, x = y → True
    trivial
  · guard_hyp h :ₛ x = y
    guard_target =ₛ True
    trivial

-- metadata doesn't cause a problem
example (α : Type := ℕ) (x : Option α := none) (y : Option α := by exact 0) : True := by
  wlog! h : x = y with H
  · guard_hyp h :ₛ x ≠ y
    guard_hyp H :ₛ ∀ (α : Type), ∀ {x y : Option α}, x = y → True
    trivial
  · guard_hyp h :ₛ x = y
    guard_target =ₛ True
    trivial

-- inaccessible names work
example {x y : ℕ} : True := by
  wlog _ : x ≤ y
  case _ h => -- if these hypotheses weren't inaccessible, they wouldn't be renamed by `case`
    guard_hyp h :ₛ ¬x ≤ y
    guard_hyp this :ₛ ∀ {x y : ℕ}, x ≤ y → True
    guard_target =ₛ True
    trivial
  case _ h =>
    guard_hyp h :ₛ x ≤ y
    guard_target =ₛ True
    trivial

-- inaccessible names work
example {x y : ℕ} : True := by
  wlog! _ : x ≤ y
  case _ h => -- if these hypotheses weren't inaccessible, they wouldn't be renamed by `case`
    guard_hyp h : y < x
    guard_hyp this :ₛ ∀ {x y : ℕ}, x ≤ y → True
    guard_target =ₛ True
    trivial
  case _ h =>
    guard_hyp h :ₛ x ≤ y
    guard_target =ₛ True
    trivial

-- Handle ldecls properly:
example (x y : ℕ) : True := by
  let z := 0
  wlog hxy' : z ≤ y with H
  · trivial
  · trivial

-- Handle ldecls properly:
example (x y : ℕ) : True := by
  let z := 0
  wlog! hxy' : z ≤ y with H
  · trivial
  · trivial

-- Handle ldecls properly:
example (x y : ℕ) : True := by
  let z := 0
  wlog hxy' : x ≤ y with H
  · trivial
  · trivial

-- Handle ldecls properly:
example (x y : ℕ) : True := by
  let z := 0
  wlog! hxy' : x ≤ y with H
  · trivial
  · trivial

example (x y : ℕ) : True := by
  wlog! h : x = 0 ∨ y = 0
  · guard_hyp h :ₛ x ≠ 0 ∧ y ≠ 0
    trivial
  · trivial

example (x y : ℕ) : True := by
  wlog! h : x = 0 ∧ y = 0
  · guard_hyp h :ₛ x = 0 → y ≠ 0
    trivial
  · trivial

set_option push_neg.use_distrib true in
example (x y : ℕ) : True := by
  wlog! h : x = 0 ∧ y = 0
  · guard_hyp h :ₛ x ≠ 0 ∨ y ≠ 0
    trivial
  · trivial

example (x y : ℕ) : True := by
  wlog! +distrib h : x = 0 ∧ y = 0
  · guard_hyp h :ₛ x ≠ 0 ∨ y ≠ 0
    trivial
  · trivial

section Replacing

opaque A : ℕ → Prop
opaque B : ℕ → Prop
opaque C : ℕ → Prop
opaque S : (n : ℕ) → A n → Prop

example (n : ℕ) (_h : A n) (h' : B n) : True := by
  wlog h'' : C n generalizing n replacing _h
  · guard_hyp this :ₛ ∀ (n : ℕ), B n → C n → True
    guard_hyp _h : A n
    trivial
  · guard_hyp h'' : C n
    guard_hyp h' : B n
    fail_if_success have := _h
    trivial

example (n : ℕ) (_h : A n) (h' : B n) : True := by
  wlog! h'' : ¬C n generalizing n replacing _h with H
  · guard_hyp h'' : C n
    guard_hyp H :ₛ ∀ (n : ℕ), B n → ¬C n → True
    trivial
  · fail_if_success have := _h
    trivial

-- Forward dependencies are accounted for
example (n : ℕ) (h : A n) (_h' : S n h) : True := by
  wlog h'' : C n generalizing n replacing h
  · guard_hyp this :ₛ ∀ (n : ℕ), C n → True
    trivial
  · fail_if_success have := h
    fail_if_success have := _h'
    trivial

-- Can't replace something not generalized
/--
@ +2:41...42
error: Cannot replace `m`: it is not among the generalized hypotheses.
---
@ +2:43...44
error: Cannot replace `k`: it is not among the generalized hypotheses.
-/
#guard_msgs (positions := true) in
example (n m k : ℕ) : True := by
  wlog h : True generalizing n replacing m k
  all_goals trivial

/- If this worked, we'd have `this : ∀ (n : ℕ), S n h → True`, which can't be type-correct:
`h : A n` refers to the `n` in the local context, not the one bound by `∀ (n : ℕ)`. -/
/--
@ +2:44...45
error: Cannot replace `h`: the statement
  S n h → True
depends on it.
-/
#guard_msgs (positions := true) in
example (n : ℕ) (h : A n) : True := by
  wlog h'' : S n h generalizing n replacing h
  all_goals trivial

end Replacing
