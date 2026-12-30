/-
Copyright (c) 2020 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Patrick Massot, Alex Brodbelt
-/
module

public import Mathlib.Tactic.Group.Basic

/-!
# `group_nf` tactic

A tactic which uses `group` to rewrite expressions. This can be used non-terminally to normalize
group expressions in the goal such as `⊢ P (a * b * b⁻¹ * a)` ~> `⊢ P (a ^ 2)`. On an equation
between group expressions it also cancels the ends which the two sides share, such as
`⊢ a * b = a * c` ~> `⊢ b = c`.

This file also defines the `group` tactic, which tries `group1` and falls back to `group_nf`.
-/

public section

namespace Mathlib.Tactic.Group

open Lean Meta Mathlib Tactic AtomM Qq Elab.Tactic
open Mathlib.Tactic.Ring (rcℕ ringCompare)

meta section

variable {u : Lean.Level} {α : Q(Type u)} {gα : Q(Group $α)}
variable {G : Type*} [Group G] {a a₁ a₂ b b₁ b₂ p q : G}

namespace GroupNF

/-- Given two words `va, vb`, returns the longest prefix which they share. The prefix consists of
whole syllables while the two words agree. Where the first two syllables that differ, `x ^ e` and
`x ^ f`, have the same base, the prefix ends with one of them:

* the one with the shorter exponent: `x ^ e` if `f - e` has the sign of `e`, by `ExSum.sign`
  (if `e` and `f` have the same sign)
* the one which leaves the other word with an exponent of sign `leftoverSign`
  (if `e` and `f` have opposite signs)

For example:

* `commonPrefix leftoverSign (a * b * c) (a * b ^ 7 * d) = a * b`
* `commonPrefix leftoverSign (a ^ n * b) (a ^ (n + 1)) = a ^ n`
* `commonPrefix 1 (a * b) (a⁻¹ * b) = a⁻¹`
* `commonPrefix (-1) (a * b) (a⁻¹ * b) = a`
-/
def commonPrefix {a b : Q($α)} (leftoverSign : Int) :
    ExProd gα a → ExProd gα b → AtomM ((p : Q($α)) × ExProd gα p)
  | .mul vx ve va, .mul vy vf vb => do
    if vx.cmp vy != .eq then return ⟨_, .one⟩
    else if ve.cmp rcℕ ringCompare vf == .eq then
      let ⟨_, vp⟩ ← commonPrefix leftoverSign va vb
      return ⟨_, .mul vx ve vp⟩
    else
      let ⟨_, vd, _⟩ ← Mathlib.Tactic.Ring.Common.evalSub rcℤ rcℕ rℤ vf ve
      let first := if ve.sign != vf.sign then ve.sign != leftoverSign else vd.sign == ve.sign
      return if first then ⟨_, .mul vx ve .one⟩ else ⟨_, .mul vy vf .one⟩
  | _, _ => return ⟨_, .one⟩

/-- Evaluates `e` into a normalized representation as a word: `eval`, then every step in `steps`.
The word is not cleaned up; `evalExpr` and `cancelSharedEnds` do that once, at the end. -/
def normalise (e : Q($α)) : AtomM ((b : Q($α)) × ExProd gα b × Q($e = $b)) := do
  -- `group_nf` shows the full normal form, so every step runs
  let ⟨_, va, pa⟩ ← eval (gα := gα) e
  let mut r : (b : Q($α)) × ExProd gα b × Q($e = $b) := ⟨_, va, pa⟩
  for (stage, step) in steps (gα := gα) do
    let ⟨_, vb, pb⟩ := r
    let ⟨c, vc, pc⟩ ← withTraceStep stage (ppWord vb) (step vb)
    r := ⟨c, vc, q(Eq.trans $pb $pc)⟩
  return r

@[to_additive add_cancel_ends]
theorem cancel_ends (ha₁ : p * a = a₁) (hb₁ : p * b = b₁)
    (ha₂ : a₁ * q = a₂) (hb₂ : b₁ * q = b₂) : (a = b) = (a₂ = b₂) := by
  subst ha₁ hb₁ ha₂ hb₂; simp

/-- Given an equation `e₁ = e₂` in a group, normalises both sides by `normalise`, cancels the ends
which they share, and cleans up each remaining side once. This is the step which `group_nf` has in
addition to those of `ring_nf`; `evalExpr` runs it on the goal only.

* `(p * a = p * b) = (a = b)` (for `p` the shared prefix, by `commonPrefix`)
* `(a * q = b * q) = (a = b)` (for `q` the shared suffix, found as the prefix which the inverses
  share)
* `(a = a) = True`

A run of syllables which is moved across the equation is left with a positive exponent. For
example:

* `(a * b = a * c) = (b = c)`
* `(a * c = a⁻¹ * d) = (a ^ 2 * c = d)`
* `((a * b) ^ 3 * b⁻¹ = (a * b) ^ 2 * a) = True`
-/
def cancelSharedEnds (gα : Q(Group $α)) (e₁ e₂ : Q($α)) : AtomM Simp.Result := do
  let ⟨a, va, pa⟩ ← normalise (gα := gα) e₁
  let ⟨b, vb, pb⟩ ← normalise (gα := gα) e₂
  -- `True` if the two words agree, otherwise the equation between their clean forms
  let cleanOrTrue {a₂ b₂ : Q($α)} (va₂ : ExProd gα a₂) (vb₂ : ExProd gα b₂)
      (p : Q(($e₁ = $e₂) = ($a₂ = $b₂))) : AtomM Simp.Result := do
    if va₂.cmp vb₂ == .eq then
      have : $a₂ =Q $b₂ := ⟨⟩
      return { expr := q(True), proof? := q(Eq.trans $p (eq_self $a₂)) }
    let ⟨a₃, pa₃⟩ ← va₂.cleanup
    let ⟨b₃, pb₃⟩ ← vb₂.cleanup
    return { expr := q($a₃ = $b₃), proof? := q(Eq.trans $p (congr (congrArg Eq $pa₃) $pb₃)) }
  let p₀ : Q(($e₁ = $e₂) = ($a = $b)) := q(congr (congrArg Eq $pa) $pb)
  if va.cmp vb == .eq then return ← cleanOrTrue va vb p₀
  let ⟨_, vp⟩ ← commonPrefix 1 va vb
  let ⟨_, vpi, _⟩ ← evalInv vp
  let ⟨_, va₁, pa₁⟩ ← evalMul vpi va
  let ⟨_, vb₁, pb₁⟩ ← evalMul vpi vb
  let ⟨_, vai, _⟩ ← evalInv va₁
  let ⟨_, vbi, _⟩ ← evalInv vb₁
  let ⟨_, vq⟩ ← commonPrefix (-1) vai vbi
  -- nothing shared: each side as `evalExpr` leaves it, without a proof if it is unchanged
  if vp matches .one && vq matches .one then
    let cleanSide {e a : Q($α)} (va : ExProd gα a) (pa : Q($e = $a)) : AtomM Simp.Result := do
      let ⟨c, pc⟩ ← va.cleanup
      return if c == e then { expr := e } else { expr := c, proof? := q(Eq.trans $pa $pc) }
    return ← Simp.mkCongr (← Simp.mkCongrArg q(@Eq $α) (← cleanSide va pa)) (← cleanSide vb pb)
  let ⟨_, va₂, pa₂⟩ ← evalMul va₁ vq
  let ⟨_, vb₂, pb₂⟩ ← evalMul vb₁ vq
  cleanOrTrue va₂ vb₂ q(Eq.trans $p₀ (cancel_ends $pa₁ $pb₁ $pa₂ $pb₂))

/--
Evaluates an expression `e` into a normalized representation as a word, by `normalise`, and then
`ExProd.cleanup`. If `e` is `goal`, the goal `group_nf` rewrites, and an equation in a group with a
product, a quotient, a power or an inverse on one side, its two sides are evaluated together by
`cancelSharedEnds`. An equation inside the goal does not have its ends cancelled.

This is a variant of `Mathlib.Tactic.Group.eval`, the main driver of the `group` tactic.
It differs in
* operating on `Expr` (input) and `Simp.Result` (output), rather than typed `Qq` versions of these;
* failing if the expression `e` is not a product, a quotient, a power or an inverse, which `eval`
  would treat as an atom, so that `group_nf` recurses into it instead.
-/
def evalExpr (goal e : Expr) : AtomM Simp.Result := do
  let isGoal := e == goal
  let e ← withReducible <| whnf e
  let isGroupOp (e : Expr) : Bool := match e.getAppFn with
    | .const n _ => n ∈ [``HMul.hMul, ``Mul.mul, ``HDiv.hDiv, ``Div.div, ``HPow.hPow, ``Pow.pow,
        ``Inv.inv]
    | _ => false
  if isGoal then
    if let some (α, e₁, e₂) := e.eq? then
      -- between two atoms there is nothing to cancel, and `group_nf` recurses into them
      guard (isGroupOp e₁ || isGroupOp e₂)
      let ⟨v, α⟩ ← getLevelQ' α
      have α : Q(Type v) := α
      let .some gα ← trySynthInstanceQ q(Group $α) | failure
      have e₁ : Q($α) := e₁; have e₂ : Q($α) := e₂
      return ← cancelSharedEnds gα e₁ e₂
  guard (isGroupOp e)
  let ⟨_, α, e⟩ ← inferTypeQ' e
  let gα ← synthInstanceQ q(Group $α)
  let ⟨_, vb, pb⟩ ← normalise (gα := gα) e
  let ⟨c, pc⟩ ← vb.cleanup
  pure { expr := c, proof? := q(Eq.trans $pb $pc) }

open Parser.Tactic in
/--
`group_nf` simplifies expressions in the language of groups,
which rewrites all group expressions into a normal form, allowing variables in the exponents.
On an equation between group expressions it also cancels the ends which the two sides share,
and it closes a goal whose two sides then agree.

See also the `group` tactic for solving a goal which is an equation in the language of groups.

* `group_nf at l1 l2 ...` can be used to rewrite at the given locations.

Examples:
This can be used non-terminally to normalize group expressions in the goal such as
`⊢ P (a * b * b⁻¹ * a)` ~> `⊢ P (a ^ 2)`, and to cancel the shared ends of an equation such as
`⊢ a * b = a * c` ~> `⊢ b = c`.
-/
elab (name := groupNF) "group_nf" loc:(location)? : tactic => do
  let loc := (loc.map expandLocation).getD (.targets #[] true)
  let s ← IO.mkRef {}
  transformAtLocation
    (fun e ↦ AtomM.recurse s {} (wellBehavedDischarge := true) (evalExpr e) pure e) "group_nf" loc

end GroupNF

/-! ## `group` -/

/--
`group` solves equations in *groups*, allowing for variables in the exponent.
If `group` cannot close the goal, `group_nf` will be suggested, which leaves the two normal forms.
See also `group1`, which fails if it cannot close the goal.

* `set_option trace.Tactic.group true` shows the two sides after each step of the normalisation,
  and inside a step the rotations of each base, with the least rotation and its conjugator, and
  each copy that is moved.
  `set_option trace.Tactic.group.detail true` adds the calls to `eval` and `evalPow`.

Examples:
```
example (a b c : G) : (a * b)⁻¹ * a * b * c = c := by group
example (a b : G) (n : ℤ) : (a * b) ^ n * b⁻¹ = (a * b) ^ (n - 1) * a := by group
example (a b : G) (n : ℤ) : (b * a) ^ n = b * (a * b) ^ n * b⁻¹ := by group
example (a b : G) (k : ℕ) : a ^ (k + 1) * b = a ^ k * a * b := by group
example (a b c : G) (h : b = c) : a * b = a * c := by group; exact h -- suggests group_nf
```
-/
macro (name := group) "group" : tactic =>
  `(tactic| first | group1 | try_this group_nf
  "\n\nThe `group` tactic failed to close the goal. Use `group_nf` to obtain a normal form.")

end

end Mathlib.Tactic.Group

/-!
We register `group` with the `hint` tactic.
-/

register_hint 900 group
