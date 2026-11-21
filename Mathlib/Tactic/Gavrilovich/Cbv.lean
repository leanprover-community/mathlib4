/-
Copyright (c) 2026 Robert Maxton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Maxton
-/
module

public import Mathlib.Tactic.Gavrilovich.Elab.Full
public import Mathlib.Topology.Gavrilovich.Sierpinski

/-!
# `cbv` on points of Gavrilovich spaces

`cbv` evaluates an `if` by evaluating its `Decidable` instance, unless the condition itself reduces
to `True` or `False`. Neither works out of the box for conditions about points:
* the instance is often classical (e.g. in `IsOpen.indicatorHom`, which unfolds to
  `if x ∈ U then pt(T) else pt(F)`), so the condition has to reduce;
* but `cbv` can't reduce `pt(a) = pt(b)` or `(pt(a), pt(b)) = (pt(c), pt(d))` (equality is an
  inductive type), nor the `ReflTransGen` that `pt(a) ≤ pt(b)` unfolds to, nor `pt(a) ⤳ pt(b)`
  (which unfolds to a statement about filters).

The `cbv` simprocs here evaluate these conditions:
* `Space.cbvEqPt`: `p = q` for literal points `p`, `q` (`pt(o)`, i.e. `Space.mk k _` or the
  constructor `⟨⟨k, _⟩⟩` that `cbv` unfolds it to) to `True` or `False`, by comparing indices;
* `Space.cbvProdMkEq`: `(a, b) = (c, d)` to `a = c ∧ b = d`, which `cbv` then evaluates left to
  right (points of `X ⊗ Y` are pairs);
* `Space.cbvReflTransGen`: `ReflTransGen (fun a b ↦ (a, b) ∈ E) i j`, for literals `E`, `i`, `j`,
  to `True` or `False`, by evaluating `reach` in the kernel. This is what `cbv` unfolds `p ≤ q`
  (and so `p < q`) to;
* `Space.cbvSpecializesPt`: `p ⤳ q` for literal points to `q ≤ p`.

They fire in the `cbv_eval` phase, after `cbv` has evaluated the arguments (so `f pt(a) = pt(b)`
is decided once `f pt(a)` has been evaluated to a point), but before it unfolds the head.

`cbvIndicatorHom` rewrites `hU.indicatorHom x` to `if x ∈ U then pt(T) else pt(F)` before `cbv`
unfolds it. This is faster (it skips unfolding a homeomorphism), but it is mainly a workaround for
a bug in `cbv` (Lean v4.35.0-rc4): unfolded, `hU.indicatorHom x` is
`(fun p ↦ if p then pt(T) else pt(F)) (x ∈ U)`, and `cbv` evaluates the argument to `True` or
`False` before beta-reducing. The builtin `simpIteCbv` then sees `if False then …`, and justifies
it with `mkApp3 ite_false α a b`, forgetting the `Decidable False` argument of `ite_false`: the
kernel rejects the proof. Rewritten first, the condition is evaluated by `simpIteCbv` itself, which
takes the (correct) `ite_eq_right_of_eq_false` path. The same bug hits any
`(fun p ↦ if p then a else b) c` with `c` evaluating to `True` or `False`.
-/

public section

universe u

namespace Gavrilovich
open Relation

variable {α : Type} {L : List (List α)} {E : List (ℕ × ℕ)}

/-- Points with different indices are different. Used by `Space.cbvEqPt`, with `h` proved by
`Eq.refl false` (so the indices are compared by the kernel). -/
theorem Space.eq_eq_false_of_idx {x y : Space.{u} L E}
    (h : Nat.beq (Pts.idx x).val (Pts.idx y).val = false) : (x = y) = False :=
  eq_false fun e =>
    Nat.ne_of_beq_eq_false h (congrArg (fun z : Space.{u} L E => (Pts.idx z).val) e)

/-- Used by `Space.cbvReflTransGen`, with `h` proved by `Eq.refl true`. -/
theorem reflTransGen_eq_true_of_reach {i j : ℕ}
    (h : decide (j ∈ reach (E.length + 1) E [i]) = true) :
    ReflTransGen (fun a b => (a, b) ∈ E) i j = True :=
  eq_true (mem_reach_iff.mp (of_decide_eq_true h))

/-- Used by `Space.cbvReflTransGen`, with `h` proved by `Eq.refl false`. -/
theorem reflTransGen_eq_false_of_reach {i j : ℕ}
    (h : decide (j ∈ reach (E.length + 1) E [i]) = false) :
    ReflTransGen (fun a b => (a, b) ∈ E) i j = False :=
  eq_false fun hr => of_decide_eq_false h (mem_reach_iff.mpr hr)

/-- Used by `Space.cbvSpecializesPt`. -/
theorem Space.specializes_eq_le {x y : Space.{u} L E} : (x ⤳ y) = (y ≤ x) :=
  propext Topology.IsUpperSet.specializes_iff_le

end Gavrilovich

end

public meta section

namespace Mathlib.Tactic.Gavrilovich.Space
open _root_.Gavrilovich _root_.Gavrilovich.Space
open Lean Meta Sym

/-- `cbv` decides `p = q` for literal points `p`, `q` of a space, by comparing their indices. -/
cbv_simproc cbv_eval _root_.Gavrilovich.Space.cbvEqPt (@Eq _ _ _) := fun e => do
  let_expr f@Eq T x y := e | return .rfl
  let some (us, α, L, E, m) ← ptLit? x | return .rfl
  let some (_, _, _, _, n) ← ptLit? y | return .rfl
  if m == n then
    -- `x` and `y` are defeq: they differ at most in proofs and in how the index is written
    return .step (← getTrueExpr) (mkApp2 (mkConst ``eq_self f.constLevels!) T x) (done := true)
  else
    let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
    return .step (← getFalseExpr) (mkApp6 (mkConst ``eq_eq_false_of_idx us) α L E x y h)
      (done := true)

/-- `cbv` rewrites `(a, b) = (c, d)` to `a = c ∧ b = d`, so that it can evaluate the components
(e.g. the points of `X ⊗ Y`, which are pairs).

The pattern is `@Eq _ _ _`, not `@Eq _ (Prod.mk _ _) (Prod.mk _ _)`: the latter would only match
equalities at a type that is syntactically a product, and not at `↑(X ⊗ Y)`, say. -/
cbv_simproc cbv_eval _root_.Gavrilovich.Space.cbvProdMkEq (@Eq _ _ _) := fun e => do
  let_expr Eq _ x y := e | return .rfl
  let_expr f@Prod.mk α β a b := x | return .rfl
  let_expr Prod.mk _ _ c d := y | return .rfl
  let [u, v] := f.constLevels! | return .rfl
  let e' ← share <|
    mkAnd (mkApp3 (mkConst ``Eq [.succ u]) α a c) (mkApp3 (mkConst ``Eq [.succ v]) β b d)
  return .step e' (mkApp6 (mkConst ``Prod.mk.injEq [u, v]) α β a b c d)

/-- The list `E` in a relation `fun a b ↦ (a, b) ∈ E`. -/
def edgeList? (r : Expr) : Option Expr := do
  let .lam _ _ (.lam _ _ body _) _ := r | none
  let_expr Membership.mem _ _ _ E ab := body | none
  let_expr Prod.mk _ _ a b := ab | none
  guard (a == .bvar 1 && b == .bvar 0 && !E.hasLooseBVars)
  return E

/-- `cbv` decides `ReflTransGen (fun a b ↦ (a, b) ∈ E) i j`, which is what `p ≤ q` (and `p < q`)
unfolds to for points `p`, `q` of a space, when `E`, `i` and `j` are literals: it evaluates
`decide (j ∈ reach (E.length + 1) E [i])` in the kernel (`mem_reach_iff`). -/
cbv_simproc cbv_eval _root_.Gavrilovich.Space.cbvReflTransGen
    (@Relation.ReflTransGen _ _ _ _) := fun e => do
  let_expr Relation.ReflTransGen T r i j := e | return .rfl
  let_expr Nat := T | return .rfl
  let some E := edgeList? r | return .rfl
  let some _ := E.listLit? | return .rfl
  unless (← natVal? i).isSome && (← natVal? j).isSome do return .rfl
  -- the `decide …` in the hypothesis of the lemma
  let ty ← inferType (mkApp3 (mkConst ``reflTransGen_eq_true_of_reach) E i j)
  let some (_, d, _) := ty.bindingDomain!.eq? | return .rfl
  let b ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) d)
  let (lem, val) ← match_expr b with
    | Bool.true => pure (``reflTransGen_eq_true_of_reach, ← getTrueExpr)
    | Bool.false => pure (``reflTransGen_eq_false_of_reach, ← getFalseExpr)
    | _ => return .rfl
  let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) b
  return .step val (mkApp4 (mkConst lem) E i j h) (done := true)

/-- `cbv` rewrites `p ⤳ q` to `q ≤ p` for literal points `p`, `q` of a space (instead of unfolding
`Specializes` to a statement about filters), which it then evaluates (`cbvReflTransGen`). -/
cbv_simproc cbv_eval _root_.Gavrilovich.Space.cbvSpecializesPt (@Specializes _ _ _ _) := fun e => do
  let_expr Specializes _ _ x y := e | return .rfl
  let some (us, α, L, E, _) ← ptLit? x | return .rfl
  let some _ ← ptLit? y | return .rfl
  let pf := mkApp5 (mkConst ``specializes_eq_le us) α L E x y
  let some (_, _, rhs) := (← inferType pf).eq? | return .rfl
  return .step (← share rhs) pf

/-- `cbv` rewrites `hU.indicatorHom x` (for `IsOpen` and `IsClosed`) to
`if x ∈ U then pt(T) else pt(F)` (resp. the other way around) before unfolding it; see the module
docstring for why. -/
cbv_simproc ↓ _root_.Gavrilovich.Space.cbvIndicatorHom (DFunLike.coe _ _) := fun e => do
  let_expr DFunLike.coe _ _ _ _ g x := e | return .rfl
  -- `g` is `TopCat.Hom.hom f` or `ConcreteCategory.hom f`, with `f` the last argument
  unless g.isAppOf ``TopCat.Hom.hom || g.isAppOf ``CategoryTheory.ConcreteCategory.hom do
    return .rfl
  let f := g.appArg!
  let lem ← match f.getAppFn.constName? with
    | some ``IsOpen.indicatorHom => pure ``IsOpen.indicatorHom_apply
    | some ``IsClosed.indicatorHom => pure ``IsClosed.indicatorHom_apply
    | _ => return .rfl
  unless f.getAppNumArgs == 3 && !x.hasLooseBVars do return .rfl
  let pf := mkAppN (mkConst lem f.getAppFn.constLevels!) (f.getAppArgs.push x)
  let some (_, _, rhs) := (← inferType pf).eq? | return .rfl
  return .step (← share (← unfoldReducible rhs)) pf

end Mathlib.Tactic.Gavrilovich.Space

end
