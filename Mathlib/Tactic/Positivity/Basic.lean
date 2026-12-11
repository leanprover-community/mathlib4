/-
Copyright (c) 2022 Mario Carneiro, Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Heather Macbeth, Yaël Dillies
-/
module

public meta import Qq
public import Mathlib.Algebra.Order.Group.PosPart  -- shake: keep (Qq dependency)
public import Mathlib.Algebra.Order.Hom.Basic
public import Mathlib.Algebra.Order.Ring.Basic  -- shake: keep (Qq dependency)
public import Mathlib.Data.Int.CharZero  -- shake: keep (Qq dependency)
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.Nat.Factorial.Basic  -- shake: keep (Qq dependency)
public import Mathlib.Data.PNat.Defs  -- shake: keep (Qq dependency)
public import Mathlib.Tactic.Positivity.Core

/-!
# `positivity` core extensions

This file sets up the basic `positivity` extensions tagged with the `@[positivity]` attribute.
-/

public meta section

variable {α : Type*}

namespace Mathlib.Meta.Positivity
open Lean Meta Qq Function

section ite
variable [Zero α] (p : Prop) [Decidable p] {a b : α}

lemma ite_pos [LT α] (ha : 0 < a) (hb : 0 < b) : 0 < ite p a b := by
  by_cases p <;> simp [*]

lemma ite_nonneg [LE α] (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ ite p a b := by
  by_cases p <;> simp [*]

lemma ite_lt_zero [LT α] (ha : a < 0) (hb : b < 0) : ite p a b < 0 := by
  by_cases p <;> simp [*]

lemma ite_nonpos [LE α] (ha : a ≤ 0) (hb : b ≤ 0) : ite p a b ≤ 0 := by
  by_cases p <;> simp [*]

lemma ite_nonneg_of_pos_of_nonneg [Preorder α] (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ ite p a b :=
  ite_nonneg _ ha.le hb

lemma ite_nonneg_of_nonneg_of_pos [Preorder α] (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ ite p a b :=
  ite_nonneg _ ha hb.le

lemma ite_ne_zero (ha : a ≠ 0) (hb : b ≠ 0) : ite p a b ≠ 0 := by by_cases p <;> simp [*]

lemma ite_ne_zero_of_pos_of_ne_zero [Preorder α] (ha : 0 < a) (hb : b ≠ 0) :
    ite p a b ≠ 0 :=
  ite_ne_zero _ ha.ne' hb

lemma ite_ne_zero_of_ne_zero_of_pos [Preorder α] (ha : a ≠ 0) (hb : 0 < b) :
    ite p a b ≠ 0 :=
  ite_ne_zero _ ha hb.ne'

end ite

/-- Combine a list of `positivity` results about the same expression with
`Strictness.combine`. -/
def combineAll {u : Level} {α : Q(Type u)} {zα : Q(Zero $α)} {e : Q($α)} {pα?}
    (rs : List (Strictness zα e pα?)) : Strictness zα e pα? :=
  rs.foldl Strictness.combine .none

/-- The `positivity` extension which identifies expressions of the form `ite p a b`,
such that `positivity` successfully recognises both `a` and `b`. -/
@[positivity ite _ _ _] def evalIte : PositivityExt where eval {u α} zα pα? e := do
  let .app (.app (.app (.app f (p : Q(Prop))) (_ : Q(Decidable $p))) (a : Q($α))) (b : Q($α))
    ← whnf e | throwError "not ite"
  haveI' : $e =Q ite $p $a $b := ⟨⟩
  let goal ← getGoal
  let ra ← core zα pα? a goal; let rb ← core zα pα? b goal
  guard <|← withNewMCtxDepth <| isDefEq f q(ite (α := $α))
  id <| match pα? with
  | none =>
    match ra.toNonzero, rb.toNonzero with
    | some pa, some pb => pure (.nonzero q(ite_ne_zero $p $pa $pb))
    | _, _ => pure .none
  | some pα => do
    pure <| combineAll (e := e) (pα? := some pα) [
      match ra.toPositive, rb.toPositive with
      | some pa, some pb => .positive q(ite_pos $p $pa $pb)
      | _, _ => .none,
      match ra.toNegative, rb.toNegative with
      | some pa, some pb => .negative q(ite_lt_zero $p $pa $pb)
      | _, _ => .none,
      match ra.toNonneg, rb.toNonneg with
      | some pa, some pb => .nonnegative q(ite_nonneg $p $pa $pb)
      | _, _ => .none,
      match ra.toNonpos, rb.toNonpos with
      | some pa, some pb => .nonpositive q(ite_nonpos $p $pa $pb)
      | _, _ => .none,
      match ra.toNonzero, rb.toNonzero with
      | some pa, some pb => .nonzero q(ite_ne_zero $p $pa $pb)
      | _, _ => .none]

section LinearOrder
variable {R : Type*} [LinearOrder R] {a b c : R}

lemma le_min_of_lt_of_le (ha : a < b) (hb : a ≤ c) : a ≤ min b c := le_min ha.le hb
lemma le_min_of_le_of_lt (ha : a ≤ b) (hb : a < c) : a ≤ min b c := le_min ha hb.le
lemma min_ne (ha : a ≠ c) (hb : b ≠ c) : min a b ≠ c := by grind

lemma min_ne_of_ne_of_lt (ha : a ≠ c) (hb : c < b) : min a b ≠ c := min_ne ha hb.ne'
lemma min_ne_of_lt_of_ne (ha : c < a) (hb : b ≠ c) : min a b ≠ c := min_ne ha.ne' hb

lemma max_ne (ha : a ≠ c) (hb : b ≠ c) : max a b ≠ c := by grind

end LinearOrder

/-- The `positivity` extension which identifies expressions of the form `min a b`,
such that `positivity` successfully recognises `a` and/or `b`. The minimum is negative
(resp. nonpositive) if one of `a` and `b` is, and it is positive (resp. nonnegative, nonzero)
if both `a` and `b` are. -/
@[positivity min _ _] def evalMin : PositivityExt where eval {u α} zα pα? e := do
  let .app (.app (f : Q($α → $α → $α)) (a : Q($α))) (b : Q($α)) ← whnf e | throwError "not min"
  let _e_eq : $e =Q $f $a $b := ⟨⟩
  let _a ← synthInstanceQ q(LinearOrder $α)
  let ⟨_f_eq⟩ ← withNewMCtxDepth <| assertDefEqQ q($f) q(min)
  let goal ← getGoal
  id <| match pα? with
  | none => do
    let some pa := (← core zα none a).toNonzero | pure .none
    let some pb := (← core zα none b).toNonzero | pure .none
    pure (.nonzero q(min_ne $pa $pb))
  | some pα => do
    assumeInstancesCommute
    let ra ← catchNone <| core zα pα a goal
    -- If `a < 0`, then we do not need to look at `b`.
    let fromA : Strictness zα e pα := combineAll (pα? := some pα) [
      match ra.toNegative with | some pa => .negative q(min_lt_of_left_lt $pa) | _ => .none,
      match ra.toNonpos with | some pa => .nonpositive q(min_le_of_left_le $pa) | _ => .none]
    orElse fromA do
      let rb ← catchNone <| core zα pα b goal
      pure <| combineAll (e := e) (pα? := some pα) [
        match rb.toNegative with | some pb => .negative q(min_lt_of_right_lt $pb) | _ => .none,
        match ra.toPositive, rb.toPositive with
        | some pa, some pb => .positive q(lt_min $pa $pb)
        | _, _ => .none,
        match rb.toNonpos with | some pb => .nonpositive q(min_le_of_right_le $pb) | _ => .none,
        match ra.toNonneg, rb.toNonneg with
        | some pa, some pb => .nonnegative q(le_min $pa $pb)
        | _, _ => .none,
        match ra.toNonzero, rb.toNonzero with
        | some pa, some pb => .nonzero q(min_ne $pa $pb)
        | _, _ => .none]

/-- Extension for the `max` operator. The `max` of two numbers is nonnegative (resp. positive) if at
least one is nonnegative (resp. positive), and negative (resp. nonpositive, nonzero) if both are
negative (resp. nonpositive, nonzero). -/
@[positivity max _ _] def evalMax : PositivityExt where eval {u α} zα pα? e := do
  let .app (.app (f : Q($α → $α → $α)) (a : Q($α))) (b : Q($α)) ← whnf e | throwError "not max"
  let _e_eq : $e =Q $f $a $b := ⟨⟩
  let _a ← synthInstanceQ q(LinearOrder $α)
  let ⟨_f_eq⟩ ← withNewMCtxDepth <| assertDefEqQ q($f) q(max)
  let goal ← getGoal
  id <| match pα? with
  | none => do
    let some pa := (← core zα none a).toNonzero | pure .none
    let some pb := (← core zα none b).toNonzero | pure .none
    pure (.nonzero q(max_ne $pa $pb))
  | some pα => do
    assumeInstancesCommute
    let ra ← catchNone <| core zα pα a goal
    -- If `0 < a`, then we do not need to look at `b`.
    let fromA : Strictness zα e pα := combineAll (pα? := some pα) [
      match ra.toPositive with | some pa => .positive q(lt_max_of_lt_left $pa) | _ => .none,
      match ra.toNonneg with | some pa => .nonnegative q(le_max_of_le_left $pa) | _ => .none]
    orElse fromA do
      let rb ← catchNone <| core zα pα b goal
      pure <| combineAll (e := e) (pα? := some pα) [
        match rb.toPositive with | some pb => .positive q(lt_max_of_lt_right $pb) | _ => .none,
        match ra.toNegative, rb.toNegative with
        | some pa, some pb => .negative q(max_lt $pa $pb)
        | _, _ => .none,
        match rb.toNonneg with | some pb => .nonnegative q(le_max_of_le_right $pb) | _ => .none,
        match ra.toNonpos, rb.toNonpos with
        | some pa, some pb => .nonpositive q(max_le $pa $pb)
        | _, _ => .none,
        match ra.toNonzero, rb.toNonzero with
        | some pa, some pb => .nonzero q(max_ne $pa $pb)
        | _, _ => .none]

/-- The `positivity` extension which identifies expressions of the form `a + b`,
such that `positivity` successfully recognises both `a` and `b`.

If the goal is `0 < a + b`, then it first asks whether `0 < a`. If so, then it only needs to know
that `0 ≤ b`, otherwise it asks whether `0 < b`. -/
@[positivity _ + _] def evalAdd : PositivityExt where eval {u α} zα pα? e :=
  match pα? with | none => pure .none | some pα => do
  let .app (.app (f : Q($α → $α → $α)) (a : Q($α))) (b : Q($α)) ← whnf e | throwError "not +"
  let _e_eq : $e =Q $f $a $b := ⟨⟩
  let _a ← synthInstanceQ q(AddZeroClass $α)
  assumeInstancesCommute
  let ⟨_f_eq⟩ ← withNewMCtxDepth <| assertDefEqQ q($f) q(HAdd.hAdd)
  let goal ← getGoal
  let ra ← core zα pα a (if goal == .nonzero then .unknown else goal)
  -- What we need to know about `b`, given what we know about `a`.
  let goalB : Goal := match ra with
    | .positive _ => .nonnegative
    | .nonnegative _ => if goal == .nonnegative then .nonnegative else .positive
    | .negative _ => .nonpositive
    | .nonpositive _ => if goal == .nonpositive then .nonpositive else .negative
    | _ => .unknown
  if goalB == .unknown then failure
  let rb ← core zα pα b goalB
  match ra, rb with
  | .positive pa, .positive pb =>
    let _a ← synthInstanceQ q(AddLeftMono $α)
    pure (.positive q(add_pos' $pa $pb))
  | .positive pa, .nonnegative pb =>
    let _a ← synthInstanceQ q(AddLeftMono $α)
    pure (.positive q(add_pos_of_pos_of_nonneg $pa $pb))
  | .nonnegative pa, .positive pb =>
    let _a ← synthInstanceQ q(AddRightMono $α)
    pure (.positive q(Right.add_pos_of_nonneg_of_pos $pa $pb))
  | .nonnegative pa, .nonnegative pb =>
    let _a ← synthInstanceQ q(AddLeftMono $α)
    pure (.nonnegative q(add_nonneg $pa $pb))
  | .negative pa, .negative pb =>
    let _a ← synthInstanceQ q(AddLeftStrictMono $α)
    pure (.negative q(add_neg $pa $pb))
  | .negative pa, .nonpositive pb =>
    let _a ← synthInstanceQ q(AddLeftMono $α)
    pure (.negative q(add_neg_of_neg_of_nonpos $pa $pb))
  | .nonpositive pa, .negative pb =>
    let _a ← synthInstanceQ q(AddLeftStrictMono $α)
    pure (.negative q(add_neg_of_nonpos_of_neg $pa $pb))
  | .nonpositive pa, .nonpositive pb =>
    let _a ← synthInstanceQ q(AddLeftMono $α)
    pure (.nonpositive q(add_nonpos $pa $pb))
  | _, _ => failure

section neg
variable [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α] {a b : α}

lemma sub_pos_of_pos_of_nonpos (ha : 0 < a) (hb : b ≤ 0) : 0 < a - b :=
  sub_pos.2 (hb.trans_lt ha)
lemma sub_pos_of_nonneg_of_neg (ha : 0 ≤ a) (hb : b < 0) : 0 < a - b :=
  sub_pos.2 (hb.trans_le ha)
lemma sub_nonneg_of_nonneg_of_nonpos (ha : 0 ≤ a) (hb : b ≤ 0) : 0 ≤ a - b :=
  sub_nonneg.2 (hb.trans ha)
lemma sub_neg_of_neg_of_nonneg (ha : a < 0) (hb : 0 ≤ b) : a - b < 0 :=
  sub_neg.2 (ha.trans_le hb)
lemma sub_neg_of_nonpos_of_pos (ha : a ≤ 0) (hb : 0 < b) : a - b < 0 :=
  sub_neg.2 (ha.trans_lt hb)
lemma sub_nonpos_of_nonpos_of_nonneg (ha : a ≤ 0) (hb : 0 ≤ b) : a - b ≤ 0 :=
  sub_nonpos.2 (ha.trans hb)

end neg

/-- The `positivity` extension which identifies expressions of the form `-a`. -/
@[positivity -_] def evalNeg : PositivityExt where eval {u α} zα pα? e := do
  let .app (f : Q($α → $α)) (a : Q($α)) ← whnf e | throwError "not -"
  let _e_eq : $e =Q $f $a := ⟨⟩
  id <| match pα? with
  | none => do
    let _a ← synthInstanceQ q(SubtractionMonoid $α)
    let ⟨_f_eq⟩ ← withNewMCtxDepth <| assertDefEqQ q($f) q(Neg.neg)
    let some pa := (← core zα none a).toNonzero | pure .none
    assumeInstancesCommute
    pure (.nonzero q(neg_ne_zero.mpr $pa))
  | some pα => do
    let _a ← synthInstanceQ q(AddCommGroup $α)
    let _a ← synthInstanceQ q(IsOrderedAddMonoid $α)
    let ⟨_f_eq⟩ ← withNewMCtxDepth <| assertDefEqQ q($f) q(Neg.neg)
    assumeInstancesCommute
    match ← core zα pα a (← getGoal).neg with
    | .positive pa => pure (.negative q(neg_neg_of_pos $pa))
    | .nonnegative pa => pure (.nonpositive q(neg_nonpos_of_nonneg $pa))
    | .negative pa => pure (.positive q(neg_pos_of_neg $pa))
    | .nonpositive pa => pure (.nonnegative q(neg_nonneg_of_nonpos $pa))
    | .nonzero pa => pure (.nonzero q(neg_ne_zero.mpr $pa))
    | .none => pure .none

/-- The `positivity` extension which identifies expressions of the form `a - b`,
such that there is a local hypothesis `b < a`, `b ≤ a`, `a ≠ b` or `b ≠ a`, or such that
`positivity` can determine the signs of `a` and `b`, e.g. `0 < a` and `b ≤ 0`. -/
@[positivity _ - _] def evalSub : PositivityExt where eval {u α} zα pα? e := do
  let .app (.app (f : Q($α → $α → $α)) (a : Q($α))) (b : Q($α)) ← whnf e | throwError "not -"
  let _e_eq : $e =Q $f $a $b := ⟨⟩
  let _a ← synthInstanceQ q(AddGroup $α)
  assumeInstancesCommute
  let ⟨_f_eq⟩ ← withNewMCtxDepth <| assertDefEqQ q($f) q(HSub.hSub)
  id <|
  match pα? with
  | some pα => do
    let mut result := .none
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        have e' : Q(Prop) := decl.type
        have p : Q($e') := .fvar decl.fvarId
        result ← orElse result do
          match e' with
          | ~q(@LE.le.{u} $β $le $lo $hi) =>
            let .defEq (_ : $α =Q $β) ← isDefEqQ α β | return .none
            let .defEq _ ← withImplicit <| isDefEqQ q($le) q(($pα).toLE) | return .none
            if let .defEq (_ : $a =Q $hi) ← isDefEqQ a hi then
              let .defEq (_ : $b =Q $lo) ← isDefEqQ b lo | return .none
              let _ ← synthInstanceQ q(AddRightMono $α)
              return .nonnegative q(sub_nonneg_of_le $p)
            let .defEq (_ : $a =Q $lo) ← isDefEqQ a lo | return .none
            let .defEq (_ : $b =Q $hi) ← isDefEqQ b hi | return .none
            let _ ← synthInstanceQ q(AddRightMono $α)
            return .nonpositive q(sub_nonpos_of_le $p)
          | ~q(@LT.lt.{u} $β $lt $lo $hi) =>
            let .defEq (_ : $α =Q $β) ← isDefEqQ α β | return .none
            let .defEq _ ← withImplicit <| isDefEqQ q($lt) q(($pα).toLT) | return .none
            if let .defEq (_ : $a =Q $hi) ← isDefEqQ a hi then
              let .defEq (_ : $b =Q $lo) ← isDefEqQ b lo | return .none
              let _i ← synthInstanceQ q(AddRightStrictMono $α)
              assumeInstancesCommute
              return .positive (q(sub_pos_of_lt $p):)
            let .defEq (_ : $a =Q $lo) ← isDefEqQ a lo | return .none
            let .defEq (_ : $b =Q $hi) ← isDefEqQ b hi | return .none
            let _i ← synthInstanceQ q(AddRightStrictMono $α)
            assumeInstancesCommute
            return .negative (q(sub_neg_of_lt $p):)
          | ~q(@Ne.{u + 1} $β $lhs $rhs) =>
            let .defEq (_ : $α =Q $β) ← isDefEqQ α β | return .none
            if let .defEq (_ : $a =Q $lhs) ← isDefEqQ a lhs then
              let .defEq (_ : $b =Q $rhs) ← isDefEqQ b rhs | return .none
              return .nonzero (q(sub_ne_zero_of_ne $p):)
            if let .defEq _ ← isDefEqQ a rhs then
              let .defEq _ ← isDefEqQ b lhs | return .none
              return .nonzero (q(sub_ne_zero_of_ne ($p).symm):)
            return .none
          | _ => return .none
    -- Otherwise, look at the signs of `a` and `b`.
    orElse result do
      let _a ← synthInstanceQ q(AddCommGroup $α)
      let _a ← synthInstanceQ q(IsOrderedAddMonoid $α)
      assumeInstancesCommute
      let goal ← getGoal
      let ra ← core zα pα a (if goal == .nonzero then .unknown else goal)
      let goalB : Goal := match ra with
        | .positive _ => .nonpositive
        | .nonnegative _ => if goal == .nonnegative then .nonpositive else .negative
        | .negative _ => .nonnegative
        | .nonpositive _ => if goal == .nonpositive then .nonnegative else .positive
        | _ => .unknown
      if goalB == .unknown then failure
      let rb ← core zα pα b goalB
      pure <| combineAll (e := e) (pα? := some pα) [
        match ra.toPositive, rb.toNonpos with
        | some pa, some pb => .positive q(sub_pos_of_pos_of_nonpos $pa $pb)
        | _, _ => .none,
        match ra.toNonneg, rb.toNegative with
        | some pa, some pb => .positive q(sub_pos_of_nonneg_of_neg $pa $pb)
        | _, _ => .none,
        match ra.toNegative, rb.toNonneg with
        | some pa, some pb => .negative q(sub_neg_of_neg_of_nonneg $pa $pb)
        | _, _ => .none,
        match ra.toNonpos, rb.toPositive with
        | some pa, some pb => .negative q(sub_neg_of_nonpos_of_pos $pa $pb)
        | _, _ => .none,
        match ra.toNonneg, rb.toNonpos with
        | some pa, some pb => .nonnegative q(sub_nonneg_of_nonneg_of_nonpos $pa $pb)
        | _, _ => .none,
        match ra.toNonpos, rb.toNonneg with
        | some pa, some pb => .nonpositive q(sub_nonpos_of_nonpos_of_nonneg $pa $pb)
        | _, _ => .none]
  | none => do
    let mut result := .none
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        have e' : Q(Prop) := decl.type
        have p : Q($e') := .fvar decl.fvarId
        result ← orElse result do
          match e' with
          | ~q(@Ne.{u + 1} $β $lhs $rhs) =>
            let .defEq (_ : $α =Q $β) ← isDefEqQ α β | return .none
            if let .defEq (_ : $a =Q $lhs) ← isDefEqQ a lhs then
              let .defEq (_ : $b =Q $rhs) ← isDefEqQ b rhs | return .none
              return .nonzero (q(sub_ne_zero_of_ne $p):)
            if let .defEq _ ← isDefEqQ a rhs then
              let .defEq _ ← isDefEqQ b lhs | return .none
              return .nonzero (q(sub_ne_zero_of_ne ($p).symm):)
            return .none
          | _ => return .none
    return result

/-- The `positivity` extension which identifies expressions of the form `a - b` with truncated
subtraction, as in `ℕ`, such that there is a local hypothesis `b < a`. -/
@[positivity _ - _] def evalTSub : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some pα => do
  let .app (.app (f : Q($α → $α → $α)) (a : Q($α))) (b : Q($α)) ← whnf e | throwError "not -"
  let _e_eq : $e =Q $f $a $b := ⟨⟩
  -- In a group, `evalSub` applies instead.
  if (← trySynthInstance q(AddGroup $α)) matches .some _ then failure
  let _a ← synthInstanceQ q(AddCommMonoid $α)
  let _a ← synthInstanceQ q(CanonicallyOrderedAdd $α)
  let _a ← synthInstanceQ q(Sub $α)
  let _a ← synthInstanceQ q(OrderedSub $α)
  assumeInstancesCommute
  let ⟨_f_eq⟩ ← withNewMCtxDepth <| assertDefEqQ q($f) q(HSub.hSub)
  let mut result := .none
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      have e' : Q(Prop) := decl.type
      have p : Q($e') := .fvar decl.fvarId
      result ← orElse result do
        match e' with
        | ~q(@LT.lt.{u} $β $lt $lo $hi) =>
          let .defEq (_ : $α =Q $β) ← isDefEqQ α β | return .none
          let .defEq _ ← withImplicit <| isDefEqQ q($lt) q(($pα).toLT) | return .none
          let .defEq (_ : $a =Q $hi) ← isDefEqQ a hi | return .none
          let .defEq (_ : $b =Q $lo) ← isDefEqQ b lo | return .none
          return .positive q(tsub_pos_of_lt $p)
        | _ => return .none
  return result

/-- The `positivity` extension which identifies expressions of the form `a * b`,
such that `positivity` successfully recognises both `a` and `b`. -/
@[positivity _ * _] def evalMul : PositivityExt where eval {u α} zα pα? e := do
  let .app (.app (f : Q($α → $α → $α)) (a : Q($α))) (b : Q($α)) ← whnf e | throwError "not *"
  let _e_eq : $e =Q $f $a $b := ⟨⟩
  let _a ← synthInstanceQ q(Mul $α)
  let ⟨_f_eq⟩ ← withNewMCtxDepth <| assertDefEqQ q($f) q(HMul.hMul)
  let goal ← getGoal
  let ra ← core zα pα? a goal.mulLeft
  let rb ← core zα pα? b (goal.mulRight ra)
  let tryProveNonzero (pα? : Option Q(PartialOrder $α))
      (pa? : Option Q($a ≠ 0)) (pb? : Option Q($b ≠ 0)) : MetaM (Strictness zα e pα?) := do
    let pa ← liftOption pa?
    let pb ← liftOption pb?
    let _a ← synthInstanceQ q(NoZeroDivisors $α)
    pure (.nonzero q(mul_ne_zero $pa $pb))
  id <|
  match pα? with
  | some pα => do
    let _mzα ← synthInstanceQ q(MulZeroClass $α)
    assumeInstancesCommute
    let mut result : Strictness zα e (some pα) := .none
    -- `0 < a * b`
    result ← orElse result do
      let pa ← liftOption ra.toPositive; let pb ← liftOption rb.toPositive
      let _a ← synthInstanceQ q(PosMulStrictMono $α)
      pure (.positive q(mul_pos $pa $pb))
    result ← orElse result do
      let pa ← liftOption ra.toNegative; let pb ← liftOption rb.toNegative
      let _a ← synthInstanceQ q(Semiring $α)
      let _a ← synthInstanceQ q(ExistsAddOfLE $α)
      let _a ← synthInstanceQ q(MulPosStrictMono $α)
      let _a ← synthInstanceQ q(AddRightStrictMono $α)
      let _a ← synthInstanceQ q(AddRightReflectLT $α)
      assumeInstancesCommute
      pure (.positive q(mul_pos_of_neg_of_neg $pa $pb))
    -- `a * b < 0`
    result ← orElse result do
      let pa ← liftOption ra.toPositive; let pb ← liftOption rb.toNegative
      let _a ← synthInstanceQ q(PosMulStrictMono $α)
      pure (.negative q(mul_neg_of_pos_of_neg $pa $pb))
    result ← orElse result do
      let pa ← liftOption ra.toNegative; let pb ← liftOption rb.toPositive
      let _a ← synthInstanceQ q(MulPosStrictMono $α)
      pure (.negative q(mul_neg_of_neg_of_pos $pa $pb))
    -- `0 ≤ a * b`
    result ← orElse result do
      let pa ← liftOption ra.toNonneg; let pb ← liftOption rb.toNonneg
      let _a ← synthInstanceQ q(PosMulMono $α)
      pure (.nonnegative q(mul_nonneg $pa $pb))
    result ← orElse result do
      let pa ← liftOption ra.toNonpos; let pb ← liftOption rb.toNonpos
      let _a ← synthInstanceQ q(Semiring $α)
      let _a ← synthInstanceQ q(ExistsAddOfLE $α)
      let _a ← synthInstanceQ q(MulPosMono $α)
      let _a ← synthInstanceQ q(AddRightMono $α)
      let _a ← synthInstanceQ q(AddRightReflectLE $α)
      assumeInstancesCommute
      pure (.nonnegative q(mul_nonneg_of_nonpos_of_nonpos $pa $pb))
    -- `a * b ≤ 0`
    result ← orElse result do
      let pa ← liftOption ra.toNonneg; let pb ← liftOption rb.toNonpos
      let _a ← synthInstanceQ q(PosMulMono $α)
      pure (.nonpositive q(mul_nonpos_of_nonneg_of_nonpos $pa $pb))
    result ← orElse result do
      let pa ← liftOption ra.toNonpos; let pb ← liftOption rb.toNonneg
      let _a ← synthInstanceQ q(MulPosMono $α)
      pure (.nonpositive q(mul_nonpos_of_nonpos_of_nonneg $pa $pb))
    -- `a * b ≠ 0`
    result ← orElse result (tryProveNonzero pα ra.toNonzero rb.toNonzero)
    return result
  | none =>
    return ← catchNone <| tryProveNonzero .none ra.toNonzero rb.toNonzero

lemma int_div_self_pos {a : ℤ} (ha : 0 < a) : 0 < a / a := by
  rw [Int.ediv_self ha.ne']; exact zero_lt_one

lemma int_div_nonneg_of_pos_of_nonneg {a b : ℤ} (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ a / b :=
  Int.ediv_nonneg ha.le hb

lemma int_div_nonneg_of_nonneg_of_pos {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  Int.ediv_nonneg ha hb.le

lemma int_div_nonneg_of_pos_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ a / b :=
  Int.ediv_nonneg ha.le hb.le

/-- The `positivity` extension which identifies expressions of the form `a / b`,
where `a` and `b` are integers. -/
@[positivity (_ : ℤ) / (_ : ℤ)] def evalIntDiv : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℤ), ~q($a / $b) =>
    let ra ← core q(inferInstance) (some q(inferInstance)) a
    let rb ← core q(inferInstance) (some q(inferInstance)) b
    assertInstancesCommute
    match ra, rb with
    | .positive (pa : Q(0 < $a)), .positive (pb : Q(0 < $b)) =>
      -- Only attempts to prove `0 < a / a`, otherwise falls back to `0 ≤ a / b`
      let _ := q(int_div_self_pos $pa)
      match ← isDefEqQ a b with
      | .defEq _ => pure (.positive q(int_div_self_pos $pa))
      | .notDefEq => pure (.nonnegative q(int_div_nonneg_of_pos_of_pos $pa $pb))
    | .positive (pa : Q(0 < $a)), .nonnegative (pb : Q(0 ≤ $b)) =>
      pure (.nonnegative q(int_div_nonneg_of_pos_of_nonneg $pa $pb))
    | .nonnegative (pa : Q(0 ≤ $a)), .positive (pb : Q(0 < $b)) =>
      pure (.nonnegative q(int_div_nonneg_of_nonneg_of_pos $pa $pb))
    | .nonnegative (pa : Q(0 ≤ $a)), .nonnegative (pb : Q(0 ≤ $b)) =>
      pure (.nonnegative q(Int.ediv_nonneg $pa $pb))
    | _, _ => pure .none
  | _, _, _ => throwError "not /"

theorem pow_zero_pos [Semiring α] [PartialOrder α] [IsOrderedRing α] [Nontrivial α]
    (a : α) : 0 < a ^ 0 :=
  zero_lt_one.trans_le (pow_zero a).ge

theorem pow_zero_ne_zero [Semiring α] [Nontrivial α] (a : α) : a ^ 0 ≠ 0 :=
  pow_zero a ▸ one_ne_zero

/-- The `positivity` extension which identifies expressions of the form `a ^ (0 : ℕ)`.
This extension is run in addition to the general `a ^ b` extension (they are overlapping). -/
@[positivity _ ^ (0 : ℕ)]
meta def evalPowZeroNat : PositivityExt where eval {u α} _zα pα? e := do
  let .app (.app _ (a : Q($α))) _ ← whnf e | throwError "not ^"
  let _a ← synthInstanceQ q(Semiring $α)
  assumeInstancesCommute
  haveI' : $e =Q $a ^ 0 := ⟨⟩
  let _a ← synthInstanceQ q(Nontrivial $α)
  match (dependent := true) pα? with
  | some _pα =>
    let _a ← synthInstanceQ q(IsOrderedRing $α)
    pure (.positive q(pow_zero_pos $a))
  | none => pure (.nonzero q(pow_zero_ne_zero $a))

/-- The `positivity` extension which identifies expressions of the form `a ^ (b : ℕ)`,
such that `positivity` successfully recognises both `a` and `b`. -/
@[positivity _ ^ (_ : ℕ)]
meta def evalPow : PositivityExt where eval {u α} zα pα? e := do
  let .app (.app _ (a : Q($α))) (b : Q(ℕ)) ← whnf e | throwError "not ^"
  match (dependent := true) pα? with
  | none =>
    let _a ← synthInstanceQ q(MonoidWithZero $α)
    let _a ← synthInstanceQ q(NoZeroDivisors $α)
    assumeInstancesCommute
    haveI' : $e =Q $a ^ $b := ⟨⟩
    let .nonzero nza ← core zα .none a | pure .none
    pure (.nonzero q(pow_ne_zero $b $nza))
  | some pα =>
    let result : Strictness zα e pα ← catchNone do
      let _a ← synthInstanceQ q(Ring $α)
      let _a ← synthInstanceQ q(LinearOrder $α)
      let _a ← synthInstanceQ q(IsStrictOrderedRing $α)
      assumeInstancesCommute
      let b' := b.consumeMData
      let .true := b'.isAppOfArity ``OfNat.ofNat 3 | throwError "not a ^ n where n is a literal"
      let some n := (b'.getRevArg! 1).rawNatLit? | throwError "not a ^ n where n is a literal"
      guard (n % 2 = 0)
      have m : Q(ℕ) := mkRawNatLit (n / 2)
      haveI' : $b =Q 2 * $m := ⟨⟩
      haveI' : $e =Q $a ^ $b := ⟨⟩
      pure (.nonnegative q((even_two_mul $m).pow_nonneg $a))
    orElse result do
      let ra ← core zα pα a
      let ofNonneg (pa : Q(0 ≤ $a)) (_rα : Q(Semiring $α)) (_oα : Q(IsOrderedRing $α)) :
          MetaM (Strictness zα e (some pα)) := do
        haveI' : $e =Q $a ^ $b := ⟨⟩
        assumeInstancesCommute
        pure (.nonnegative q(pow_nonneg $pa $b))
      let ofNonzero (pa : Q($a ≠ 0)) (_rα : Q(Semiring $α)) (_oα : Q(IsOrderedRing $α)) :
          MetaM (Strictness zα e (some pα)) := do
        haveI' : $e =Q $a ^ $b := ⟨⟩
        assumeInstancesCommute
        let _a ← synthInstanceQ q(NoZeroDivisors $α)
        pure (.nonzero q(pow_ne_zero $b $pa))
      match ra with
      | .positive pa =>
        try
          let _a ← synthInstanceQ q(Semiring $α)
          let _a ← synthInstanceQ q(IsStrictOrderedRing $α)
          assumeInstancesCommute
          haveI' : $e =Q $a ^ $b := ⟨⟩
          pure (.positive q(pow_pos $pa $b))
        catch e : Exception =>
          trace[Tactic.positivity.failure] "{e.toMessageData}"
          let rα ← synthInstanceQ q(Semiring $α)
          let oα ← synthInstanceQ q(IsOrderedRing $α)
          orElse (← catchNone (ofNonneg q(le_of_lt $pa) rα oα)) (ofNonzero q(ne_of_gt $pa) rα oα)
      | .nonnegative pa =>
          let sα ← synthInstanceQ q(Semiring $α)
          let oα ← synthInstanceQ q(IsOrderedRing $α)
          ofNonneg q($pa) q($sα) q($oα)
      | .nonzero pa =>
          let sα ← synthInstanceQ q(Semiring $α)
          let oα ← synthInstanceQ q(IsOrderedRing $α)
          ofNonzero q($pa) q($sα) q($oα)
      | .negative pa =>
        -- If `n` is odd, then `a ^ n < 0`. Otherwise, `a ^ n ≠ 0`, and if `n` is even, then this
        -- combines with `0 ≤ a ^ n` from above.
        let r ← catchNone do
          let some n := oddLit? b | failure
          let _a ← synthInstanceQ q(Semiring $α)
          let _a ← synthInstanceQ q(LinearOrder $α)
          let _a ← synthInstanceQ q(IsStrictOrderedRing $α)
          let _a ← synthInstanceQ q(ExistsAddOfLE $α)
          assumeInstancesCommute
          have m : Q(ℕ) := mkRawNatLit (n / 2)
          haveI' : $b =Q 2 * $m + 1 := ⟨⟩
          haveI' : $e =Q $a ^ $b := ⟨⟩
          pure (.negative q((odd_two_mul_add_one $m).pow_neg $pa))
        orElse r do
          let sα ← synthInstanceQ q(Semiring $α)
          let oα ← synthInstanceQ q(IsOrderedRing $α)
          ofNonzero q(ne_of_lt $pa) q($sα) q($oα)
      | .nonpositive pa =>
        let some n := oddLit? b | pure .none
        let _a ← synthInstanceQ q(Semiring $α)
        let _a ← synthInstanceQ q(LinearOrder $α)
        let _a ← synthInstanceQ q(IsStrictOrderedRing $α)
        let _a ← synthInstanceQ q(ExistsAddOfLE $α)
        assumeInstancesCommute
        have m : Q(ℕ) := mkRawNatLit (n / 2)
        haveI' : $b =Q 2 * $m + 1 := ⟨⟩
        haveI' : $e =Q $a ^ $b := ⟨⟩
        pure (.nonpositive q((odd_two_mul_add_one $m).pow_nonpos $pa))
      | .none => pure .none
where
  /-- If `b` is an odd numeral `n`, return `n`. -/
  oddLit? (b : Expr) : Option ℕ := do
    let b' := b.consumeMData
    guard (b'.isAppOfArity ``OfNat.ofNat 3)
    let n ← (b'.getRevArg! 1).rawNatLit?
    guard (n % 2 = 1)
    return n

theorem abs_pos_of_ne_zero {α : Type*} [AddGroup α] [LinearOrder α]
    [AddLeftMono α] {a : α} : a ≠ 0 → 0 < |a| := abs_pos.mpr

/-- The `positivity` extension which identifies expressions of the form `|a|`. -/
@[positivity |_|]
meta def evalAbs : PositivityExt where eval {_u} (α zα pα?) (e : Q($α)) :=
  match pα? with | none => pure .none | some pα' => do
  let ~q(@abs _ (_) (_) $a) := e | throwError "not |·|"
  try
    match ← core zα (some pα') a with
    | .positive pa =>
      let pa' ← mkAppM ``abs_pos_of_pos #[pa]
      pure (.positive (pα := pα') pa')
    | .nonzero pa =>
      let pa' ← mkAppM ``abs_pos_of_ne_zero #[pa]
      pure (.positive (pα := pα') pa')
    | .negative pa =>
      let pa' ← mkAppM ``abs_pos_of_neg #[pa]
      pure (.positive (pα := pα') pa')
    | _ => throwError "goto catch"
  catch _ => do
    let pa' ← mkAppM ``abs_nonneg #[a]
    pure (.nonnegative (pα := pα') pa')

theorem int_natAbs_pos {n : ℤ} (hn : 0 < n) : 0 < n.natAbs :=
  Int.natAbs_pos.mpr hn.ne'

/-- Extension for the `positivity` tactic: `Int.natAbs` is positive when its input is.
Since the output type of `Int.natAbs` is `ℕ`, the nonnegative case is handled by the default
`positivity` tactic.
-/
@[positivity Int.natAbs _]
meta def evalNatAbs : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Int.natAbs $a) =>
    let zα' : Q(Zero Int) := q(inferInstance)
    let pα' : Q(PartialOrder Int) := q(inferInstance)
    assertInstancesCommute
    let ra ← core zα' pα' a
    match ra with
    | .positive pa =>
      pure (.positive q(int_natAbs_pos $pa))
    | .nonzero pa =>
      pure (.positive q(Int.natAbs_pos.mpr $pa))
    | .nonnegative _pa =>
      pure .none
    | .negative pa =>
      pure (.positive q(Int.natAbs_pos.mpr (ne_of_lt $pa)))
    | .nonpositive _pa =>
      pure .none
    | .none =>
      pure .none
  | _, _, _ => throwError "not Int.natAbs"

/-- Extension for the `positivity` tactic: `Nat.cast` is always non-negative,
and positive when its input is. Without an order, it is nonzero when its input is. -/
@[positivity Nat.cast _]
meta def evalNatCast : PositivityExt where eval {u α} _zα pα? e := do
  let ~q(@Nat.cast _ (_) ($a : ℕ)) := e | throwError "not Nat.cast"
  let zα' : Q(Zero Nat) := q(inferInstance)
  let pα' : Q(PartialOrder Nat) := q(inferInstance)
  let (_i1 : Q(AddMonoidWithOne $α)) ← synthInstanceQ q(AddMonoidWithOne $α)
  match (dependent := true) pα? with
  | none =>
    let (_cz : Q(CharZero $α)) ← synthInstanceQ q(CharZero $α)
    assumeInstancesCommute
    let some nza := (← core zα' pα' a).toNonzero | pure .none
    pure (.nonzero q(Nat.cast_ne_zero.2 $nza))
  | some _pα =>
    let (_i2 : Q(AddLeftMono $α)) ← synthInstanceQ q(AddLeftMono $α)
    let (_i3 : Q(ZeroLEOneClass $α)) ← synthInstanceQ q(ZeroLEOneClass $α)
    assumeInstancesCommute
    -- `0 ≤ (a : α)` holds for any `a`. If this is all we need, then we do not look at `a`.
    if (← getGoal) == .nonnegative then return .nonnegative q(Nat.cast_nonneg' _)
    match ← core zα' pα' a with
    | .positive pa =>
      try
        let _nz ← synthInstanceQ q(NeZero (1 : $α))
        pure (.positive q(Nat.cast_pos'.2 $pa))
      catch _ =>
        pure (.nonnegative q(Nat.cast_nonneg' _))
    | _ =>
      pure (.nonnegative q(Nat.cast_nonneg' _))

/-- Extension for the `positivity` tactic: `Int.cast` is positive (resp. non-negative, nonzero)
if its input is. Without an order, it is nonzero when its input is positive or nonzero. -/
@[positivity Int.cast _]
meta def evalIntCast : PositivityExt where eval {u α} _zα pα? e := do
  let ~q(@Int.cast _ (_) ($a : ℤ)) := e | throwError "not Int.cast"
  let zα' : Q(Zero Int) := q(inferInstance)
  let pα' : Q(PartialOrder Int) := q(inferInstance)
  let ra ← core zα' pα' a (← getGoal)
  match (dependent := true) ra, pα? with
  | .positive pa, some _ =>
    let _rα ← synthInstanceQ q(Ring $α)
    let _oα ← synthInstanceQ q(IsOrderedRing $α)
    let _nt ← synthInstanceQ q(Nontrivial $α)
    assumeInstancesCommute
    pure (.positive q(Int.cast_pos.mpr $pa))
  | .nonnegative pa, some _ =>
    let _rα ← synthInstanceQ q(Ring $α)
    let _oα ← synthInstanceQ q(IsOrderedRing $α)
    let _nt ← synthInstanceQ q(Nontrivial $α)
    assumeInstancesCommute
    pure (.nonnegative q(Int.cast_nonneg $pa))
  | .negative pa, some _ =>
    let _rα ← synthInstanceQ q(Ring $α)
    let _oα ← synthInstanceQ q(IsOrderedRing $α)
    let _nt ← synthInstanceQ q(Nontrivial $α)
    assumeInstancesCommute
    pure (.negative q(Int.cast_lt_zero.mpr $pa))
  | .nonpositive pa, some _ =>
    let _rα ← synthInstanceQ q(Ring $α)
    let _oα ← synthInstanceQ q(IsOrderedRing $α)
    let _nt ← synthInstanceQ q(Nontrivial $α)
    assumeInstancesCommute
    pure (.nonpositive q(Int.cast_nonpos.mpr $pa))
  | _, _ =>
    let some pa := ra.toNonzero | pure .none
    let _oα ← synthInstanceQ q(AddGroupWithOne $α)
    let _nt ← synthInstanceQ q(CharZero $α)
    assumeInstancesCommute
    pure (.nonzero q(Int.cast_ne_zero.mpr $pa))

/-- Extension for `Nat.succ`. -/
@[positivity Nat.succ _]
meta def evalNatSucc : PositivityExt where eval {u α} _zα _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Nat.succ $a) =>
    assertInstancesCommute
    pure (.nonzero q(Nat.succ_ne_zero $a))
  | _, _, _ => throwError "not Nat.succ"

/-- Extension for `PNat.val`. -/
@[positivity PNat.val _]
meta def evalPNatVal : PositivityExt where eval {u α} _zα _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(PNat.val $a) =>
    assertInstancesCommute
    pure (.nonzero q((PNat.pos $a).ne'))
  | _, _, _ => throwError "not PNat.val"

/-- Extension for `Nat.factorial`. -/
@[positivity Nat.factorial _]
meta def evalFactorial : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Nat.factorial $a) =>
    assertInstancesCommute
    pure (.nonzero q(Nat.factorial_ne_zero $a))
  | _, _, _ => throwError "failed to match Nat.factorial"

/-- Extension for `Nat.ascFactorial`. -/
@[positivity Nat.ascFactorial _ _]
meta def evalAscFactorial : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Nat.ascFactorial ($n + 1) $k) =>
    assertInstancesCommute
    pure (.nonzero q((Nat.ascFactorial_pos $n $k).ne'))
  | _, _, _ => throwError "failed to match Nat.ascFactorial"

/-- Extension for `Nat.gcd`.
Uses nonzeroness of the left term, if available, then tries the right term. -/
@[positivity Nat.gcd _ _]
meta def evalNatGCD : PositivityExt where eval {u α} z _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Nat.gcd $a $b) =>
    let p ← synthInstanceQ q(PartialOrder ℕ)
    assertInstancesCommute
    match (← core z (some p) a).toNonzero z with
    | some na => return .nonzero q(Nat.gcd_ne_zero_left $na)
    | none =>
      match (← core z (some p) b).toNonzero z with
      | some nb => return .nonzero q(Nat.gcd_ne_zero_right $nb)
      | none => failure
  | _, _, _ => throwError "not Nat.gcd"

/-- Extension for `Nat.lcm`. -/
@[positivity Nat.lcm _ _]
meta def evalNatLCM : PositivityExt where eval {u α} z _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Nat.lcm $a $b) =>
    let p ← synthInstanceQ q(PartialOrder ℕ)
    assertInstancesCommute
    match (← core z (some p) a).toNonzero z with
    | some na =>
      match (← core z (some p) b).toNonzero z with
      | some nb => return .nonzero q(Nat.lcm_ne_zero $na $nb)
      | _ => failure
    | _ => failure
  | _, _, _ => throwError "not Nat.lcm"

/-- Extension for `Nat.sqrt`. -/
@[positivity Nat.sqrt _]
meta def evalNatSqrt : PositivityExt where eval {u α} z _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Nat.sqrt $n) =>
    let p ← synthInstanceQ q(PartialOrder ℕ)
    assertInstancesCommute
    match (← core z (some p) n).toNonzero z with
    | some nn => return .nonzero q((Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero $nn)).ne')
    | _ => failure
  | _, _, _ => throwError "not Nat.sqrt"

/-- Extension for `Int.gcd`.
Uses positivity of the left term, if available, then tries the right term. -/
@[positivity Int.gcd _ _]
meta def evalIntGCD : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Int.gcd $a $b) =>
    let z ← synthInstanceQ (q(Zero ℤ) : Q(Type))
    let p ← synthInstanceQ (q(PartialOrder ℤ) : Q(Type))
    assertInstancesCommute
    match (← catchNone (core z (some p) a)).toNonzero z with
    | some na => return .nonzero q((Int.gcd_pos_of_ne_zero_left $b $na).ne')
    | none =>
      match (← core z (some p) b).toNonzero z with
      | some nb => return .nonzero q((Int.gcd_pos_of_ne_zero_right $a $nb).ne')
      | none => failure
  | _, _, _ => throwError "not Int.gcd"

/-- Extension for `Int.lcm`. -/
@[positivity Int.lcm _ _]
meta def evalIntLCM : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Int.lcm $a $b) =>
    let z ← synthInstanceQ (q(Zero ℤ) : Q(Type))
    let p ← synthInstanceQ (q(PartialOrder ℤ) : Q(Type))
    assertInstancesCommute
    match (← core z (some p) a).toNonzero z with
    | some na =>
      match (← core z (some p) b).toNonzero z with
      | some nb => return .nonzero q((Int.lcm_pos $na $nb).ne')
      | _ => failure
    | _ => failure
  | _, _, _ => throwError "not Int.lcm"

section NNRat
open NNRat

alias ⟨_, NNRat.num_pos_of_pos⟩ := num_pos
alias ⟨_, NNRat.num_ne_zero_of_ne_zero⟩ := num_ne_zero

/-- The `positivity` extension which identifies expressions of the form `NNRat.num q`,
such that `positivity` successfully recognises `q`. -/
@[positivity NNRat.num _]
meta def evalNNRatNum : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(NNRat.num $a) =>
    let zα : Q(Zero ℚ≥0) := q(inferInstance)
    let pα : Q(PartialOrder ℚ≥0) := q(inferInstance)
    trace[Tactic.positivity] "I'm evalNNRatNum: {e}"
    assumeInstancesCommute
    match ← core zα pα a with
    | .positive pa =>
      return .nonzero q((NNRat.num_pos_of_pos $pa).ne')
    | .nonzero pa => return .nonzero q(NNRat.num_ne_zero_of_ne_zero $pa)
    | _ => return .none
  | _, _, _ => throwError "not NNRat.num"

/-- The `positivity` extension which identifies expressions of the form `Rat.den a`. -/
@[positivity NNRat.den _]
meta def evalNNRatDen : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(NNRat.den $a) =>
    assumeInstancesCommute
    return .nonzero q((den_pos $a).ne')
  | _, _, _ => throwError "not NNRat.den"

variable {q : ℚ≥0}

example (hq : 0 < q) : 0 < q.num := by positivity
example (hq : q ≠ 0) : q.num ≠ 0 := by positivity
example : 0 < q.den := by positivity

end NNRat

open Rat

alias ⟨_, num_pos_of_pos⟩ := num_pos
alias ⟨_, num_nonneg_of_nonneg⟩ := num_nonneg
alias ⟨_, num_ne_zero_of_ne_zero⟩ := num_ne_zero

/-- The `positivity` extension which identifies expressions of the form `Rat.num a`,
such that `positivity` successfully recognises `a`. -/
@[positivity Rat.num _]
meta def evalRatNum : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => throwError "not PartialOrder ℤ" | some _ => do
  match u, α, e with
  | 0, ~q(ℤ), ~q(Rat.num $a) =>
    let zα : Q(Zero ℚ) := q(inferInstance)
    let pα : Q(PartialOrder ℚ) := q(inferInstance)
    assumeInstancesCommute
    match ← core zα pα a with
    | .positive pa =>
      pure <| .positive q(num_pos_of_pos $pa)
    | .nonnegative pa =>
      pure <| .nonnegative q(num_nonneg_of_nonneg $pa)
    | .nonzero pa => pure <| .nonzero q(num_ne_zero_of_ne_zero $pa)
    | .negative pa => pure <| .negative q(Rat.num_neg.mpr $pa)
    | .nonpositive pa => pure <| .nonpositive q(Rat.num_nonpos.mpr $pa)
    | .none => pure .none
  | _, _ => throwError "not Rat.num"

/-- The `positivity` extension which identifies expressions of the form `Rat.den a`. -/
@[positivity Rat.den _]
meta def evalRatDen : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Rat.den $a) =>
    assumeInstancesCommute
    pure <| .nonzero q((den_pos $a).ne')
  | _, _ => throwError "not Rat.num"

/-- Extension for `posPart`. `a⁺` is always nonnegative, and positive if `a` is. -/
@[positivity _⁺]
meta def evalPosPart : PositivityExt where eval {u α} zα pα? e :=
  match pα? with | none => pure .none | some pα => do
  match e with
  | ~q(@posPart _ $instαpospart $a) =>
    let _instαlat ← synthInstanceQ q(Lattice $α)
    let _instαgrp ← synthInstanceQ q(AddGroup $α)
    assertInstancesCommute
    -- FIXME: There seems to be a bug in `Positivity.core` that makes it fail (instead of returning
    -- `.none`) here sometimes. See e.g. the first test for `posPart`. This is why we need
    -- `catchNone`
    match ← catchNone (core zα pα a) with
    | .positive pf =>
      return .positive q(posPart_pos $pf)
    | _ => return .nonnegative q(posPart_nonneg $a)
  | _ => throwError "not `posPart`"

/-- Extension for `negPart`. `a⁻` is always nonnegative. -/
@[positivity _⁻]
meta def evalNegPart : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match e with
  | ~q(@negPart _ $instαnegpart $a) =>
    let _instαlat ← synthInstanceQ q(Lattice $α)
    let _instαgrp ← synthInstanceQ q(AddGroup $α)
    assertInstancesCommute
    return .nonnegative q(negPart_nonneg $a)
  | _ => throwError "not `negPart`"

/-- Extension for the `positivity` tactic: nonnegative maps take nonnegative values. -/
@[positivity DFunLike.coe _ _]
meta def evalMap : PositivityExt where eval {_ β} _ pβ? e :=
  match pβ? with | none => pure .none | some _ => do
  let .app (.app _ f) a ← whnf e
    | throwError "not ↑f · where f is of NonnegHomClass"
  let pa ← mkAppOptM ``apply_nonneg #[none, none, β, none, none, none, none, f, a]
  pure (.nonnegative pa)

end Positivity

end Meta

end Mathlib
