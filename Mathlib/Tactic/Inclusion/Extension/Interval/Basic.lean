/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Inclusion.Core.ToSet

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# (possibly unbounded) intervals

This file defines the `Interval` type for computation in the `inclusion` tactic. This
type represents a possibly unbounded interval with closed endpoints.
-/

@[expose] public section

namespace Inclusion

-- local `grind` rules
attribute [local grind norm ←] WithBot.coe_zero WithTop.coe_zero
  WithBot.bot_eq_bot WithTop.top_eq_top
attribute [local grind norm] WithBot.coe_le_coe WithTop.coe_le_coe
attribute [local grind =] WithBot.coe_le_iff WithTop.le_coe_iff

local grind_pattern OrderEmbedding.le_iff_le => a ≤ b, f a, f b

variable {α β : Type*}

/-- An `Interval` represents a possibly unbounded interval with closed endpoints. -/
structure Interval (α : Type*) where
  /-- The lower endpoint, or `⊥` if the interval is unbounded below. -/
  lb : WithBot α
  /-- The upper endpoint, or `⊤` if the interval is unbounded above. -/
  ub : WithTop α
  deriving Inhabited

/-- Maps `I` to `{a | I.lb ≤ a ∧ a ≤ I.ub}` -/
def Interval.toSet [Preorder α] (I : Interval α) : Set α := {a | I.lb ≤ a ∧ a ≤ I.ub}

instance [Preorder α] : ToSet (Interval α) α := ⟨Interval.toSet⟩

@[simp]
theorem Interval.mem_def [Preorder α] {x : α} {I : Interval α} :
    x ∈ I ↔ I.lb ≤ x ∧ x ≤ I.ub := Iff.rfl

/-- Apply a function to the finite endpoints of an interval. -/
def Interval.map (I : Interval α) (f : α → β) : Interval β :=
  ⟨WithBot.map f I.lb, WithTop.map f I.ub⟩

@[simp]
theorem Interval.map_id (I : Interval α) : I.map id = I := by
  simp [Interval.map]

theorem Interval.map_map {γ : Type*} (I : Interval α) (f : α → β) (g : β → γ) :
    (I.map f).map g = I.map (g ∘ f) := by
  simp [Interval.map, WithBot.map_map, WithTop.map_map]

theorem Interval.map_comp {γ : Type*} (I : Interval α) (f : α → β) (g : β → γ) :
    I.map (g ∘ f) = (I.map f).map g := (I.map_map f g).symm

@[grind =]
theorem Interval.mem_map_iff [Preorder β] (f : α → β) {x : β} {I : Interval α} :
    x ∈ I.map f ↔ (∀ a : α, I.lb = ↑a → f a ≤ x) ∧
      (∀ a : α, I.ub = ↑a → x ≤ f a) := by
  simp [Interval.map, WithBot.le_coe_iff, WithTop.coe_le_iff,
    WithBot.map_eq_some_iff, WithTop.map_eq_some_iff]

/-- The interval unbounded on both sides. -/
def Interval.univ (α : Type*) : Interval α := ⟨⊥, ⊤⟩

instance [Preorder α] : Univ (Interval α) α where
  univ := Interval.univ α
  mem_univ _ := ⟨bot_le, le_top⟩

theorem Interval.mem_map_univ [Preorder β] (f : α → β) (x : β) :
    x ∈ (Interval.univ α).map f := ⟨bot_le, le_top⟩

/-- The interval whose two endpoints are `a`. -/
def Interval.singleton (a : α) : Interval α := ⟨a, a⟩

theorem Interval.mem_map_singleton [Preorder β] (a : α) (f : α → β) :
    f a ∈ (Interval.singleton a).map f := ⟨le_rfl, le_rfl⟩

/-- The interval with lower endpoint `lb` and upper endpoint `ub`. -/
def Interval.Icc (lb : WithBot α) (ub : WithTop α) : Interval α := ⟨lb, ub⟩

theorem Interval.mem_map_Icc [Preorder β] (f : α → β) {lb ub : α} {x : β}
    (hl : f lb ≤ x) (hu : x ≤ f ub) : x ∈ (Interval.Icc lb ub).map f :=
  ⟨WithBot.coe_le_coe.mpr hl, WithTop.coe_le_coe.mpr hu⟩

theorem Interval.map_lb_le [Preorder β] (f : α → β) {lb : α} {ub : WithTop α} {x : β}
    (hx : x ∈ (Interval.Icc lb ub).map f) : f lb ≤ x :=
  WithBot.coe_le_coe.mp hx.1

theorem Interval.le_map_ub [Preorder β] (f : α → β) {lb : WithBot α} {ub : α} {x : β}
    (hx : x ∈ (Interval.Icc lb ub).map f) : x ≤ f ub :=
  WithTop.coe_le_coe.mp hx.2

/-- The interval unbounded below with upper endpoint `ub`. -/
def Interval.Iic (ub : WithTop α) : Interval α := ⟨⊥, ub⟩

/-- The interval unbounded above with lower endpoint `lb`. -/
def Interval.Ici (lb : WithBot α) : Interval α := ⟨lb, ⊤⟩

theorem Interval.mem_Icc_of_mem [Preorder α] {x : α} {lb : WithBot α} {ub : WithTop α}
    (hl : x ∈ Interval.Ici lb) (hu : x ∈ Interval.Iic ub) : x ∈ Interval.Icc lb ub :=
  ⟨hl.1, hu.2⟩

theorem Interval.mem_Iic_of_le [Preorder α] {x y : α} {I : Interval α}
    (hxy : x ≤ y) (hy : y ∈ I) : x ∈ Interval.Iic I.ub := by
  grind [Interval.mem_def, Interval.Iic, WithBot.le_coe_iff, WithTop.coe_le_iff]

theorem Interval.mem_Ici_of_le [Preorder α] {x y : α} {I : Interval α}
    (hxy : x ≤ y) (hx : x ∈ I) : y ∈ Interval.Ici I.lb := by
  grind [Interval.mem_def, Interval.Ici, WithBot.le_coe_iff, WithTop.coe_le_iff]

theorem Interval.mem_Icc_of_le [Preorder α] {a b x : α} {I J : Interval α}
    (ha : a ∈ I) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ∈ J) :
    x ∈ Interval.Icc I.lb J.ub := by
  grind [Interval.mem_def, Interval.Icc, WithBot.le_coe_iff, WithTop.coe_le_iff]

theorem Interval.mem_Iic_of_lt [Preorder α] {x y : α} {I : Interval α}
    (hxy : x < y) (hy : y ∈ I) : x ∈ Interval.Iic I.ub :=
  Interval.mem_Iic_of_le hxy.le hy

theorem Interval.mem_Ici_of_lt [Preorder α] {x y : α} {I : Interval α}
    (hxy : x < y) (hx : x ∈ I) : y ∈ Interval.Ici I.lb :=
  Interval.mem_Ici_of_le hxy.le hx

theorem Interval.mem_Ici_of_mem_Ici [Preorder α] {a x : α} {I : Interval α}
    (hx : x ∈ Set.Ici a) (ha : a ∈ I) : x ∈ Interval.Ici I.lb :=
  Interval.mem_Ici_of_le hx ha

theorem Interval.mem_Ici_of_mem_Ioi [Preorder α] {a x : α} {I : Interval α}
    (hx : x ∈ Set.Ioi a) (ha : a ∈ I) : x ∈ Interval.Ici I.lb :=
  Interval.mem_Ici_of_le hx.le ha

theorem Interval.mem_Iic_of_mem_Iic [Preorder α] {b x : α} {I : Interval α}
    (hx : x ∈ Set.Iic b) (hb : b ∈ I) : x ∈ Interval.Iic I.ub :=
  Interval.mem_Iic_of_le hx hb

theorem Interval.mem_Iic_of_mem_Iio [Preorder α] {b x : α} {I : Interval α}
    (hx : x ∈ Set.Iio b) (hb : b ∈ I) : x ∈ Interval.Iic I.ub :=
  Interval.mem_Iic_of_le hx.le hb

theorem Interval.mem_Icc_of_mem_Ico [Preorder α] {a b x : α} {I J : Interval α}
    (hx : x ∈ Set.Ico a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ Interval.Icc I.lb J.ub :=
  Interval.mem_Icc_of_le ha hx.1 hx.2.le hb

theorem Interval.mem_Icc_of_mem_Ioc [Preorder α] {a b x : α} {I J : Interval α}
    (hx : x ∈ Set.Ioc a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ Interval.Icc I.lb J.ub :=
  Interval.mem_Icc_of_le ha hx.1.le hx.2 hb

theorem Interval.mem_Icc_of_mem_Icc [Preorder α] {a b x : α} {I J : Interval α}
    (hx : x ∈ Set.Icc a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ Interval.Icc I.lb J.ub :=
  Interval.mem_Icc_of_le ha hx.1 hx.2 hb

theorem Interval.mem_Icc_of_mem_Ioo [Preorder α] {a b x : α} {I J : Interval α}
    (hx : x ∈ Set.Ioo a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ Interval.Icc I.lb J.ub :=
  Interval.mem_Icc_of_le ha hx.1.le hx.2.le hb

theorem Interval.lb_le_of_mem_map [Preorder α] [Preorder β] (f : α ↪o β) {x : β} {a : α}
    {I : Interval α} (hI : x ∈ I.map f) (hx : x ≤ f a) : I.lb ≤ a :=
  (WithBot.map_le_map_iff f f.le_iff_le).mp <| hI.1.trans <| WithBot.coe_le_coe.mpr hx

theorem Interval.lb_lt_of_mem_map [Preorder α] [Preorder β] (f : α ↪o β) {x : β} {a : α}
    {I : Interval α} (hI : x ∈ I.map f) (hx : x < f a) : I.lb < a := by
  have : I.lb.map f < f a := hI.left.trans_lt <| WithBot.coe_lt_coe.mpr hx
  rcases h : I.lb with _ | ⟨lb⟩
  · exact WithBot.bot_lt_coe a
  · rw [h] at this
    exact WithBot.coe_lt_coe.mpr <| OrderEmbedding.lt_iff_lt f |>.mp <| WithBot.coe_lt_coe.mp this

theorem Interval.le_ub_of_mem_map [Preorder α] [Preorder β] (f : α ↪o β) {x : β} {a : α}
    {I : Interval α} (hI : x ∈ I.map f) (hx : f a ≤ x) : a ≤ I.ub :=
  (WithTop.map_le_map_iff f f.le_iff_le).mp <| (WithTop.coe_le_coe.mpr hx).trans hI.2

theorem Interval.lt_ub_of_mem_map [Preorder α] [Preorder β] (f : α ↪o β) {x : β} {a : α}
    {I : Interval α} (hI : x ∈ I.map f) (hx : f a < x) : a < I.ub := by
  have : f a < I.ub.map f := hI.right.trans_lt' <| WithTop.coe_lt_coe.mpr hx
  rcases h : I.ub with _ | ⟨ub⟩
  · exact WithTop.coe_lt_top a
  · rw [h] at this
    exact WithTop.coe_lt_coe.mpr <| OrderEmbedding.lt_iff_lt f |>.mp <| WithTop.coe_lt_coe.mp this

/-- The intersection of two intervals. -/
def Interval.inter [LinearOrder α] (I J : Interval α) : Interval α :=
  ⟨max I.lb J.lb, min I.ub J.ub⟩

instance [LinearOrder α] : Refine (Interval α) α where
  refine := Interval.inter
  mem_refine hs ht := ⟨max_le hs.1 ht.1, le_min hs.2 ht.2⟩

@[simp, grind =]
theorem Interval.map_inter [LinearOrder α] [LinearOrder β] (f : α ↪o β) (I J : Interval α) :
    (I.inter J).map f = (I.map f).inter (J.map f) := by
  simp [f.monotone.withBot_map.map_max, f.monotone.withTop_map.map_min,
    Interval.inter, Interval.map]

theorem Interval.inter_mem [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : Interval α} (hxI : x ∈ I.map f) (hxJ : x ∈ J.map f) :
    x ∈ (I.inter J).map f := by
  grind [Interval.inter, max_le, le_min]

/-- The convex hull of two intervals. -/
def Interval.hull [LinearOrder α] (I J : Interval α) : Interval α :=
  ⟨min I.lb J.lb, max I.ub J.ub⟩

theorem Interval.mem_hull_left [LinearOrder α] {x : α} {I J : Interval α} (hx : x ∈ I) :
    x ∈ I.hull J := by
  grind [Interval.mem_def, Interval.hull, min_le_left, le_max_left]

theorem Interval.mem_hull_right [LinearOrder α] {x : α} {I J : Interval α} (hx : x ∈ J) :
    x ∈ I.hull J := by
  grind [Interval.mem_def, Interval.hull, min_le_right, le_max_right]

instance [LinearOrder α] : Coarsen (Interval α) α where
  coarsen := Interval.hull
  mem_coarsen_left := Interval.mem_hull_left
  mem_coarsen_right := Interval.mem_hull_right

@[simp, grind =]
theorem Interval.map_hull [LinearOrder α] [LinearOrder β] (f : α ↪o β) (I J : Interval α) :
    (I.hull J).map f = (I.map f).hull (J.map f) := by
  simp [f.monotone.withBot_map.map_min, f.monotone.withTop_map.map_max,
    Interval.hull, Interval.map]

theorem Interval.hull_mem_left [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : Interval α} (hx : x ∈ I.map f) : x ∈ (I.hull J).map f := by
  simpa using Interval.mem_hull_left hx

theorem Interval.hull_mem_right [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : Interval α} (hx : x ∈ J.map f) : x ∈ (I.hull J).map f := by
  simpa using Interval.mem_hull_right hx

section Merge

theorem Interval.mem_map_getD_merge_left [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : Option (Interval α)}
    (hI : I.isSome) (hx : x ∈ (I.getD (.univ α)).map f) :
    x ∈ ((I.merge Interval.hull J).getD (.univ α)).map f := by
  rcases I with _ | ⟨I⟩ <;> rcases J with _ | ⟨J⟩ <;> grind [Interval.hull_mem_left f]

theorem Interval.mem_map_getD_merge_right [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : Option (Interval α)}
    (hJ : J.isSome) (hx : x ∈ (J.getD (.univ α)).map f) :
    x ∈ ((I.merge Interval.hull J).getD (.univ α)).map f := by
  rcases I with _ | ⟨I⟩ <;> rcases J with _ | ⟨J⟩ <;> grind [Interval.hull_mem_right f]

/-- Combines an enclosure `A` of a function's value at `0` with an enclosure `B` of its values at
the nonzero points of `I`, using each only when `I` contains such points. -/
def Interval.splitZero [LinearOrder α] [Zero α] (I A B : Interval α) : Interval α :=
  letI zero := if I.lb ≤ 0 ∧ 0 ≤ I.ub then some A else none
  letI nonzero := if I.lb < 0 ∨ 0 < I.ub then some B else none
  (zero.merge Interval.hull nonzero).getD (.univ α)

/-- If `0 ∈ I`, then `I.splitZero A B` contains `A`. -/
theorem Interval.mem_map_splitZero_left [LinearOrder α] [Zero α] [LinearOrder β] [Zero β]
    (f : α ↪o β) (map_zero : f 0 = 0) {z : β} {I A B : Interval α} (h₀ : 0 ∈ I.map f)
    (hz : z ∈ A.map f) : z ∈ (I.splitZero A B).map f := by
  have hIlb : I.lb ≤ 0 := Interval.lb_le_of_mem_map f h₀ map_zero.ge
  have hIub : 0 ≤ I.ub := Interval.le_ub_of_mem_map f h₀ map_zero.le
  apply Interval.mem_map_getD_merge_left f (by simp [hIlb, hIub])
  simp only [hIlb, hIub, and_self, ↓reduceIte, Option.getD_some]
  exact hz

/-- If `I` contains a nonzero point, then `I.splitZero A B` contains `B`. -/
theorem Interval.mem_map_splitZero_right [LinearOrder α] [Zero α] [LinearOrder β] [Zero β]
    (f : α ↪o β) (map_zero : f 0 = 0) {x z : β} {I A B : Interval α} (hx : x ∈ I.map f)
    (hx₀ : x ≠ 0) (hz : z ∈ B.map f) : z ∈ (I.splitZero A B).map f := by
  have hI : I.lb < 0 ∨ 0 < I.ub := by
    rcases lt_or_gt_of_ne hx₀ with hx₀ | hx₀
    · exact Or.inl <| Interval.lb_lt_of_mem_map f hx (map_zero ▸ hx₀)
    · exact Or.inr <| Interval.lt_ub_of_mem_map f hx (map_zero ▸ hx₀)
  apply Interval.mem_map_getD_merge_right f (by simp [hI])
  simp only [hI, ↓reduceIte, Option.getD_some]
  exact hz

end Merge

/-- Add two intervals. -/
def Interval.add [Add α] (I J : Interval α) : Interval α where
  lb := match I.lb, J.lb with
    | .some a, .some b => .some (a + b)
    | _, _ => ⊥
  ub := match I.ub, J.ub with
    | .some a, .some b => .some (a + b)
    | _, _ => ⊤

@[simp]
theorem Interval.add_lb [AddZero α] (I J : Interval α) : (I.add J).lb = I.lb + J.lb := by
  rcases I with ⟨_ | il, iu⟩ <;> rcases J with ⟨_ | jl, ju⟩ <;> rfl

@[simp]
theorem Interval.add_ub [AddZero α] (I J : Interval α) : (I.add J).ub = I.ub + J.ub := by
  rcases I with ⟨il, _ | iu⟩ <;> rcases J with ⟨jl, _ | ju⟩ <;> rfl

theorem Interval.add_mem [AddZero α] [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x y : β} {I J : Interval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    x + y ∈ (I.add J).map f := by
  grind [Interval.add, add_le_add]

/-- Negate an interval. -/
def Interval.neg [Neg α] (I : Interval α) : Interval α where
  lb := match I.ub with
    | .some a => .some (-a)
    | ⊤ => ⊥
  ub := match I.lb with
    | .some a => .some (-a)
    | ⊥ => ⊤

theorem Interval.neg_mem [AddGroup α] [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x : β} {I : Interval α} (hx : x ∈ I.map f) : -x ∈ I.neg.map f := by
  grind [Interval.neg, neg_le_neg_iff]

/-- Take the absolute value of an interval. -/
def Interval.abs [Zero α] [Neg α] [LinearOrder α] (I : Interval α) : Interval α :=
  match I.lb with
  | .some lb =>
    if 0 ≤ lb then
      I
    else
      match I.ub with
      | .some ub => if ub ≤ 0 then  ⟨.some (-ub), .some (-lb)⟩ else ⟨0, .some (max (-lb) ub)⟩
      | ⊤ => Interval.Ici 0
  | ⊥ =>
    let lb := match I.ub with
      | .some ub => if ub ≤ 0 then .some (-ub) else 0
      | ⊤ => 0
    Interval.Ici lb

theorem Interval.abs_mem [Zero α] [Neg α] [LinearOrder α] [AddCommGroup β]
    [LinearOrder β] [IsOrderedAddMonoid β] (f : α ↪o β) (map_zero : f 0 = 0)
    (map_neg : ∀ a, f (-a) = -f a) {x : β} {I : Interval α} (hx : x ∈ I.map f) :
    |x| ∈ I.abs.map f := by
  fun_cases Interval.abs with grind [Interval.Ici, abs_le']

theorem Interval.abs_lb_nonneg {α : Type*} [AddGroup α] [LinearOrder α] [AddLeftMono α]
    (I : Interval α) : 0 ≤ I.abs.lb := by
  grind [Interval.abs, Interval.Ici, neg_nonneg]

/-- Subtract one interval from another. -/
def Interval.sub [Sub α] (I J : Interval α) : Interval α where
  lb := match I.lb, J.ub with
    | .some a, .some b => .some (a - b)
    | _, _ => ⊥
  ub := match I.ub, J.lb with
    | .some a, .some b => .some (a - b)
    | _, _ => ⊤

theorem Interval.sub_eq_add_neg [AddGroup α] (I J : Interval α) : I.sub J = I.add J.neg := by
  grind [Interval.sub, Interval.add, Interval.neg, _root_.sub_eq_add_neg]

theorem Interval.sub_mem [AddGroup α] [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x y : β} {I J : Interval α}
    (hx : x ∈ I.map f) (hy : y ∈ J.map f) : x - y ∈ (I.sub J).map f := by
  rw [_root_.sub_eq_add_neg, Interval.sub_eq_add_neg]
  exact Interval.add_mem f hx (Interval.neg_mem f hy)

/-- Multiply two finite or infinite interval bounds. -/
def Interval.mulBound [Mul α] [Zero α] [DecidableEq α] :
    Option α → Option α → Option α
  | some a, some b => some (a * b)
  | some a, none => if a = 0 then some 0 else none
  | none, some b => if b = 0 then some 0 else none
  | none, none => none

@[to_dual le_map_mulBound]
theorem Interval.map_mulBound_le [Mul α] [Zero α] [DecidableEq α] [LE β]
    (f : α → β) (a b : Option α) {z : β}
    (hmul : ∀ x y, a = some x → b = some y → f (x * y) ≤ z)
    (hzero : (a = none ∧ b = some 0 ∨ a = some 0 ∧ b = none) → f 0 ≤ z) :
    WithBot.map f ((WithBot.toOption α).symm <| Interval.mulBound a b) ≤ z := by
  cases a <;> cases b <;> simp_all [mulBound, WithBot.map_eq_some_iff, WithBot.le_coe_iff]

/-- Multiply two intervals. -/
def Interval.mul [Mul α] [Zero α] [LinearOrder α] (I J : Interval α) : Interval α :=
  if 0 ≤ I.lb then
    if 0 ≤ J.lb then
      ⟨(WithBot.toOption α).symm <| Interval.mulBound (I.lb.toOption α) (J.lb.toOption α),
        (WithTop.toOption α).symm <| Interval.mulBound (I.ub.toOption α) (J.ub.toOption α)⟩
    else if J.ub ≤ 0 then
      ⟨(WithBot.toOption α).symm <| Interval.mulBound (I.ub.toOption α) (J.lb.toOption α),
        (WithTop.toOption α).symm <| Interval.mulBound (I.lb.toOption α) (J.ub.toOption α)⟩
    else
      ⟨(WithBot.toOption α).symm <| Interval.mulBound (I.ub.toOption α) (J.lb.toOption α),
        (WithTop.toOption α).symm <| Interval.mulBound (I.ub.toOption α) (J.ub.toOption α)⟩
  else if I.ub ≤ 0 then
    if 0 ≤ J.lb then
      ⟨(WithBot.toOption α).symm <| Interval.mulBound (I.lb.toOption α) (J.ub.toOption α),
        (WithTop.toOption α).symm <| Interval.mulBound (I.ub.toOption α) (J.lb.toOption α)⟩
    else if J.ub ≤ 0 then
      ⟨(WithBot.toOption α).symm <| Interval.mulBound (I.ub.toOption α) (J.ub.toOption α),
        (WithTop.toOption α).symm <| Interval.mulBound (I.lb.toOption α) (J.lb.toOption α)⟩
    else
      ⟨(WithBot.toOption α).symm <| Interval.mulBound (I.lb.toOption α) (J.ub.toOption α),
        (WithTop.toOption α).symm <| Interval.mulBound (I.lb.toOption α) (J.lb.toOption α)⟩
  else
    if 0 ≤ J.lb then
      ⟨(WithBot.toOption α).symm <| Interval.mulBound (I.lb.toOption α) (J.ub.toOption α),
        (WithTop.toOption α).symm <| Interval.mulBound (I.ub.toOption α) (J.ub.toOption α)⟩
    else if J.ub ≤ 0 then
      ⟨(WithBot.toOption α).symm <| Interval.mulBound (I.ub.toOption α) (J.lb.toOption α),
        (WithTop.toOption α).symm <| Interval.mulBound (I.lb.toOption α) (J.lb.toOption α)⟩
    else
      ⟨min ((WithBot.toOption α).symm <| Interval.mulBound (I.lb.toOption α) (J.ub.toOption α))
          ((WithBot.toOption α).symm <| Interval.mulBound (I.ub.toOption α) (J.lb.toOption α)),
        max ((WithTop.toOption α).symm <| Interval.mulBound (I.lb.toOption α) (J.lb.toOption α))
          ((WithTop.toOption α).symm <| Interval.mulBound (I.ub.toOption α) (J.ub.toOption α))⟩

theorem Interval.mul_mem [Mul α] [Zero α] [LinearOrder α] [Ring β] [LinearOrder β]
    [IsStrictOrderedRing β] (f : α ↪o β) (map_zero : f 0 = 0)
    (map_mul : ∀ a b, f (a * b) = f a * f b) {x y : β} {I J : Interval α}
    (hx : x ∈ I.map f) (hy : y ∈ J.map f) : x * y ∈ (I.mul J).map f := by
  unfold Interval.mul
  split_ifs <;> constructor
  · apply Interval.map_mulBound_le <;> grind [mul_le_mul, WithBot.toOption]
  · apply Interval.le_map_mulBound <;> grind [mul_le_mul, WithTop.toOption]
  · apply Interval.map_mulBound_le <;> grind [mul_le_mul_of_nonneg_of_nonpos, WithTop.toOption,
      WithBot.toOption]
  · apply Interval.le_map_mulBound <;> grind [mul_le_mul_of_nonneg_of_nonpos, WithTop.toOption,
      WithBot.toOption]
  · apply Interval.map_mulBound_le <;> grind [mul_le_mul_of_nonneg_of_nonpos, WithTop.toOption,
      WithBot.toOption]
  · apply Interval.le_map_mulBound <;> grind [mul_le_mul_of_nonneg, WithTop.toOption]
  · apply Interval.map_mulBound_le <;> grind [mul_le_mul_of_nonpos_of_nonneg, WithTop.toOption,
      WithBot.toOption]
  · apply Interval.le_map_mulBound <;> grind [mul_le_mul_of_nonpos_of_nonneg, WithTop.toOption,
      WithBot.toOption]
  · apply Interval.map_mulBound_le <;> grind [mul_le_mul_of_nonpos_of_nonpos', WithTop.toOption]
  · apply Interval.le_map_mulBound <;> grind [mul_le_mul_of_nonpos_of_nonpos, WithBot.toOption]
  · apply Interval.map_mulBound_le <;> grind [mul_le_mul_of_nonpos_of_nonneg, WithTop.toOption,
      WithBot.toOption]
  · apply Interval.le_map_mulBound <;> grind [mul_le_mul_of_nonpos_of_nonpos', WithBot.toOption]
  · apply Interval.map_mulBound_le <;> grind [mul_le_mul_of_nonpos_of_nonneg'', WithTop.toOption,
      WithBot.toOption]
  · apply Interval.le_map_mulBound <;> grind [mul_le_mul, WithTop.toOption]
  · apply Interval.map_mulBound_le <;> grind [mul_le_mul_of_nonneg_of_nonpos', WithTop.toOption,
      WithBot.toOption]
  · apply Interval.le_map_mulBound <;> grind [mul_le_mul_of_nonpos_of_nonpos, WithBot.toOption]
  · by_cases hy0 : 0 ≤ y
    · apply (f.monotone.withBot_map (min_le_left _ _)).trans
      apply Interval.map_mulBound_le <;> grind [mul_le_mul_of_nonpos_of_nonneg'', WithTop.toOption,
      WithBot.toOption]
    · apply (f.monotone.withBot_map (min_le_right _ _)).trans
      apply Interval.map_mulBound_le <;> grind [mul_le_mul_of_nonneg_of_nonpos', WithTop.toOption,
      WithBot.toOption]
  · by_cases hy0 : 0 ≤ y
    · apply (f.monotone.withTop_map (le_max_right _ _)).trans'
      apply Interval.le_map_mulBound <;> grind [mul_le_mul_of_nonneg', WithTop.toOption]
    · apply (f.monotone.withTop_map (le_max_left _ _)).trans'
      apply Interval.le_map_mulBound <;> grind [mul_le_mul_of_nonpos_of_nonpos, WithBot.toOption]

/-- Raise an interval to a natural-number power. -/
def Interval.pow [Pow α ℕ] [Zero α] [One α] [Neg α] [LinearOrder α]
    (I : Interval α) (n : ℕ) : Interval α :=
  if n = 0 then
    Interval.singleton 1
  else if n % 2 = 1 || 0 ≤ I.lb then
    I.map (· ^ n)
  else if I.ub ≤ 0 then
    let lb := match I.ub with | .some ub => .some (ub ^ n) | ⊤ => ⊥
    let ub := match I.lb with | .some lb => .some (lb ^ n) | ⊥ => ⊤
    ⟨lb, ub⟩
  else
    let ub := match I.lb, I.ub with
      | .some lb, .some ub => .some (max (-lb) ub ^ n)
      | _, _ => ⊤
    ⟨0, ub⟩

theorem Interval.pow_mem [Pow α ℕ] [Zero α] [One α] [Neg α] [LinearOrder α]
    [Ring β] [LinearOrder β] [IsStrictOrderedRing β] (f : α ↪o β)
    (map_zero : f 0 = 0) (map_one : f 1 = 1) (map_neg : ∀ a, f (-a) = -f a)
    (map_pow : ∀ a n, f (a ^ n) = f a ^ n) (n : ℕ) {x : β} {I : Interval α}
    (hx : x ∈ I.map f) : x ^ n ∈ (I.pow n).map f := by
  have ⟨hl, hu⟩ := (Interval.mem_map_iff f).mp hx
  unfold Interval.pow
  split_ifs with h0 hsign hneg
  · simp [h0, Interval.singleton, Interval.map, map_one]
  · simp only [Interval.map_map, Interval.mem_map_iff, Function.comp_apply, map_pow]
    obtain hn | hpos : Odd n ∨ 0 ≤ I.lb := by simpa [Nat.odd_iff] using hsign
    · simpa [hn.pow_le_pow] using And.intro hl hu
    · have hx0 : 0 ≤ x := by simpa [map_zero] using (f.monotone.withBot_map hpos).trans hx.1
      constructor <;> intro a ha
      · apply pow_le_pow_left₀ _ (hl _ ha) n
        simpa [ha, map_zero] using f.monotone.withBot_map hpos
      · exact pow_le_pow_left₀ hx0 (hu _ ha) n
  all_goals obtain ⟨hn, _⟩ : Even n ∧ ¬0 ≤ I.lb := by grind
  · obtain ⟨ub, hub, hub0⟩ := WithTop.le_coe_iff.mp hneg
    have hub0 : f ub ≤ 0 := by simpa [map_zero] using f.monotone hub0
    constructor
    · simpa [hub, Interval.map, map_pow] using
        hn.pow_le_pow_of_nonpos hub0 (hu _ hub)
    · cases h : I.lb with
      | bot => exact le_top
      | coe lb =>
        simpa [Interval.map, map_pow] using
          hn.pow_le_pow_of_nonpos ((hu _ hub).trans hub0) (hl _ h)
  · constructor
    · simpa [Interval.map, map_zero] using hn.pow_nonneg x
    · rcases I with ⟨_ | lb, _ | ub⟩ <;> try exact le_top
      apply WithTop.coe_le_coe.mpr
      rw [map_pow, f.monotone.map_max, map_neg, ← hn.pow_abs x]
      apply pow_le_pow_left₀ (abs_nonneg x)
      rw [abs_le']
      simp [le_max_iff, hl _ rfl, hu _ rfl]

/-- Check if `r x y` is false is implied by `x ∈ I` and `y ∈ J` -/
def Interval.orderRelFalse (r : α → α → Prop) [DecidableRel r]
    (I J : Interval α) : IntervalBool :=
  match I.lb, J.ub with
  | .some il, .some ju => if r il ju then .undetermined else .false
  | _, _ => .undetermined

theorem Interval.orderRelFalse_mem [Preorder β] {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [Trans (· ≤ ·) s s] [Trans s (· ≤ ·) s] (f : r ↪r s)
    {x y : β} {I J : Interval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    s x y ∈ Interval.orderRelFalse r I J := by
  rcases I with ⟨_ | il, iu⟩
  · simp [Interval.orderRelFalse]
  rcases J with ⟨jl, _ | ju⟩
  · simp [Interval.orderRelFalse]
  dsimp [Interval.orderRelFalse]
  split_ifs with h
  · simp
  · exact IntervalBool.mem_false fun hxy ↦ h <| f.map_rel_iff.mp <|
      trans (Interval.map_lb_le f hx) (trans hxy (Interval.le_map_ub f hy))

/-- Check if `r x y` is implied (true or false) by `x ∈ I` and `y ∈ J`. -/
def Interval.orderRel (r : α → α → Prop) [DecidableRel r]
    (I J : Interval α) : IntervalBool :=
  match I.ub, J.lb with
  | .some iu, .some jl =>
      if r iu jl then
        .true
      else
        Interval.orderRelFalse r I J
  | _, _ => Interval.orderRelFalse r I J

theorem Interval.orderRel_mem [Preorder β] {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [Trans (· ≤ ·) s s] [Trans s (· ≤ ·) s] (f : r ↪r s)
    {x y : β} {I J : Interval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    s x y ∈ Interval.orderRel r I J := by
  have hFalse := Interval.orderRelFalse_mem f hx hy
  rcases I with ⟨il, _ | iu⟩
  · exact hFalse
  rcases J with ⟨_ | jl, ju⟩
  · exact hFalse
  dsimp [Interval.orderRel]
  split_ifs with h
  · apply IntervalBool.mem_true
    exact trans (Interval.le_map_ub f hx) <| trans (f.map_rel_iff.mpr h) (Interval.map_lb_le f hy)
  · exact hFalse

/-- Check if `x ≤ y` is implied (true or false) by `x ∈ I` and `y ∈ J` -/
def Interval.le [LE α] [DecidableLE α] (I J : Interval α) : IntervalBool :=
  match I.ub, J.lb with
  | .some iu, .some jl =>
      if iu ≤ jl then .true
      else
        match I.lb, J.ub with
        | .some il, .some ju => if il ≤ ju then .undetermined else .false
        | _, _ => .undetermined
  | _, _ =>
      match I.lb, J.ub with
      | .some il, .some ju => if il ≤ ju then .undetermined else .false
      | _, _ => .undetermined

theorem Interval.le_mem [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {x y : β} {I J : Interval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x ≤ y) ∈ I.le J :=
  Interval.orderRel_mem f hx hy

/-- Check if `x < y` is implied (true or false) by `x ∈ I` and `y ∈ J`. -/
def Interval.lt [LT α] [DecidableLT α] (I J : Interval α) : IntervalBool :=
  match I.ub, J.lb with
  | .some iu, .some jl =>
      if iu < jl then .true
      else
        match I.lb, J.ub with
        | .some il, .some ju => if il < ju then .undetermined else .false
        | _, _ => .undetermined
  | _, _ =>
      match I.lb, J.ub with
      | .some il, .some ju => if il < ju then .undetermined else .false
      | _, _ => .undetermined

theorem Interval.lt_mem [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {x y : β} {I J : Interval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x < y) ∈ I.lt J :=
  Interval.orderRel_mem f.ltEmbedding hx hy

/-- Check if `x = y` is implied (true or false) by `x ∈ I` and `y ∈ J`. -/
def Interval.eq [LE α] [DecidableLE α] (I J : Interval α) : IntervalBool :=
  (I.le J).and (J.le I)

theorem Interval.eq_mem [Preorder α] [PartialOrder β] [DecidableLE α] (f : α ↪o β)
    {x y : β} {I J : Interval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x = y) ∈ I.eq J := by
  apply ToSet.mem_of_eq_of_mem (propext le_antisymm_iff)
  exact IntervalBool.and_mem (Interval.le_mem f hx hy) (Interval.le_mem f hy hx)

theorem Interval.mem_Ici [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {a x : β} {I J : Interval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f) :
    (x ∈ Set.Ici a) ∈ I.le J := Interval.le_mem f ha hx

theorem Interval.mem_Ioi [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {a x : β} {I J : Interval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f) :
    (x ∈ Set.Ioi a) ∈ I.lt J := Interval.lt_mem f ha hx

theorem Interval.mem_Iic [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {b x : β} {I J : Interval α} (hx : x ∈ I.map f) (hb : b ∈ J.map f) :
    (x ∈ Set.Iic b) ∈ I.le J := Interval.le_mem f hx hb

theorem Interval.mem_Iio [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {b x : β} {I J : Interval α} (hx : x ∈ I.map f) (hb : b ∈ J.map f) :
    (x ∈ Set.Iio b) ∈ I.lt J := Interval.lt_mem f hx hb

theorem Interval.mem_Icc [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {a b x : β} {I J K : Interval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Icc a b) ∈ (I.le J).and (J.le K) :=
  IntervalBool.and_mem (Interval.le_mem f ha hx) (Interval.le_mem f hx hb)

theorem Interval.mem_Ico [Preorder α] [Preorder β] [DecidableLE α] [DecidableLT α]
    (f : α ↪o β) {a b x : β} {I J K : Interval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Ico a b) ∈ (I.le J).and (J.lt K) :=
  IntervalBool.and_mem (Interval.le_mem f ha hx) (Interval.lt_mem f hx hb)

theorem Interval.mem_Ioc [Preorder α] [Preorder β] [DecidableLE α] [DecidableLT α]
    (f : α ↪o β) {a b x : β} {I J K : Interval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Ioc a b) ∈ (I.lt J).and (J.le K) :=
  IntervalBool.and_mem (Interval.lt_mem f ha hx) (Interval.le_mem f hx hb)

theorem Interval.mem_Ioo [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {a b x : β} {I J K : Interval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f)
    (hb : b ∈ K.map f) : (x ∈ Set.Ioo a b) ∈ (I.lt J).and (J.lt K) :=
  IntervalBool.and_mem (Interval.lt_mem f ha hx) (Interval.lt_mem f hx hb)

end Inclusion
