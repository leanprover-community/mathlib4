/-
Copyright (c) 2019 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes
-/
module

public import Mathlib.Order.Lex
public import Mathlib.Order.WellFounded
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Common

/-!
# Lexicographic order on Pi types

This file defines the lexicographic and colexicographic orders for Pi types.

* In the lexicographic order, `a` is less than `b` if `a i = b i` for all `i` up to some point
  `k`, and `a k < b k`.
* In the colexicographic order, `a` is less than `b` if `a i = b i` for all `i` above some point
  `k`, and `a k < b k`.

## Notation

* `Πₗ i, α i`: Pi type equipped with the lexicographic order. Type synonym of `Π i, α i`.

## See also

Related files are:

* `Data.Finset.Colex`: Colexicographic order on finite sets.
* `Data.List.Lex`: Lexicographic order on lists.
* `Order.Sigma`: Lexicographic order on `Σₗ i, α i`.
* `Order.PSigma`: Lexicographic order on `Σₗ' i, α i`.
* `Order.Prod.Lex.Basic`: Lexicographic order on `α × β`.
-/

@[expose] public section

assert_not_exists Monoid

variable {ι : Type*} {β : ι → Type*} (r : ι → ι → Prop) (s : ∀ {i}, β i → β i → Prop)

namespace Pi

/--
The lexicographic relation on `Π i : ι, β i`, where `ι` is ordered by `r`,
and each `β i` is ordered by `s`.

The `<` relation on `Lex (∀ i, β i)` is `Pi.Lex (· < ·) (· < ·)`, while the `<` relation on
`Colex (∀ i, β i)` is `Pi.Lex (· > ·) (· < ·)`.
-/
protected def Lex (x y : ∀ i, β i) : Prop :=
  ∃ i, (∀ j, r j i → x j = y j) ∧ s (x i) (y i)

/- This unfortunately results in a type that isn't delta-reduced, so we keep the notation out of the
basic API, just in case -/
/-- The notation `Πₗ i, α i` refers to a pi type equipped with the lexicographic order. -/
-- The type ascription on `p` lets the delaborator generator elaborate the expansion.
notation3 "Πₗ " (...) ", " r:(scoped p => Lex (∀ i, (p : (_ : (_ : Type _)) → Type _) i)) =>
  r

theorem lex_lt_of_lt_of_preorder [∀ i, Preorder (β i)] {r} (hwf : WellFounded r) {x y : ∀ i, β i}
    (hlt : x < y) : ∃ i, (∀ j, r j i → x j ≤ y j ∧ y j ≤ x j) ∧ x i < y i :=
  let h' := Pi.lt_def.1 hlt
  let ⟨i, hi, hl⟩ := hwf.has_min {i | x i < y i} h'.2
  ⟨i, fun j hj => ⟨h'.1 j, not_not.1 fun h => hl j (lt_of_le_not_ge (h'.1 j) h) hj⟩, hi⟩

theorem lex_lt_of_lt [∀ i, PartialOrder (β i)] {r} (hwf : WellFounded r) {x y : ∀ i, β i}
    (hlt : x < y) : Pi.Lex r (· < ·) x y := by
  simp_rw [Pi.Lex, le_antisymm_iff]
  exact lex_lt_of_lt_of_preorder hwf hlt

theorem lex_iff_of_unique [Unique ι] [∀ i, LT (β i)] {r} [Std.Irrefl r] {x y : ∀ i, β i} :
    Pi.Lex r (· < ·) x y ↔ x default < y default := by
  simp [Pi.Lex, Unique.forall_iff, Unique.exists_iff, irrefl]

theorem trichotomous_lex [∀ i, Std.Trichotomous (α := β i) s] [wf : WellFounded r] :
    Std.Trichotomous (Pi.Lex r @s) where
  trichotomous a b hab hba := by
    by_contra! h
    rw [Function.ne_iff] at h
    let i := wf.min {i | a i ≠ b i} h
    have hri j (hr : r j i) : a j = b j := not_not.mp (fun h => wf.not_lt_min _ (by grind) hr)
    have := Std.Trichotomous.trichotomous (a i) (b i) (hab ⟨i, hri, ·⟩)
    exact hba ⟨i, (hri · · |>.symm), Not.imp_symm this <| wf.min_mem {i | a i ≠ b i} h⟩

/-
These instances are leaky because `Lex (∀ i, β i)`/`Colex (∀ i, β i)` leaks through to  `∀ i, β i`.
So, we mark them `@[semireducible]`.
-/
set_option allowUnsafeReducibility true in
set_option warn.classDefReducibility false in
@[semireducible]
instance [LT ι] [∀ a, LT (β a)] : LT (Lex (∀ i, β i)) :=
  ⟨Pi.Lex (· < ·) (· < ·)⟩

set_option allowUnsafeReducibility true in
set_option warn.classDefReducibility false in
@[semireducible]
instance [LT ι] [∀ a, LT (β a)] : LT (Colex (∀ i, β i)) :=
  ⟨Pi.Lex (· > ·) (· < ·)⟩

-- If `Lex` and `Colex` are ever made into one-field structures, we need a `CoeFun` instance.
-- This will make `x i` syntactically equal to `ofLex x i` for `x : Πₗ i, α i`, thus making
-- the following theorems redundant.

@[simp] theorem toLex_apply (x : ∀ i, β i) (i : ι) : toLex x i = x i := rfl
@[simp] theorem ofLex_apply (x : Lex (∀ i, β i)) (i : ι) : ofLex x i = x i := rfl

@[simp] theorem toColex_apply (x : ∀ i, β i) (i : ι) : toColex x i = x i := rfl
@[simp] theorem ofColex_apply (x : Colex (∀ i, β i)) (i : ι) : ofColex x i = x i := rfl

theorem Lex.lt_iff_of_unique [Unique ι] [∀ i, LT (β i)] [Preorder ι] {x y : Lex (∀ i, β i)} :
    x < y ↔ x default < y default :=
  lex_iff_of_unique

theorem Colex.lt_iff_of_unique [Unique ι] [∀ i, LT (β i)] [Preorder ι] {x y : Colex (∀ i, β i)} :
    x < y ↔ x default < y default :=
  lex_iff_of_unique

instance Lex.isStrictOrder [LinearOrder ι] [∀ a, PartialOrder (β a)] :
    IsStrictOrder (Lex (∀ i, β i)) (· < ·) where
  irrefl a := fun ⟨k, _, hk₂⟩ ↦ lt_irrefl (a k) hk₂
  trans a b c := by
    rintro ⟨N₁, lt_N₁, a_lt_b⟩ ⟨N₂, lt_N₂, b_lt_c⟩
    rcases lt_trichotomy N₁ N₂ with H | rfl | H
    · exact ⟨N₁, fun j hj ↦ (lt_N₁ _ hj).trans (lt_N₂ _ (hj.trans H)), lt_N₂ _ H ▸ a_lt_b⟩
    · exact ⟨N₁, fun j hj ↦ (lt_N₁ _ hj).trans (lt_N₂ _ hj), a_lt_b.trans b_lt_c⟩
    · exact ⟨N₂, fun j hj ↦ (lt_N₁ _ (hj.trans H)).trans (lt_N₂ _ hj), (lt_N₁ _ H).symm ▸ b_lt_c⟩

instance Colex.isStrictOrder [LinearOrder ι] [∀ a, PartialOrder (β a)] :
    IsStrictOrder (Colex (∀ i, β i)) (· < ·) where
  irrefl a := fun ⟨k, _, hk₂⟩ ↦ lt_irrefl (a k) hk₂
  trans a b c := by
    rintro ⟨N₁, gt_N₁, a_lt_b⟩ ⟨N₂, gt_N₂, b_lt_c⟩
    rcases lt_trichotomy N₁ N₂ with H | rfl | H
    · exact ⟨N₂, fun j hj ↦ (gt_N₁ _ (H.trans hj)).trans (gt_N₂ _ hj), (gt_N₁ _ H).symm ▸ b_lt_c⟩
    · exact ⟨N₁, fun j hj ↦ (gt_N₁ _ hj).trans (gt_N₂ _ hj), a_lt_b.trans b_lt_c⟩
    · exact ⟨N₁, fun j hj ↦ (gt_N₁ _ hj).trans (gt_N₂ _ (H.trans hj)), gt_N₂ _ H ▸ a_lt_b⟩

instance [LinearOrder ι] [∀ a, PartialOrder (β a)] : PartialOrder (Lex (∀ i, β i)) :=
  partialOrderOfSO (· < ·)

instance [LinearOrder ι] [∀ a, PartialOrder (β a)] : PartialOrder (Colex (∀ i, β i)) :=
  partialOrderOfSO (· < ·)

/-- `Lex (∀ i, α i)` is a linear order if the original order has well-founded `<`. -/
noncomputable instance Lex.linearOrder [LinearOrder ι] [WellFoundedLT ι]
    [∀ a, LinearOrder (β a)] : LinearOrder (Lex (∀ i, β i)) :=
  @linearOrderOfSTO (Πₗ i, β i) (· < ·)
    { trichotomous := (trichotomous_lex _ _).trichotomous } (Classical.decRel _)

/-- `Colex (∀ i, α i)` is a linear order if the original order has well-founded `>`. -/
noncomputable instance Colex.linearOrder [LinearOrder ι] [WellFoundedGT ι]
    [∀ a, LinearOrder (β a)] : LinearOrder (Colex (∀ i, β i)) :=
  @linearOrderOfSTO _ (· < ·)
    { trichotomous := (trichotomous_lex (· > ·) (· < ·)).1 } (Classical.decRel _)

set_option backward.isDefEq.respectTransparency false in
theorem lex_le_iff_of_unique [Unique ι] [LinearOrder ι] [∀ i, PartialOrder (β i)]
    {x y : Lex (∀ i, β i)} : x ≤ y ↔ x default ≤ y default := by
  simp_rw [le_iff_lt_or_eq, Pi.Lex.lt_iff_of_unique, ← ofLex_inj, funext_iff, Unique.forall_iff,
    ofLex_apply]

set_option backward.isDefEq.respectTransparency false in
theorem colex_le_iff_of_unique [Unique ι] [LinearOrder ι] [∀ i, PartialOrder (β i)]
    {x y : Colex (∀ i, β i)} : x ≤ y ↔ x default ≤ y default := by
  simp_rw [le_iff_lt_or_eq, Pi.Colex.lt_iff_of_unique, ← ofColex_inj, funext_iff, Unique.forall_iff,
    ofColex_apply]

section PartialOrder
variable [LinearOrder ι] {x : ∀ i, β i} {i : ι} {a : β i} [∀ i, PartialOrder (β i)]

open Function

section Lex
variable [WellFoundedLT ι]

theorem toLex_monotone : Monotone (@toLex (∀ i, β i)) := fun a b h =>
  or_iff_not_imp_left.2 fun hne =>
    let ⟨i, hi, hl⟩ := WellFounded.has_min inferInstance (r := (· < ·)) { i | a i ≠ b i }
      (Function.ne_iff.1 hne)
    ⟨i, fun j hj => by
      contrapose! hl
      exact ⟨j, hl, hj⟩, (h i).lt_of_ne hi⟩

theorem toLex_strictMono : StrictMono (@toLex (∀ i, β i)) := fun a b h =>
  let ⟨i, hi, hl⟩ := WellFounded.has_min inferInstance (r := (· < ·)) { i | a i ≠ b i }
    (Function.ne_iff.1 h.ne)
  ⟨i, fun j hj => by
    contrapose! hl
    exact ⟨j, hl, hj⟩, (h.le i).lt_of_ne hi⟩

@[simp]
theorem lt_toLex_update_self_iff : toLex x < toLex (update x i a) ↔ x i < a := by
  refine ⟨?_, fun h => toLex_strictMono <| lt_update_self_iff.2 h⟩
  rintro ⟨j, hj, h⟩
  dsimp at h
  obtain rfl : j = i := by
    by_contra H
    rw [update_of_ne H] at h
    exact h.false
  rwa [update_self] at h

@[simp]
theorem toLex_update_lt_self_iff : toLex (update x i a) < toLex x ↔ a < x i := by
  refine ⟨?_, fun h => toLex_strictMono <| update_lt_self_iff.2 h⟩
  rintro ⟨j, hj, h⟩
  dsimp at h
  obtain rfl : j = i := by
    by_contra H
    rw [update_of_ne H] at h
    exact h.false
  rwa [update_self] at h

@[simp]
theorem le_toLex_update_self_iff : toLex x ≤ toLex (update x i a) ↔ x i ≤ a := by
  change x = update x i a ∨ toLex x < toLex (update x i a) ↔ x i ≤ a
  rw [eq_update_self_iff, lt_toLex_update_self_iff, le_iff_eq_or_lt]

@[simp]
theorem toLex_update_le_self_iff : toLex (update x i a) ≤ toLex x ↔ a ≤ x i := by
  change update x i a = x ∨ toLex (update x i a) < toLex x ↔ a ≤ x i
  rw [update_eq_self_iff, toLex_update_lt_self_iff, le_iff_eq_or_lt]

end Lex

section Colex
variable [WellFoundedGT ι]

theorem toColex_monotone : Monotone (@toColex (∀ i, β i)) := fun a b h =>
  or_iff_not_imp_left.2 fun hne =>
    let ⟨i, hi, hl⟩ := WellFounded.has_min inferInstance (r := (· > ·)) { i | a i ≠ b i }
      (Function.ne_iff.1 hne)
    ⟨i, fun j hj => by
      contrapose! hl
      exact ⟨j, hl, hj⟩, (h i).lt_of_ne hi⟩

theorem toColex_strictMono : StrictMono (@toColex (∀ i, β i)) := fun a b h =>
  let ⟨i, hi, hl⟩ := WellFounded.has_min inferInstance (r := (· > ·)) { i | a i ≠ b i }
    (Function.ne_iff.1 h.ne)
  ⟨i, fun j hj => by
    contrapose! hl
    exact ⟨j, hl, hj⟩, (h.le i).lt_of_ne hi⟩

@[simp]
theorem lt_toColex_update_self_iff : toColex x < toColex (update x i a) ↔ x i < a := by
  refine ⟨?_, fun h => toColex_strictMono <| lt_update_self_iff.2 h⟩
  rintro ⟨j, hj, h⟩
  dsimp at h
  obtain rfl : j = i := by
    by_contra H
    rw [update_of_ne H] at h
    exact h.false
  rwa [update_self] at h

@[simp]
theorem toColex_update_lt_self_iff : toColex (update x i a) < toColex x ↔ a < x i := by
  refine ⟨?_, fun h => toColex_strictMono <| update_lt_self_iff.2 h⟩
  rintro ⟨j, hj, h⟩
  dsimp at h
  obtain rfl : j = i := by
    by_contra H
    rw [update_of_ne H] at h
    exact h.false
  rwa [update_self] at h

@[simp]
theorem le_toColex_update_self_iff : toColex x ≤ toColex (update x i a) ↔ x i ≤ a := by
  change x = update x i a ∨ toColex x < toColex (update x i a) ↔ x i ≤ a
  rw [eq_update_self_iff, lt_toColex_update_self_iff, le_iff_eq_or_lt]

@[simp]
theorem toColex_update_le_self_iff : toColex (update x i a) ≤ toColex x ↔ a ≤ x i := by
  change update x i a = x ∨ toColex (update x i a) < toColex x ↔ a ≤ x i
  rw [update_eq_self_iff, toColex_update_lt_self_iff, le_iff_eq_or_lt]

end Colex

end PartialOrder

section LinearOrder
variable [LinearOrder ι] {x y : ∀ i, β i} {i : ι} [∀ i, LinearOrder (β i)]

section Lex

theorem apply_le_of_toLex (hxy : toLex x ≤ toLex y) (h : ∀ j < i, x j = y j) : x i ≤ y i := by
  contrapose! hxy
  apply not_le_of_gt
  use i
  aesop

end Lex

section Colex

theorem apply_le_of_toColex (hxy : toColex x ≤ toColex y) (h : ∀ j > i, x j = y j) : x i ≤ y i := by
  contrapose! hxy
  apply not_le_of_gt
  use i
  aesop

end Colex

end LinearOrder

instance [LinearOrder ι] [WellFoundedLT ι] [∀ a, PartialOrder (β a)] [∀ a, OrderBot (β a)] :
    OrderBot (Lex (∀ a, β a)) where
  bot := toLex ⊥
  bot_le _ := toLex_monotone bot_le

instance [LinearOrder ι] [WellFoundedGT ι] [∀ a, PartialOrder (β a)] [∀ a, OrderBot (β a)] :
    OrderBot (Colex (∀ a, β a)) where
  bot := toColex ⊥
  bot_le _ := toColex_monotone bot_le

instance [LinearOrder ι] [WellFoundedLT ι] [∀ a, PartialOrder (β a)] [∀ a, OrderTop (β a)] :
    OrderTop (Lex (∀ a, β a)) where
  top := toLex ⊤
  le_top _ := toLex_monotone le_top

instance [LinearOrder ι] [WellFoundedGT ι] [∀ a, PartialOrder (β a)] [∀ a, OrderTop (β a)] :
    OrderTop (Colex (∀ a, β a)) where
  top := toColex ⊤
  le_top _ := toColex_monotone le_top

instance [LinearOrder ι] [WellFoundedLT ι] [∀ a, PartialOrder (β a)]
    [∀ a, BoundedOrder (β a)] : BoundedOrder (Lex (∀ a, β a)) where

instance [LinearOrder ι] [WellFoundedGT ι] [∀ a, PartialOrder (β a)]
    [∀ a, BoundedOrder (β a)] : BoundedOrder (Colex (∀ a, β a)) where

set_option backward.isDefEq.respectTransparency.types false in
instance [Preorder ι] [∀ i, LT (β i)] [∀ i, DenselyOrdered (β i)] :
    DenselyOrdered (Lex (∀ i, β i)) where
  dense _ a₂ l := by
    obtain ⟨i, h, hi⟩ := l
    obtain ⟨a, ha₁, ha₂⟩ := exists_between hi
    classical
      refine ⟨Function.update a₂ _ a, ⟨i, fun j hj => ?_, ?_⟩, i, fun j hj => ?_, ?_⟩
      · rw [h j hj]
        dsimp only at hj
        rw [Function.update_of_ne hj.ne a]
      · rwa [Function.update_self i a]
      · rw [Function.update_of_ne hj.ne a]
      · rwa [Function.update_self i a]

set_option backward.isDefEq.respectTransparency.types false in
instance [Preorder ι] [∀ i, LT (β i)] [∀ i, DenselyOrdered (β i)] :
    DenselyOrdered (Colex (∀ i, β i)) where
  dense _ a₂ l := by
    obtain ⟨i, h, hi⟩ := l
    obtain ⟨a, ha₁, ha₂⟩ := exists_between hi
    classical
      refine ⟨Function.update a₂ _ a, ⟨i, fun j hj => ?_, ?_⟩, i, fun j hj => ?_, ?_⟩
      · rw [h j hj]
        dsimp only at hj
        rw [Function.update_of_ne hj.ne' a]
      · rwa [Function.update_self i a]
      · rw [Function.update_of_ne hj.ne' a]
      · rwa [Function.update_self i a]

set_option backward.isDefEq.respectTransparency.types false in
theorem Lex.noMaxOrder' [Preorder ι] [∀ i, LT (β i)] (i : ι) [NoMaxOrder (β i)] :
    NoMaxOrder (Lex (∀ i, β i)) where
  exists_gt a := by
    let ⟨b, hb⟩ := exists_gt (a i)
    classical exact ⟨Function.update a i b, i, fun j hj ↦
      (Function.update_of_ne hj.ne b a).symm, by rwa [Function.update_self i b]⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem Colex.noMaxOrder' [Preorder ι] [∀ i, LT (β i)] (i : ι) [NoMaxOrder (β i)] :
    NoMaxOrder (Colex (∀ i, β i)) where
  exists_gt a := by
    let ⟨b, hb⟩ := exists_gt (a i)
    classical exact ⟨Function.update a i b, i, fun j hj ↦
      (Function.update_of_ne hj.ne' b a).symm, by rwa [Function.update_self i b]⟩

instance [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] [∀ i, PartialOrder (β i)]
    [∀ i, NoMaxOrder (β i)] : NoMaxOrder (Lex (∀ i, β i)) where
  exists_gt a :=
    let ⟨_, hb⟩ := exists_gt (ofLex a)
    ⟨_, toLex_strictMono hb⟩

instance [LinearOrder ι] [WellFoundedGT ι] [Nonempty ι] [∀ i, PartialOrder (β i)]
    [∀ i, NoMaxOrder (β i)] : NoMaxOrder (Colex (∀ i, β i)) where
  exists_gt a :=
    let ⟨_, hb⟩ := exists_gt (ofLex a)
    ⟨_, toColex_strictMono hb⟩

instance [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] [∀ i, PartialOrder (β i)]
    [∀ i, NoMinOrder (β i)] : NoMinOrder (Lex (∀ i, β i)) where
  exists_lt a :=
    let ⟨_, hb⟩ := exists_lt (ofLex a)
    ⟨_, toLex_strictMono hb⟩

set_option backward.isDefEq.respectTransparency.types false in
instance [LinearOrder ι] [WellFoundedGT ι] [Nonempty ι] [∀ i, PartialOrder (β i)]
    [∀ i, NoMinOrder (β i)] : NoMinOrder (Colex (∀ i, β i)) where
  exists_lt a :=
    let ⟨_, hb⟩ := exists_lt (ofLex a)
    ⟨_, toColex_strictMono hb⟩

/-- If we swap two strictly decreasing values in a function, then the result is lexicographically
smaller than the original function. -/
theorem lex_desc {α} [Preorder ι] [DecidableEq ι] [LT α] {f : ι → α} {i j : ι} (h₁ : i ≤ j)
    (h₂ : f j < f i) : toLex (f ∘ Equiv.swap i j) < toLex f :=
  ⟨i, fun _ hik ↦ congr(f $(Equiv.swap_apply_of_ne_of_ne hik.ne (hik.trans_le h₁).ne)), by
    simpa only [Pi.toLex_apply, Function.comp_apply, Equiv.swap_apply_left] using h₂⟩

/-- If we swap two strictly increasing values in a function, then the result is colexicographically
smaller than the original function. -/
theorem colex_asc {α} [Preorder ι] [DecidableEq ι] [LT α] {f : ι → α} {i j : ι} (h₁ : i ≤ j)
    (h₂ : f i < f j) : toColex (f ∘ Equiv.swap i j) < toColex f :=
  ⟨j, fun _ hik ↦ congr(f $(Equiv.swap_apply_of_ne_of_ne (h₁.trans_lt hik).ne' hik.ne')), by
    simpa only [Pi.toColex_apply, Function.comp_apply, Equiv.swap_apply_right] using h₂⟩

end Pi
