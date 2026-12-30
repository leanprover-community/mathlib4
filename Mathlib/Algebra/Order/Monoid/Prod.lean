/-
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro, Johannes Hölzl
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Order.Group.Synonym
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Order.Prod.Lex.Basic

/-! # Products of ordered monoids -/

public section

assert_not_exists MonoidWithZero

namespace Prod

variable {α β : Type*} [Mul α] [Mul β]

@[to_additive]
instance [Preorder α] [MulLeftMono α] [Preorder β] [MulLeftMono β] : MulLeftMono (α × β) where
  elim a b c := by
    simp only [ge_iff_le, le_def, fst_mul, snd_mul, and_imp]
    exact fun h1 h2 ↦ ⟨mul_le_mul_right h1 _, mul_le_mul_right h2 _⟩

@[to_additive]
instance [Preorder α] [MulRightMono α] [Preorder β] [MulRightMono β] : MulRightMono (α × β) where
  elim a b c := by
    simp only [ge_iff_le, le_def, fst_mul, snd_mul, and_imp]
    exact fun h1 h2 ↦ ⟨mul_le_mul_left h1 _, mul_le_mul_left h2 _⟩

@[to_additive]
instance [PartialOrder α] [MulLeftStrictMono α] [PartialOrder β] [MulLeftStrictMono β] :
    MulLeftStrictMono (α × β) where
  elim a b c := by
    let := mulLeftMono_of_mulLeftStrictMono β
    let := mulLeftMono_of_mulLeftStrictMono α
    simp only [gt_iff_lt, lt_iff, fst_mul, snd_mul]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨mul_lt_mul_right h1 _, mul_le_mul_right h2 _⟩
    · exact Or.inr ⟨mul_le_mul_right h1 _, mul_lt_mul_right h2 _⟩

@[to_additive]
instance [PartialOrder α] [MulRightStrictMono α] [PartialOrder β] [MulRightStrictMono β] :
    MulRightStrictMono (α × β) where
  elim a b c := by
    let := mulRightMono_of_mulRightStrictMono β
    let := mulRightMono_of_mulRightStrictMono α
    simp only [gt_iff_lt, lt_iff, fst_mul, snd_mul]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨mul_lt_mul_left h1 _, mul_le_mul_left h2 _⟩
    · exact Or.inr ⟨mul_le_mul_left h1 _, mul_lt_mul_left h2 _⟩

variable {α β : Type*}

@[to_additive]
instance [CommMonoid α] [Preorder α] [IsOrderedMonoid α]
    [CommMonoid β] [Preorder β] [IsOrderedMonoid β] : IsOrderedMonoid (α × β) where
  mul_le_mul_left _ _ h _ := ⟨mul_le_mul_left h.1 _, mul_le_mul_left h.2 _⟩

@[to_additive]
instance instIsOrderedCancelMonoid
    [CommMonoid α] [Preorder α] [IsOrderedCancelMonoid α]
    [CommMonoid β] [Preorder β] [IsOrderedCancelMonoid β] :
    IsOrderedCancelMonoid (α × β) :=
  { le_of_mul_le_mul_left :=
      fun _ _ _ h ↦ ⟨le_of_mul_le_mul_left' h.1, le_of_mul_le_mul_left' h.2⟩ }

@[to_additive]
instance [LE α] [LE β] [Mul α] [Mul β] [ExistsMulOfLE α] [ExistsMulOfLE β] :
    ExistsMulOfLE (α × β) :=
  ⟨fun h =>
    let ⟨c, hc⟩ := exists_mul_of_le h.1
    let ⟨d, hd⟩ := exists_mul_of_le h.2
    ⟨(c, d), Prod.ext hc hd⟩⟩

@[to_additive]
instance [Mul α] [LE α] [CanonicallyOrderedMul α]
    [Mul β] [LE β] [CanonicallyOrderedMul β] : CanonicallyOrderedMul (α × β) where
  le_mul_self := fun _ _ ↦ le_def.mpr ⟨le_mul_self, le_mul_self⟩
  le_self_mul := fun _ _ ↦ le_def.mpr ⟨le_self_mul, le_self_mul⟩

namespace Lex

@[to_additive]
instance isOrderedMonoid [CommMonoid α] [Preorder α] [MulLeftStrictMono α]
    [CommMonoid β] [Preorder β] [IsOrderedMonoid β] :
    IsOrderedMonoid (α ×ₗ β) where
  mul_le_mul_left _ _ hxy z := (le_iff.1 hxy).elim
    (fun hxy => left _ _ <| mul_lt_mul_left hxy _)
    (fun hxy => le_iff.2 <|
      Or.inr ⟨by simp only [ofLex_mul, fst_mul, hxy.1], mul_le_mul_left hxy.2 _⟩)

@[to_additive]
instance isOrderedCancelMonoid [CommMonoid α] [PartialOrder α] [IsOrderedCancelMonoid α]
    [CommMonoid β] [PartialOrder β] [IsOrderedCancelMonoid β] :
    IsOrderedCancelMonoid (α ×ₗ β) where
  le_of_mul_le_mul_left _ _ _ hxyz := (le_iff.1 hxyz).elim
    (fun hxy => left _ _ <| lt_of_mul_lt_mul_left' hxy)
    (fun hxy => le_iff.2 <| Or.inr ⟨mul_left_cancel hxy.1, le_of_mul_le_mul_left' hxy.2⟩)

variable [Mul α] [Preorder α] [Mul β] [Preorder β]

@[to_additive]
instance [MulLeftStrictMono α] [MulLeftMono β] : MulLeftMono (α ×ₗ β) where
  elim a b c := by
    simp only [ge_iff_le, le_iff, ofLex_mul, fst_mul, snd_mul]
    rintro (h | ⟨h1, h2⟩)
    · exact Or.inl <| mul_lt_mul_right h _
    · exact Or.inr ⟨h1 ▸ rfl, mul_le_mul_right h2 _⟩

@[to_additive]
instance [MulRightStrictMono α] [MulRightMono β] : MulRightMono (α ×ₗ β) where
  elim a b c := by
    simp only [ge_iff_le, le_iff, ofLex_mul, fst_mul, snd_mul]
    rintro (h | ⟨h1, h2⟩)
    · exact Or.inl <| mul_lt_mul_left h _
    · exact Or.inr ⟨h1 ▸ rfl, mul_le_mul_left h2 _⟩

@[to_additive]
instance [MulLeftStrictMono α] [MulLeftStrictMono β] : MulLeftStrictMono (α ×ₗ β) where
  elim a b c := by
    simp only [gt_iff_lt, lt_iff, ofLex_mul, fst_mul, snd_mul]
    rintro (h | ⟨h1, h2⟩)
    · exact Or.inl <| mul_lt_mul_right h _
    · exact Or.inr ⟨h1 ▸ rfl, mul_lt_mul_right h2 _⟩

@[to_additive]
instance [MulRightStrictMono α] [MulRightStrictMono β] : MulRightStrictMono (α ×ₗ β) where
  elim a b c := by
    simp only [gt_iff_lt, lt_iff, ofLex_mul, fst_mul, snd_mul]
    rintro (h | ⟨h1, h2⟩)
    · exact Or.inl <| mul_lt_mul_left h _
    · exact Or.inr ⟨h1 ▸ rfl, mul_lt_mul_left h2 _⟩

end Lex

end Prod
