/-
Copyright (c) 2026 dringsim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dringsim
-/
module

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.DeMorgan.Basic

/-!
# De Morgan Heyting algebras

This file defines De Morgan Heyting algebras.

A De Morgan Heyting algebra is a Heyting algebra with a De Morgan negation `∼`.

## Typeclasses

* `DeMorganHeytingAlgebra`: De Morgan Heyting algebra.
* `DeMorganCoheytingAlgebra`: De Morgan Co-Heyting algebra.
* `DeMorganBiheytingAlgebra`: De Morgan Bi-Heyting algebra.
* `DeMorganBooleanAlgebra`: De Morgan Boolean algebra (Boolean algebra with a De Morgan negation `∼`
different from the complement operator `ᶜ`).

## References

* {cite "cignoli1975"}[Cignoli, Roberto, _Injective De Morgan and Kleene algebras_]
* {cite "iturrioz1982"}[Iturrioz, Luisa, _Modal Operators on Symmetrical Heyting Algebras_]
* {cite "MaMinghuiGuoJuntong2024"}[Ma, Minghui and Guo, Juntong, _Merging Intuitionistic and
De Morgan Logics_]

## Tags

De Morgan, Heyting, Boolean, algebra, negation
-/

@[expose] public section

open Function Order OrderDual

to_dual_name_hint Compl HNot
to_dual_name_hint SDiff HImp

universe u v

variable {ι α β : Type*} {x y : α}

/-- A De Morgan Heyting algebra is a Heyting algebra with a De Morgan negation `∼`. -/
class DeMorganHeytingAlgebra (α : Type*) extends HeytingAlgebra α, DeMorganAlgebra α

set_option linter.translate.warnInvalid false in
/-- A De Morgan Co-Heyting algebra is a Co-Heyting algebra with a De Morgan negation `∼`. -/
@[to_dual]
class DeMorganCoheytingAlgebra (α : Type*) extends CoheytingAlgebra α, DeMorganAlgebra α

/-- A De Morgan Bi-Heyting algebra is a Bi-Heyting algebra with a De Morgan negation `∼`. -/
class DeMorganBiheytingAlgebra (α : Type*) extends BiheytingAlgebra α, DeMorganAlgebra α

-- see Note [lower instance priority]
@[to_dual]
instance (priority := 100) DeMorganBiheytingAlgebra.toDeMorganHeytingAlgebra
    [h : DeMorganBiheytingAlgebra α] :
    DeMorganHeytingAlgebra α where
  __ := h

/-- Any De Morgan Heyting algebra is also a De Morgan Bi-Heyting algebra. -/
-- see Note [lower instance priority]
instance (priority := 100) DeMorganHeytingAlgebra.toDeMorganBiheytingAlgebra
    [h : DeMorganHeytingAlgebra α] :
    DeMorganBiheytingAlgebra α where
  __ := h
  sdiff x y := ∼(∼y ⇨ ∼x)
  sdiff_le_iff x y z := by
    conv =>
      lhs
      rw [← dmnot_le_dmnot_iff_le, dmnot_dmnot]
    conv =>
      rhs
      rw [← dmnot_le_dmnot_iff_le, dmnot_sup, inf_comm]
    simp
  hnot x := ∼(∼x ⇨ ⊥)
  top_sdiff x := by simp

/-- Any De Morgan Co-Heyting algebra is also a De Morgan Bi-Heyting algebra. -/
@[to_dual existing]
-- see Note [lower instance priority]
instance (priority := 100) DeMorganCoheytingAlgebra.toDeMorganBiheytingAlgebra
    [h : DeMorganCoheytingAlgebra α] :
    DeMorganBiheytingAlgebra α where
  __ := h
  himp x y := ∼(∼y \ ∼x)
  le_himp_iff x y z := by
    conv =>
      lhs
      rw [← dmnot_le_dmnot_iff_le, dmnot_dmnot]
    conv =>
      rhs
      rw [← dmnot_le_dmnot_iff_le, dmnot_inf, sup_comm]
    simp
  compl x := ∼(⊤ \ ∼x)
  himp_bot x := by simp

/-- Any Boolean algebra is a De Morgan algebra. We define this to allow a `BooleanAlgebra` to have
a De Morgan negation `∼` different from the complement operator `ᶜ`.-/
class DeMorganBooleanAlgebra (α : Type*) extends BooleanAlgebra α, DeMorganAlgebra α

-- see Note [lower instance priority]
instance (priority := 100) DeMorganBooleanAlgebra.toDeMorganBiheytingAlgebra
    [h : DeMorganBooleanAlgebra α] :
    DeMorganBiheytingAlgebra α where
  __ := h
  __ := BooleanAlgebra.toBiheytingAlgebra

instance OrderDual.instDeMorganCoheytingAlgebra [DeMorganHeytingAlgebra α] :
    DeMorganCoheytingAlgebra αᵒᵈ where

@[to_dual existing]
instance OrderDual.instDeMorganHeytingAlgebra [DeMorganCoheytingAlgebra α] :
    DeMorganHeytingAlgebra αᵒᵈ where

instance OrderDual.instDeMorganBiheytingAlgebra [DeMorganBiheytingAlgebra α] :
    DeMorganBiheytingAlgebra αᵒᵈ where

instance OrderDual.instDeMorganBooleanAlgebra [DeMorganBooleanAlgebra α] :
    DeMorganBooleanAlgebra αᵒᵈ where

instance Prod.instDeMorganHeytingAlgebra [DeMorganHeytingAlgebra α] [DeMorganHeytingAlgebra β] :
    DeMorganHeytingAlgebra (α × β) where

@[to_dual existing]
instance Prod.instDeMorganCoheytingAlgebra [DeMorganCoheytingAlgebra α]
    [DeMorganCoheytingAlgebra β] :
    DeMorganCoheytingAlgebra (α × β) where

instance Prod.instDeMorganBiheytingAlgebra [DeMorganBiheytingAlgebra α]
    [DeMorganBiheytingAlgebra β] :
    DeMorganBiheytingAlgebra (α × β) where

instance Prod.instDeMorganBooleanAlgebra [DeMorganBooleanAlgebra α] [DeMorganBooleanAlgebra β] :
    DeMorganBooleanAlgebra (α × β) where

instance Pi.instDeMorganHeytingAlgebra {ι : Type u} {α : ι → Type v}
    [∀ i, DeMorganHeytingAlgebra (α i)] :
    DeMorganHeytingAlgebra (∀ i, α i) where

@[to_dual existing]
instance Pi.instDeMorganCoheytingAlgebra {ι : Type u} {α : ι → Type v}
    [∀ i, DeMorganCoheytingAlgebra (α i)] :
    DeMorganCoheytingAlgebra (∀ i, α i) where

instance Pi.instDeMorganBiheytingAlgebra {ι : Type u} {α : ι → Type v}
    [∀ i, DeMorganBiheytingAlgebra (α i)] :
    DeMorganBiheytingAlgebra (∀ i, α i) where

instance Pi.instDeMorganBooleanAlgebra {ι : Type u} {α : ι → Type v}
    [∀ i, DeMorganBooleanAlgebra (α i)] :
    DeMorganBooleanAlgebra (∀ i, α i) where

section lift

-- See note [reducible non-instances]
/-- Pullback a `DeMorganHeytingAlgebra` along an injection. -/
protected abbrev Function.Injective.deMorganHeytingAlgebra [Max α] [Min α] [LE α] [LT α] [Top α]
    [Bot α] [Compl α] [HImp α] [DMNot α] [DeMorganHeytingAlgebra β] (f : α → β) (hf : Injective f)
    (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_top : f ⊤ = ⊤) (map_bot : f ⊥ = ⊥) (map_compl : ∀ a, f aᶜ = (f a)ᶜ)
    (map_himp : ∀ a b, f (a ⇨ b) = f a ⇨ f b) (map_dmnot : ∀ a, f (∼a) = ∼(f a)) :
    DeMorganHeytingAlgebra α where
  __ := hf.heytingAlgebra f le lt map_sup map_inf map_top map_bot map_compl map_himp
  __ := hf.deMorganAlgebra f le lt map_sup map_inf map_top map_bot map_dmnot

-- See note [reducible non-instances]
/-- Pullback a `DeMorganCoheytingAlgebra` along an injection. -/
@[to_dual existing]
protected abbrev Function.Injective.deMorganCoheytingAlgebra [Min α] [Max α] [LE α] [LT α] [Bot α]
    [Top α] [HNot α] [SDiff α] [DMNot α] [DeMorganCoheytingAlgebra β] (f : α → β) (hf : Injective f)
    (le : ∀ {x y}, f y ≤ f x ↔ y ≤ x) (lt : ∀ {x y}, f y < f x ↔ y < x)
    (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (map_bot : f ⊥ = ⊥) (map_top : f ⊤ = ⊤) (map_hnot : ∀ a, f (￢a) = ￢f a)
    (map_sdiff : ∀ a b, f (a \ b) = f a \ f b) (map_dmnot : ∀ a, f (∼a) = ∼(f a)) :
    DeMorganCoheytingAlgebra α where
  __ := hf.coheytingAlgebra f le lt map_sup map_inf map_top map_bot map_hnot map_sdiff
  __ := hf.deMorganAlgebra f le lt map_sup map_inf map_top map_bot map_dmnot

-- See note [reducible non-instances]
/-- Pullback a `DeMorganBiheytingAlgebra` along an injection. -/
@[to_dual self (reorder := 3 4, 7 8, 9 10, 11 12, le (x y), lt (x y),
  map_sup map_inf, map_top map_bot, map_compl map_hnot, map_himp map_sdiff (a b))]
protected abbrev Function.Injective.deMorganBiheytingAlgebra [Max α] [Min α] [LE α] [LT α] [Top α]
    [Bot α] [Compl α] [HNot α] [HImp α] [SDiff α] [DMNot α] [DeMorganBiheytingAlgebra β] (f : α → β)
    (hf : Injective f) (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_top : f ⊤ = ⊤) (map_bot : f ⊥ = ⊥)
    (map_compl : ∀ a, f aᶜ = (f a)ᶜ) (map_hnot : ∀ a, f (￢a) = ￢f a)
    (map_himp : ∀ a b, f (a ⇨ b) = f a ⇨ f b) (map_sdiff : ∀ a b, f (a \ b) = f a \ f b)
    (map_dmnot : ∀ a, f (∼a) = ∼(f a)) :
    DeMorganBiheytingAlgebra α where
  __ := hf.biheytingAlgebra f le lt map_sup map_inf map_top map_bot map_compl map_hnot
    map_himp map_sdiff
  __ := hf.deMorganAlgebra f le lt map_sup map_inf map_top map_bot map_dmnot

-- See note [reducible non-instances]
/-- Pullback a `DeMorganBooleanAlgebra` along an injection. -/
protected abbrev Function.Injective.deMorganBooleanAlgebra [Max α] [Min α] [LE α] [LT α] [Top α]
    [Bot α] [Compl α] [SDiff α] [HImp α] [DMNot α] [DeMorganBooleanAlgebra β] (f : α → β)
    (hf : Injective f) (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_top : f ⊤ = ⊤) (map_bot : f ⊥ = ⊥) (map_compl : ∀ a, f aᶜ = (f a)ᶜ)
    (map_sdiff : ∀ a b, f (a \ b) = f a \ f b) (map_himp : ∀ a b, f (a ⇨ b) = f a ⇨ f b)
    (map_dmnot : ∀ a, f (∼a) = ∼(f a)) :
    DeMorganBooleanAlgebra α where
  __ := hf.booleanAlgebra f le lt map_sup map_inf map_top map_bot map_compl map_sdiff map_himp
  __ := hf.deMorganAlgebra f le lt map_sup map_inf map_top map_bot map_dmnot

namespace Equiv

variable (e : α ≃ β)

/-- Transfer `DeMorganHeytingAlgebra` across an `Equiv`. -/
protected abbrev deMorganHeytingAlgebra [DeMorganHeytingAlgebra β] : DeMorganHeytingAlgebra α := by
  let heytingAlgebra := e.heytingAlgebra
  let deMorganAlgebra := e.deMorganAlgebra
  apply e.injective.deMorganHeytingAlgebra <;> intros <;> first | rfl | exact e.apply_symm_apply _

/-- Transfer `DeMorganCoheytingAlgebra` across an `Equiv`. -/
@[to_dual existing]
protected abbrev deMorganCoheytingAlgebra [DeMorganCoheytingAlgebra β] :
    DeMorganCoheytingAlgebra α := by
  let coheytingAlgebra := e.coheytingAlgebra
  let deMorganAlgebra := e.deMorganAlgebra
  apply e.injective.deMorganCoheytingAlgebra <;> intros <;> first | rfl | exact e.apply_symm_apply _

/-- Transfer `DeMorganBiheytingAlgebra` across an `Equiv`. -/
protected abbrev deMorganBiheytingAlgebra [DeMorganBiheytingAlgebra β] :
    DeMorganBiheytingAlgebra α := by
  let biheytingAlgebra := e.biheytingAlgebra
  let deMorganAlgebra := e.deMorganAlgebra
  apply e.injective.deMorganBiheytingAlgebra <;> intros <;> first | rfl | exact e.apply_symm_apply _

/-- Transfer `DeMorganBooleanAlgebra` across an `Equiv`. -/
protected abbrev deMorganBooleanAlgebra [DeMorganBooleanAlgebra β] : DeMorganBooleanAlgebra α := by
  let booleanAlgebra := e.booleanAlgebra
  let deMorganAlgebra := e.deMorganAlgebra
  apply e.injective.deMorganBooleanAlgebra <;> intros <;> first | rfl | exact e.apply_symm_apply _

end Equiv

end lift

/-! ### Interaction between De Morgan algebra and Heyting/Boolean algebra -/

@[to_dual (attr := simp)]
theorem dmnot_sup_dmnot_compl_self [DeMorganHeytingAlgebra α] (x : α) : ∼x ⊔ ∼(xᶜ) = ⊤ := by
  simp [← dmnot_inf]

@[to_dual (attr := simp)]
theorem sup_dmnot_compl_dmnot_self [DeMorganHeytingAlgebra α] (x : α) : x ⊔ ∼((∼x)ᶜ) = ⊤ := by
  simpa using dmnot_sup_dmnot_compl_self (∼x)

@[to_dual]
theorem dmnot_sup_dmnot_compl_eq_top [DeMorganHeytingAlgebra α] : ∼x ⊔ ∼(xᶜ) = ⊤ :=
  dmnot_sup_dmnot_compl_self _

@[to_dual]
theorem sup_dmnot_compl_dmnot_eq_top [DeMorganHeytingAlgebra α] : x ⊔ ∼((∼x)ᶜ) = ⊤ :=
  sup_dmnot_compl_dmnot_self _

@[to_dual dmnot_hnot_le_hnot_dmnot_self]
theorem compl_dmnot_le_dmnot_compl_self [DeMorganHeytingAlgebra α] : (∼x)ᶜ ≤ ∼(xᶜ) := by
  apply le_of_inf_eq
  conv =>
    rhs
    rw [← inf_top_eq ((∼x)ᶜ), ← dmnot_sup_dmnot_compl_self x, inf_sup_left]
    simp

@[to_dual dmnot_hnot_dmnot_le_hnot_self]
theorem compl_le_dmnot_compl_dmnot_self [DeMorganHeytingAlgebra α] : xᶜ ≤ ∼((∼x)ᶜ) := by
  apply dmnot_le_dmnot_iff_le.1
  simpa using compl_dmnot_le_dmnot_compl_self

@[to_dual (reorder := x y) le_dmnot_sdiff]
theorem dmnot_himp_le [DeMorganHeytingAlgebra α] : ∼(x ⇨ y) ≤ x ⇨ (∼y) := by
  have := (@le_himp _ _ y x).trans <| @le_sup_right _ _ (∼x) _
  rw [← dmnot_le_dmnot_iff_le, dmnot_sup, dmnot_dmnot, ← le_himp_iff, le_himp_comm] at this
  exact this

@[to_dual (reorder := x y)]
theorem dmnot_himp [DeMorganBiheytingAlgebra α] : ∼(x ⇨ y) = ∼y \ ∼x :=
  eq_of_forall_ge_iff fun z => by
    conv =>
      lhs
      rw [← dmnot_le_dmnot_iff_le, dmnot_dmnot, le_himp_iff, ← dmnot_dmnot x, ← dmnot_sup,
        ← dmnot_le_dmnot_iff_le, dmnot_dmnot, sup_comm z _]
    simp

@[to_dual (attr := simp)]
theorem dmnot_compl_dmnot_self [DeMorganBiheytingAlgebra α] (x : α) : ∼(∼x)ᶜ = ￢x := by
  simp [← himp_bot, ← top_sdiff', dmnot_himp]

@[to_dual]
theorem dmnot_compl_dmnot_eq_hnot [DeMorganBiheytingAlgebra α] : ∼(∼x)ᶜ = ￢x :=
  dmnot_compl_dmnot_self x

theorem compl_dmnot_comm [DeMorganBooleanAlgebra α] (x : α) : (∼x)ᶜ = ∼(xᶜ) :=
  compl_unique dmnot_inf_dmnot_hnot_eq_bot dmnot_sup_dmnot_compl_eq_top

theorem isFixedPt_dmnot_compl [DeMorganBooleanAlgebra α] (h : IsFixedPt dmnot x) :
    IsFixedPt dmnot xᶜ := by
  simp_all only [IsFixedPt]
  rw [← h, ← compl_dmnot_comm]
  simp_all

/-! ### `BooleanAlgebra` as a `DeMorganBooleanAlgebra` -/

@[instance_reducible]
def BooleanAlgebra.toDeMorganBooleanAlgebra [BooleanAlgebra α] : DeMorganBooleanAlgebra α where
  dmnot := compl
  dmnot_dmnot := by simp
  dmnot_sup := by simp

@[instance_reducible]
def BooleanAlgebra.toKleeneLattice [BooleanAlgebra α] : KleeneLattice α where
  __ := toDeMorganBooleanAlgebra
  inf_dmnot_self_le_sup := by simp [dmnot]

instance Prop.instDeMorganBooleanAlgebra : DeMorganBooleanAlgebra Prop :=
  BooleanAlgebra.toDeMorganBooleanAlgebra

instance Prop.instDeMorganAlgebra : DeMorganAlgebra Prop := inferInstance

instance Prop.instKleeneLattice : KleeneLattice Prop :=
  BooleanAlgebra.toKleeneLattice

instance Bool.instDeMorganBooleanAlgebra : DeMorganBooleanAlgebra Bool :=
  BooleanAlgebra.toDeMorganBooleanAlgebra

instance Bool.instDeMorganAlgebra : DeMorganAlgebra Bool := inferInstance

instance Bool.instKleeneLattice : KleeneLattice Bool :=
  BooleanAlgebra.toKleeneLattice

@[simp]
theorem Bool.dmnot_eq_bnot : DMNot.dmnot = not := rfl

instance PUnit.instDeMorganBooleanAlgebra : DeMorganBooleanAlgebra PUnit :=
  BooleanAlgebra.toDeMorganBooleanAlgebra

instance PUnit.instDeMorganAlgebra : DeMorganAlgebra PUnit := inferInstance

instance PUnit.instKleeneLattice : KleeneLattice PUnit :=
  BooleanAlgebra.toKleeneLattice

theorem PUnit.dmnot_eq (x : PUnit) : ∼x = unit := rfl
