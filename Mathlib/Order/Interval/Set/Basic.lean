/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Patrick Massot, Yury Kudryashov, Rémy Degenne
-/
module

public import Mathlib.Algebra.Order.IsBotOne
public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Intervals

In any preorder, we define intervals (which on each side can be either infinite, open or closed)
using the following naming conventions:

* `i`: infinite
* `o`: open
* `c`: closed

The definitions can be found in `Mathlib/Order/Interval/Set/Defs.lean`.

This file contains basic facts on inclusion of and set operations on intervals
(where the precise statements depend on the order's properties;
statements requiring `LinearOrder` are in `Mathlib/Order/Interval/Set/LinearOrder.lean`).

A conscious decision was made not to list all possible inclusion relations.
Monotonicity results and "self" results _are_ included.
Most use cases can suffice with a transitive combination of those, for example:
```
theorem Ico_subset_Ici (h : a₂ ≤ a₁) : I[a₁, b₁) ⊆ I[a₂, …) :=
  (Ico_subset_Ico_left h).trans Ico_subset_Ici_self
```
Logical equivalences, such as `Icc_subset_Ici_iff`, are however stated.
-/

public section

assert_not_exists RelIso

open Function

open OrderDual (toDual ofDual)

variable {α : Type*}

namespace Set

section Preorder

variable [Preorder α] {a a₁ a₂ b b₁ b₂ c x : α}

@[to_dual]
instance decidableMemIio [Decidable (x < b)] : Decidable (x ∈ I(…, b)) := by assumption

@[to_dual]
instance decidableMemIic [Decidable (x ≤ b)] : Decidable (x ∈ I(…, b]) := by assumption

@[to_dual self (reorder := a b, 6 7)]
instance decidableMemIoo [Decidable (a < x)] [Decidable (x < b)] : Decidable (x ∈ I(a, b)) :=
  instDecidableAnd

instance decidableMemIco [Decidable (a ≤ x)] [Decidable (x < b)] : Decidable (x ∈ I[a, b)) :=
  instDecidableAnd

@[to_dual self (reorder := a b, 6 7)]
instance decidableMemIcc [Decidable (a ≤ x)] [Decidable (x ≤ b)] : Decidable (x ∈ I[a, b]) :=
  instDecidableAnd

@[to_dual existing (reorder := a b, 6 7)]
instance decidableMemIoc [Decidable (a < x)] [Decidable (x ≤ b)] : Decidable (x ∈ I(a, b]) :=
  instDecidableAnd

@[to_dual] theorem self_notMem_Iio : a ∉ I(…, a) := by simp
@[to_dual] theorem self_mem_Iic : a ∈ I(…, a] := by simp

@[to_dual right_notMem_Ioo]
theorem left_notMem_Ioo : a ∉ I(a, b) := by simp

@[to_dual right_notMem_Ico]
theorem left_notMem_Ioc : a ∉ I(a, b] := by simp

@[to_dual right_mem_Ioc] theorem left_mem_Ico : a ∈ I[a, b) ↔ a < b := by simp
@[to_dual right_mem_Icc] theorem left_mem_Icc : a ∈ I[a, b] ↔ a ≤ b := by simp

@[to_dual (attr := simp)]
theorem Iio_toDual : I(…, toDual a) = ofDual ⁻¹' I(a, …) :=
  rfl

@[to_dual (attr := simp)]
theorem Iic_toDual : I(…, toDual a] = ofDual ⁻¹' I[a, …) :=
  rfl

@[simp, to_dual self]
theorem Icc_toDual : I[toDual a, toDual b] = ofDual ⁻¹' I[b, a] :=
  Set.ext fun _ => and_comm

@[to_dual (attr := simp)]
theorem Ico_toDual : I[toDual a, toDual b) = ofDual ⁻¹' I(b, a] :=
  Set.ext fun _ => and_comm

@[simp, to_dual self]
theorem Ioo_toDual : I(toDual a, toDual b) = ofDual ⁻¹' I(b, a) :=
  Set.ext fun _ => and_comm

@[to_dual (attr := simp)]
theorem Iio_ofDual {x : αᵒᵈ} : I(…, ofDual x) = toDual ⁻¹' I(x, …) :=
  rfl

@[to_dual (attr := simp)]
theorem Iic_ofDual {x : αᵒᵈ} : I(…, ofDual x] = toDual ⁻¹' I[x, …) :=
  rfl

@[simp, to_dual self]
theorem Icc_ofDual {x y : αᵒᵈ} : I[ofDual y, ofDual x] = toDual ⁻¹' I[x, y] :=
  Set.ext fun _ => and_comm

@[to_dual (attr := simp)]
theorem Ico_ofDual {x y : αᵒᵈ} : I[ofDual y, ofDual x) = toDual ⁻¹' I(x, y] :=
  Set.ext fun _ => and_comm

@[simp, to_dual self]
theorem Ioo_ofDual {x y : αᵒᵈ} : I(ofDual y, ofDual x) = toDual ⁻¹' I(x, y) :=
  Set.ext fun _ => and_comm

@[to_dual (attr := simp)]
theorem nonempty_Iio [NoMinOrder α] : (I(…, a)).Nonempty :=
  exists_lt a

@[to_dual (attr := simp)]
theorem nonempty_Iic : (I(…, a]).Nonempty :=
  ⟨a, self_mem_Iic⟩

@[simp, to_dual self]
theorem nonempty_Icc : I[a, b].Nonempty ↔ a ≤ b :=
  ⟨fun ⟨_, hx⟩ => hx.1.trans hx.2, fun h => ⟨a, left_mem_Icc.2 h⟩⟩

@[to_dual (attr := simp)]
theorem nonempty_Ico : (I[a, b)).Nonempty ↔ a < b :=
  ⟨fun ⟨_, hx⟩ => hx.1.trans_lt hx.2, fun h => ⟨a, left_mem_Ico.2 h⟩⟩

@[simp, to_dual self]
theorem nonempty_Ioo [DenselyOrdered α] : (I(a, b)).Nonempty ↔ a < b :=
  ⟨fun ⟨_, ha, hb⟩ => ha.trans hb, exists_between⟩

/-- In an order without minimal elements, the intervals `I(…, a)` are nonempty. -/
@[to_dual /-- In an order without maximal elements, the intervals `I(a, …)` are nonempty. -/]
instance nonempty_Iio_subtype [NoMinOrder α] : Nonempty (I(…, a)) :=
  Nonempty.to_subtype nonempty_Iio

/-- An interval `I(…, a]` is nonempty. -/
@[to_dual /-- An interval `I[a, …)` is nonempty. -/]
instance nonempty_Iic_subtype : Nonempty (I(…, a]) :=
  Nonempty.to_subtype nonempty_Iic

@[to_dual self]
theorem nonempty_Icc_subtype (h : a ≤ b) : Nonempty I[a, b] :=
  Nonempty.to_subtype (nonempty_Icc.mpr h)

@[to_dual]
theorem nonempty_Ioc_subtype (h : a < b) : Nonempty (I(a, b]) :=
  Nonempty.to_subtype (nonempty_Ioc.mpr h)

@[to_dual self]
theorem nonempty_Ioo_subtype [DenselyOrdered α] (h : a < b) : Nonempty (I(a, b)) :=
  Nonempty.to_subtype (nonempty_Ioo.mpr h)

@[to_additive (attr := simp)]
theorem Iio_one_eq_empty [One α] [IsBotOneClass α] : I(…, (1 : α)) = ∅ := by
  ext; simp

@[to_additive]
instance isEmpty_Iio_one [One α] [IsBotOneClass α] : IsEmpty (I(…, (1 : α))) := by
  simp

@[to_dual]
instance [NoMinOrder α] : NoMinOrder (I(…, a)) :=
  ⟨fun a =>
    let ⟨b, hb⟩ := exists_lt (a : α)
    ⟨⟨b, lt_trans hb a.property⟩, hb⟩⟩

@[to_dual]
instance [NoMinOrder α] : NoMinOrder (I(…, a]) :=
  ⟨fun a =>
    let ⟨b, hb⟩ := exists_lt (a : α)
    ⟨⟨b, hb.le.trans a.property⟩, hb⟩⟩

@[simp, to_dual self]
theorem Icc_eq_empty (h : ¬a ≤ b) : I[a, b] = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨ha, hb⟩ => h (ha.trans hb)

@[to_dual (attr := simp)]
theorem Ico_eq_empty (h : ¬a < b) : I[a, b) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hab => h (hab.1.trans_lt hab.2)

@[simp, to_dual self]
theorem Ioo_eq_empty (h : ¬a < b) : I(a, b) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨ha, hb⟩ => h (ha.trans hb)

@[simp, to_dual self]
theorem Icc_eq_empty_of_lt (h : b < a) : I[a, b] = ∅ :=
  Icc_eq_empty h.not_ge

@[to_dual (attr := simp)]
theorem Ico_eq_empty_of_le (h : b ≤ a) : I[a, b) = ∅ :=
  Ico_eq_empty h.not_gt

@[simp, to_dual self]
theorem Ioo_eq_empty_of_le (h : b ≤ a) : I(a, b) = ∅ :=
  Ioo_eq_empty h.not_gt

@[to_dual]
theorem Ico_self (a : α) : I[a, a) = ∅ :=
  Ico_eq_empty <| lt_irrefl _

theorem Ioo_self (a : α) : I(a, a) = ∅ :=
  Ioo_eq_empty <| lt_irrefl _

/-- If `a ≤ b`, then `(-∞, a) ⊆ (-∞, b)`. In preorders, this is just an implication. If you need
the equivalence in linear orders, use `Iio_subset_Iio_iff`. -/
@[to_dual (attr := gcongr)
/-- If `a ≤ b`, then `(b, +∞) ⊆ (a, +∞)`. In preorders, this is just an implication. If you need
the equivalence in linear orders, use `Ioi_subset_Ioi_iff`. -/]
theorem Iio_subset_Iio (h : a ≤ b) : I(…, a) ⊆ I(…, b) := fun _ hx => lt_of_lt_of_le hx h

/-- If `a < b`, then `(-∞, a) ⊂ (-∞, b)`. In preorders, this is just an implication. If you need
the equivalence in linear orders, use `Iio_ssubset_Iio_iff`. -/
@[to_dual (attr := gcongr)
/-- If `a < b`, then `(b, +∞) ⊂ (a, +∞)`. In preorders, this is just an implication. If you need
the equivalence in linear orders, use `Ioi_ssubset_Ioi_iff`. -/]
theorem Iio_ssubset_Iio (h : a < b) : I(…, a) ⊂ I(…, b) :=
  (ssubset_iff_of_subset (Iio_subset_Iio h.le)).mpr ⟨a, h, lt_irrefl a⟩

@[to_dual (attr := simp, gcongr)]
theorem Iic_subset_Iic : I(…, a] ⊆ I(…, b] ↔ a ≤ b :=
  ⟨fun h => h self_mem_Ici, fun h _ hx ↦ hx.trans h⟩

@[to_dual (attr := simp, gcongr)]
theorem Iic_ssubset_Iic : I(…, a] ⊂ I(…, b] ↔ a < b where
  mp h := by
    obtain ⟨ab, c, cb, ac⟩ := ssubset_iff_exists.mp h
    exact lt_of_le_not_ge (Iic_subset_Iic.mp ab) (fun h' ↦ ac (cb.trans h'))
  mpr h := (ssubset_iff_of_subset (Iic_subset_Iic.mpr h.le)).mpr
    ⟨b, self_mem_Iic, fun h' => h.not_ge h'⟩

@[to_dual (attr := simp, gcongr strict)]
theorem Iic_subset_Iio : I(…, a] ⊆ I(…, b) ↔ a < b :=
  ⟨fun h => h self_mem_Iic, fun h _ hx => lt_of_le_of_lt hx h⟩

@[to_dual]
theorem Iio_subset_Iic_self : I(…, a) ⊆ I(…, a] := fun _ hx => le_of_lt hx

/-- If `a ≤ b`, then `(-∞, a) ⊆ (-∞, b]`. In preorders, this is just an implication. If you need
the equivalence in dense linear orders, use `Iio_subset_Iic_iff`. -/
@[to_dual
/-- If `a ≤ b`, then `(b, +∞) ⊆ [a, +∞)`. In preorders, this is just an implication. If you need
the equivalence in dense linear orders, use `Ioi_subset_Ici_iff`. -/]
theorem Iio_subset_Iic (h : a ≤ b) : I(…, a) ⊆ I(…, b] :=
  (Iio_subset_Iio h).trans Iio_subset_Iic_self

@[to_dual]
theorem Iio_ssubset_Iic_self : I(…, a) ⊂ I(…, a] :=
  ⟨Iio_subset_Iic_self, fun h => (h le_rfl).false⟩

@[gcongr, to_dual self (reorder := a₁ b₁, a₂ b₂, ha hb)]
theorem Ioo_subset_Ioo (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) : I(a₁, b₁) ⊆ I(a₂, b₂) := fun _ ⟨hx₁, hx₂⟩ =>
  ⟨ha.trans_lt hx₁, hx₂.trans_le hb⟩

to_dual_name_hint Left Right

@[to_dual]
theorem Ioo_subset_Ioo_left (h : a₁ ≤ a₂) : I(a₂, b) ⊆ I(a₁, b) :=
  Ioo_subset_Ioo h le_rfl

@[to_dual (attr := gcongr) (reorder := ha hb)]
theorem Ico_subset_Ico (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) : I[a₁, b₁) ⊆ I[a₂, b₂) := fun _ hx =>
  ⟨ha.trans hx.1, hx.2.trans_le hb⟩

@[to_dual]
theorem Ico_subset_Ico_left (h : a₁ ≤ a₂) : I[a₂, b) ⊆ I[a₁, b) :=
  Ico_subset_Ico h le_rfl

@[to_dual]
theorem Ioc_subset_Ioc_left (h : a₁ ≤ a₂) : I(a₂, b] ⊆ I(a₁, b] :=
  Ioc_subset_Ioc h le_rfl

@[gcongr, to_dual self (reorder := a₁ b₁, a₂ b₂, ha hb)]
theorem Icc_subset_Icc (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) : I[a₁, b₁] ⊆ I[a₂, b₂] := fun _ ⟨hx₁, hx₂⟩ =>
  ⟨ha.trans hx₁, le_trans hx₂ hb⟩

@[to_dual]
theorem Icc_subset_Icc_left (h : a₁ ≤ a₂) : I[a₂, b] ⊆ I[a₁, b] :=
  Icc_subset_Icc h le_rfl

@[to_dual (reorder := ha hb)]
theorem Icc_ssubset_Icc_left (h₂ : a₂ ≤ b₂) (ha : a₂ < a₁) (hb : b₁ ≤ b₂) : I[a₁, b₁] ⊂ I[a₂, b₂] :=
  (ssubset_iff_of_subset (Icc_subset_Icc (le_of_lt ha) hb)).mpr
    ⟨a₂, left_mem_Icc.mpr h₂, not_and.mpr fun f _ => lt_irrefl a₂ (ha.trans_le f)⟩

@[to_dual (reorder := ha hb)]
theorem Ico_subset_Ioo (ha : a₂ < a₁) (hb : b₁ ≤ b₂) : I[a₁, b₁) ⊆ I(a₂, b₂) := fun _ hx ↦
  ⟨ha.trans_le hx.1, hx.2.trans_le hb⟩

@[to_dual (attr := gcongr strict)]
theorem Ico_subset_Ioo_left (h : a₁ < a₂) : I[a₂, b) ⊆ I(a₁, b) :=
  Ico_subset_Ioo h le_rfl

@[to_dual (reorder := ha hb)]
theorem Icc_subset_Ioc (ha : a₂ < a₁) (hb : b₁ ≤ b₂) : I[a₁, b₁] ⊆ I(a₂, b₂] := fun _ hx ↦
  ⟨ha.trans_le hx.1, hx.2.trans hb⟩

@[to_dual (attr := gcongr strict)]
theorem Icc_subset_Ioc_left (h : a₁ < a₂) : I[a₂, b] ⊆ I(a₁, b] :=
  Icc_subset_Ioc h le_rfl

@[to_dual self (reorder := a₁ b₁, a₂ b₂, ha hb)]
theorem Icc_subset_Ioo (ha : a₂ < a₁) (hb : b₁ < b₂) : I[a₁, b₁] ⊆ I(a₂, b₂) :=
  (Icc_subset_Ioc_left ha).trans (Ioc_subset_Ioo_right hb)

@[to_dual] theorem Ico_subset_Iio_self : I[a, b) ⊆ I(…, b) := fun _ => And.right
@[to_dual] theorem Ioo_subset_Iio_self : I(a, b) ⊆ I(…, b) := fun _ => And.right
@[to_dual] theorem Ioc_subset_Iic_self : I(a, b] ⊆ I(…, b] := fun _ => And.right
@[to_dual] theorem Icc_subset_Iic_self : I[a, b] ⊆ I(…, b] := fun _ => And.right

@[to_dual] theorem Ioo_subset_Ico_self : I(a, b) ⊆ I[a, b) := fun _ => And.imp_left le_of_lt
@[to_dual] theorem Ioc_subset_Icc_self : I(a, b] ⊆ I[a, b] := fun _ => And.imp_left le_of_lt

@[to_dual self]
theorem Ioo_subset_Icc_self : I(a, b) ⊆ I[a, b] :=
  Ioo_subset_Ico_self.trans Ico_subset_Icc_self

@[to_dual none]
theorem Icc_subset_Icc_iff (h₁ : a₁ ≤ b₁) : I[a₁, b₁] ⊆ I[a₂, b₂] ↔ a₂ ≤ a₁ ∧ b₁ ≤ b₂ :=
  ⟨fun h => ⟨(h ⟨le_rfl, h₁⟩).1, (h ⟨h₁, le_rfl⟩).2⟩, fun ⟨h, h'⟩ _ hx =>
    ⟨h.trans hx.1, hx.2.trans h'⟩⟩

@[to_dual none]
theorem Icc_subset_Ioo_iff (h₁ : a₁ ≤ b₁) : I[a₁, b₁] ⊆ I(a₂, b₂) ↔ a₂ < a₁ ∧ b₁ < b₂ :=
  ⟨fun h => ⟨(h ⟨le_rfl, h₁⟩).1, (h ⟨h₁, le_rfl⟩).2⟩, fun ⟨h, h'⟩ _ hx =>
    ⟨h.trans_le hx.1, hx.2.trans_lt h'⟩⟩

@[to_dual none]
theorem Icc_subset_Ico_iff (h₁ : a₁ ≤ b₁) : I[a₁, b₁] ⊆ I[a₂, b₂) ↔ a₂ ≤ a₁ ∧ b₁ < b₂ :=
  ⟨fun h => ⟨(h ⟨le_rfl, h₁⟩).1, (h ⟨h₁, le_rfl⟩).2⟩, fun ⟨h, h'⟩ _ hx =>
    ⟨h.trans hx.1, hx.2.trans_lt h'⟩⟩

@[to_dual none]
theorem Icc_subset_Ioc_iff (h₁ : a₁ ≤ b₁) : I[a₁, b₁] ⊆ I(a₂, b₂] ↔ a₂ < a₁ ∧ b₁ ≤ b₂ :=
  ⟨fun h => ⟨(h ⟨le_rfl, h₁⟩).1, (h ⟨h₁, le_rfl⟩).2⟩, fun ⟨h, h'⟩ _ hx =>
    ⟨h.trans_le hx.1, hx.2.trans h'⟩⟩

@[to_dual]
theorem Icc_subset_Ioi_iff (h₁ : a₁ ≤ b₁) : I[a₁, b₁] ⊆ I(a₂, …) ↔ a₂ < a₁ :=
  ⟨fun h => h ⟨le_rfl, h₁⟩, fun h _ hx => h.trans_le hx.1⟩

@[to_dual]
theorem Icc_subset_Ici_iff (h₁ : a₁ ≤ b₁) : I[a₁, b₁] ⊆ I[a₂, …) ↔ a₂ ≤ a₁ :=
  ⟨fun h => h ⟨le_rfl, h₁⟩, fun h _ hx => h.trans hx.1⟩

@[to_dual] theorem Ici_inter_Iic : I[a, …) ∩ I(…, b] = I[a, b] := rfl
@[to_dual] theorem Ici_inter_Iio : I[a, …) ∩ I(…, b) = I[a, b) := rfl
@[to_dual] theorem Ioi_inter_Iic : I(a, …) ∩ I(…, b] = I(a, b] := rfl
@[to_dual] theorem Ioi_inter_Iio : I(a, …) ∩ I(…, b) = I(a, b) := rfl

@[to_dual self] theorem mem_Icc_of_Ioo (h : x ∈ I(a, b)) : x ∈ I[a, b] := Ioo_subset_Icc_self h
@[to_dual] theorem mem_Ico_of_Ioo (h : x ∈ I(a, b)) : x ∈ I[a, b) := Ioo_subset_Ico_self h
@[to_dual] theorem mem_Icc_of_Ioc (h : x ∈ I(a, b]) : x ∈ I[a, b] := Ioc_subset_Icc_self h
@[to_dual] theorem mem_Iic_of_Iio (h : x ∈ I(…, a)) : x ∈ I(…, a] := Iio_subset_Iic_self h

@[to_dual self]
theorem Icc_eq_empty_iff : I[a, b] = ∅ ↔ ¬a ≤ b := by
  contrapose!; exact nonempty_Icc

@[to_dual]
theorem Ico_eq_empty_iff : I[a, b) = ∅ ↔ ¬a < b := by
  contrapose!; exact nonempty_Ico

@[to_dual self]
theorem Ioo_eq_empty_iff [DenselyOrdered α] : I(a, b) = ∅ ↔ ¬a < b := by
  contrapose!; exact nonempty_Ioo

@[to_dual]
theorem _root_.IsTop.Iic_eq (h : IsTop a) : I(…, a] = univ :=
  eq_univ_of_forall h

@[to_dual (attr := simp)]
theorem Iio_eq_empty_iff : I(…, a) = ∅ ↔ IsMin a := by
  simp only [isMin_iff_forall_not_lt, eq_empty_iff_forall_notMem, mem_Iio]

@[to_dual (attr := simp)] alias ⟨_, _root_.IsMin.Iio_eq⟩ := Iio_eq_empty_iff

@[to_dual (attr := simp)]
lemma Iio_nonempty : (I(…, a)).Nonempty ↔ ¬ IsMin a := by simp [← ne_empty_iff_nonempty]

@[to_dual]
theorem Iic_inter_Ioc_of_le (h : a ≤ c) : I(…, a] ∩ I(b, c] = I(b, a] :=
  ext fun _ => ⟨fun H => ⟨H.2.1, H.1⟩, fun H => ⟨H.2, H.1, H.2.trans h⟩⟩

@[to_dual notMem_Icc_of_gt]
theorem notMem_Icc_of_lt (ha : c < a) : c ∉ I[a, b] := fun h => ha.not_ge h.1

@[to_dual notMem_Ioc_of_gt]
theorem notMem_Ico_of_lt (ha : c < a) : c ∉ I[a, b) := fun h => ha.not_ge h.1

@[to_dual notMem_Ico_of_ge]
theorem notMem_Ioc_of_le (ha : c ≤ a) : c ∉ I(a, b] := fun h => lt_irrefl _ <| h.1.trans_le ha

@[to_dual notMem_Ioo_of_ge]
theorem notMem_Ioo_of_le (ha : c ≤ a) : c ∉ I(a, b) := fun h => lt_irrefl _ <| h.1.trans_le ha

section matched_intervals

@[to_dual (attr := simp)] theorem Icc_eq_Ioc_same_iff : I[a, b] = I(a, b] ↔ ¬a ≤ b where
  mp h := by simpa using Set.ext_iff.mp h a
  mpr h := by rw [Icc_eq_empty h, Ioc_eq_empty (mt le_of_lt h)]

@[to_dual (attr := simp)] theorem Ioc_eq_Icc_same_iff : I(a, b] = I[a, b] ↔ ¬a ≤ b :=
  eq_comm.trans Icc_eq_Ioc_same_iff

@[simp, to_dual self] theorem Icc_eq_Ioo_same_iff : I[a, b] = I(a, b) ↔ ¬a ≤ b where
  mp h := by simpa using Set.ext_iff.mp h b
  mpr h := by rw [Icc_eq_empty h, Ioo_eq_empty (mt le_of_lt h)]

@[simp, to_dual self] theorem Ioo_eq_Icc_same_iff : I(a, b) = I[a, b] ↔ ¬a ≤ b :=
  eq_comm.trans Icc_eq_Ioo_same_iff

@[to_dual (attr := simp)] theorem Ioc_eq_Ico_same_iff : I(a, b] = I[a, b) ↔ ¬a < b where
  mp h := by simpa using Set.ext_iff.mp h a
  mpr h := by rw [Ioc_eq_empty h, Ico_eq_empty h]

@[to_dual (attr := simp)] theorem Ioo_eq_Ioc_same_iff : I(a, b) = I(a, b] ↔ ¬a < b where
  mp h := by simpa using Set.ext_iff.mp h b
  mpr h := by rw [Ioo_eq_empty h, Ioc_eq_empty h]

@[to_dual (attr := simp)] theorem Ioc_eq_Ioo_same_iff : I(a, b] = I(a, b) ↔ ¬a < b :=
  eq_comm.trans Ioo_eq_Ioc_same_iff

end matched_intervals

@[to_dual] protected theorem _root_.IsUpperSet.Ici (a : α) : IsUpperSet (I[a, …)) :=
  fun _ _ => ge_trans

@[to_dual] protected theorem _root_.IsUpperSet.Ioi (a : α) : IsUpperSet (I(a, …)) :=
  fun _ _ => flip lt_of_lt_of_le

@[to_dual (attr := deprecated (since := "2026-10-16"))]
alias _root_.isUpperSet_Ici := IsUpperSet.Ici

@[to_dual (attr := deprecated (since := "2026-10-16"))]
alias _root_.isUpperSet_Ioi := IsUpperSet.Ioi

@[to_additive (attr := simp)]
lemma Ici_one_eq_univ [One α] [IsBotOneClass α] : I[(1 : α), …) = univ := by ext; simp

end Preorder

section PartialOrder

variable [PartialOrder α] {a b c : α}

@[simp]
theorem Icc_self (a : α) : I[a, a] = {a} :=
  Set.ext <| by simp [Icc, le_antisymm_iff, and_comm]

instance instIccUnique : Unique (I[a, a]) where
  default := ⟨a, by simp⟩
  uniq y := Subtype.ext <| by simpa using y.property

@[simp, to_dual none]
theorem Icc_eq_singleton_iff : I[a, b] = {c} ↔ a = c ∧ b = c := by
  refine ⟨fun h => ?_, ?_⟩
  · have hab : a ≤ b := nonempty_Icc.1 (h.symm.subst <| singleton_nonempty c)
    exact
      ⟨eq_of_mem_singleton <| h ▸ left_mem_Icc.2 hab,
        eq_of_mem_singleton <| h ▸ right_mem_Icc.2 hab⟩
  · rintro ⟨rfl, rfl⟩
    exact Icc_self _

@[to_dual self]
lemma subsingleton_Icc_of_ge (hba : b ≤ a) : Set.Subsingleton (I[a, b]) :=
  fun _x ⟨hax, hxb⟩ _y ⟨hay, hyb⟩ ↦ le_antisymm
    (le_imp_le_of_le_of_le hxb hay hba) (le_imp_le_of_le_of_le hyb hax hba)

@[simp, to_dual self]
lemma subsingleton_Icc_iff {α : Type*} [LinearOrder α] {a b : α} :
    Set.Subsingleton (I[a, b]) ↔ b ≤ a := by
  refine ⟨fun h ↦ ?_, subsingleton_Icc_of_ge⟩
  contrapose! h
  exact ⟨a, ⟨le_refl _, h.le⟩, b, ⟨h.le, le_refl _⟩, h.ne⟩

@[to_dual (attr := simp)]
theorem Icc_sdiff_left : I[a, b] \ {a} = I(a, b] :=
  ext fun x => by simp [lt_iff_le_and_ne, eq_comm, and_right_comm]

@[deprecated (since := "2026-06-03")] alias Icc_diff_left := Icc_sdiff_left

@[to_dual (attr := simp)]
theorem Ico_sdiff_left : I[a, b) \ {a} = I(a, b) :=
  ext fun x => by simp [and_right_comm, ← lt_iff_le_and_ne, eq_comm]

@[deprecated (since := "2026-06-03")] alias Ico_diff_left := Ico_sdiff_left

@[simp, to_dual none]
theorem Icc_sdiff_both : I[a, b] \ {a, b} = I(a, b) := by
  rw [insert_eq, ← sdiff_sdiff, Icc_sdiff_left, Ioc_sdiff_right]

@[deprecated (since := "2026-06-03")] alias Icc_diff_both := Icc_sdiff_both

@[to_dual (attr := simp)]
theorem Iic_sdiff_right : I(…, a] \ {a} = I(…, a) :=
  ext fun x => by simp [lt_iff_le_and_ne]

@[deprecated (since := "2026-06-03")] alias Iic_diff_right := Iic_sdiff_right

@[to_dual (attr := simp)]
theorem Ico_sdiff_Ioo_same (h : a < b) : I[a, b) \ I(a, b) = {a} := by
  rw [← Ico_sdiff_left, sdiff_sdiff_cancel_left (singleton_subset_iff.2 <| left_mem_Ico.2 h)]

@[deprecated (since := "2026-06-03")] alias Ico_diff_Ioo_same := Ico_sdiff_Ioo_same

@[to_dual (attr := simp)]
theorem Icc_sdiff_Ico_same (h : a ≤ b) : I[a, b] \ I[a, b) = {b} := by
  rw [← Icc_sdiff_right, sdiff_sdiff_cancel_left (singleton_subset_iff.2 <| right_mem_Icc.2 h)]

@[deprecated (since := "2026-06-03")] alias Icc_diff_Ico_same := Icc_sdiff_Ico_same

@[simp, to_dual none]
theorem Icc_sdiff_Ioo_same (h : a ≤ b) : I[a, b] \ I(a, b) = {a, b} := by
  rw [← Icc_sdiff_both, sdiff_sdiff_cancel_left]
  simp [insert_subset_iff, h]

@[deprecated (since := "2026-06-03")] alias Icc_diff_Ioo_same := Icc_sdiff_Ioo_same

@[to_dual (attr := simp)]
theorem Iic_sdiff_Iio_same : I(…, a] \ I(…, a) = {a} := by
  rw [← Iic_sdiff_right, sdiff_sdiff_cancel_left (singleton_subset_iff.2 self_mem_Iic)]

@[deprecated (since := "2026-06-03")] alias Iic_diff_Iio_same := Iic_sdiff_Iio_same

@[to_dual]
theorem Iio_union_right : I(…, a) ∪ {a} = I(…, a] :=
  ext fun _ => le_iff_lt_or_eq.symm

@[to_dual]
theorem Ioo_union_left (hab : a < b) : I(a, b) ∪ {a} = I[a, b) := by
  rw [← Ico_sdiff_left, sdiff_union_self,
    union_eq_self_of_subset_right (singleton_subset_iff.2 <| left_mem_Ico.2 hab)]

@[to_dual none]
theorem Ioo_union_both (h : a ≤ b) : I(a, b) ∪ {a, b} = I[a, b] := by
  have : (I[a, b] \ {a, b}) ∪ {a, b} = I[a, b] := sdiff_union_of_subset fun
    | x, .inl rfl => left_mem_Icc.mpr h
    | x, .inr rfl => right_mem_Icc.mpr h
  rw [← this, Icc_sdiff_both]

@[to_dual]
theorem Ioc_union_left (hab : a ≤ b) : I(a, b] ∪ {a} = I[a, b] := by
  rw [← Icc_sdiff_left, sdiff_union_self,
    union_eq_self_of_subset_right (singleton_subset_iff.2 <| left_mem_Icc.2 hab)]

@[to_dual (attr := simp)]
theorem insert_right_Ico (h : a ≤ b) : insert b (I[a, b)) = I[a, b] := by
  rw [insert_eq, union_comm, Ico_union_right h]

@[to_dual (attr := deprecated (since := "2026-11-03"))]
alias Ico_insert_right := insert_right_Ico

@[to_dual (attr := simp)]
theorem insert_left_Ioo (h : a < b) : insert a (I(a, b)) = I[a, b) := by
  rw [insert_eq, union_comm, Ioo_union_left h]

@[to_dual (attr := deprecated (since := "2026-11-03"))]
alias Ioo_insert_left := insert_left_Ioo

@[to_dual (attr := simp)]
theorem insert_Iio : insert a (I(…, a)) = I(…, a] :=
  ext fun _ => le_iff_eq_or_lt.symm

@[to_dual (attr := deprecated (since := "2026-11-03"))]
alias Iio_insert := insert_Iio

@[to_dual]
theorem mem_Iic_Iio_of_subset_of_subset {s : Set α} (ho : I(…, a) ⊆ s) (hc : s ⊆ I(…, a]) :
    s ∈ ({I(…, a], I(…, a)} : Set (Set α)) :=
  by_cases
    (fun h : a ∈ s =>
      Or.inl <| Subset.antisymm hc <| by rw [← Iio_union_right, union_subset_iff]; simp [*])
    fun h =>
    Or.inr <| Subset.antisymm (fun _ hx => lt_of_le_of_ne (hc hx) fun heq => h <| heq.symm ▸ hx) ho

theorem mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset {s : Set α} (ho : I(a, b) ⊆ s) (hc : s ⊆ I[a, b]) :
    s ∈ ({I[a, b], I[a, b), I(a, b], I(a, b)} : Set (Set α)) := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · refine Or.inl (Subset.antisymm hc ?_)
    rwa [← Ico_sdiff_left, sdiff_singleton_subset_iff, insert_eq_of_mem ha, ← Icc_sdiff_right,
      sdiff_singleton_subset_iff, insert_eq_of_mem hb] at ho
  · refine Or.inr <| Or.inl <| Subset.antisymm ?_ ?_
    · rw [← Icc_sdiff_right]
      exact subset_sdiff_singleton hc hb
    · rwa [← Ico_sdiff_left, sdiff_singleton_subset_iff, insert_eq_of_mem ha] at ho
  · refine Or.inr <| Or.inr <| Or.inl <| Subset.antisymm ?_ ?_
    · rw [← Icc_sdiff_left]
      exact subset_sdiff_singleton hc ha
    · rwa [← Ioc_sdiff_right, sdiff_singleton_subset_iff, insert_eq_of_mem hb] at ho
  · refine Or.inr <| Or.inr <| Or.inr <| Subset.antisymm ?_ ho
    rw [← Ico_sdiff_left, ← Icc_sdiff_right]
    apply_rules [subset_sdiff_singleton]

@[to_dual]
theorem eq_left_or_mem_Ioo_of_mem_Ico {x : α} (hmem : x ∈ I[a, b)) : x = a ∨ x ∈ I(a, b) :=
  hmem.1.eq_or_lt'.imp_right fun h => ⟨h, hmem.2⟩

@[to_dual none]
theorem eq_endpoints_or_mem_Ioo_of_mem_Icc {x : α} (hmem : x ∈ I[a, b]) :
    x = a ∨ x = b ∨ x ∈ I(a, b) :=
  hmem.1.eq_or_lt'.imp_right fun h => eq_right_or_mem_Ioo_of_mem_Ioc ⟨h, hmem.2⟩

@[to_dual]
theorem _root_.IsMin.Iic_eq (h : IsMin a) : I(…, a] = {a} :=
  eq_singleton_iff_unique_mem.2 ⟨self_mem_Ici, fun _ => h.eq_of_le⟩

@[to_dual]
theorem Iic_injective : Injective (Iic : α → Set α) := fun _ _ =>
  eq_of_forall_le_iff ∘ Set.ext_iff.1

@[to_dual]
theorem Iic_inj : I(…, a] = I(…, b] ↔ a = b :=
  Iic_injective.eq_iff

@[simp, to_dual none]
theorem Icc_inter_Icc_eq_singleton (hab : a ≤ b) (hbc : b ≤ c) : I[a, b] ∩ I[b, c] = {b} := by
  rw [← Ici_inter_Iic, ← Iic_inter_Ici, inter_inter_inter_comm, Iic_inter_Ici]
  simp [hab, hbc]

@[to_dual none]
lemma Icc_eq_Icc_iff {d : α} (h : a ≤ b) :
    I[a, b] = I[c, d] ↔ a = c ∧ b = d := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h' : c ≤ d := by
    by_contra contra; rw [Icc_eq_empty_iff.mpr contra, Icc_eq_empty_iff] at heq; contradiction
  simp only [Set.ext_iff, mem_Icc] at heq
  obtain ⟨-, h₁⟩ := (heq b).mp ⟨h, le_refl _⟩
  obtain ⟨h₂, -⟩ := (heq a).mp ⟨le_refl _, h⟩
  obtain ⟨h₃, -⟩ := (heq c).mpr ⟨le_refl _, h'⟩
  obtain ⟨-, h₄⟩ := (heq d).mpr ⟨h', le_refl _⟩
  exact ⟨le_antisymm h₃ h₂, le_antisymm h₁ h₄⟩

end PartialOrder

section OrderTop

@[to_dual (attr := simp)]
theorem Ici_top [PartialOrder α] [OrderTop α] : I[(⊤ : α), …) = {⊤} :=
  isMax_top.Ici_eq

@[to_dual]
theorem Iio_top [PartialOrder α] [OrderTop α] : I(…, (⊤ : α)) = {⊤}ᶜ :=
  ext fun _ ↦ lt_top_iff_ne_top

variable [Preorder α] [OrderTop α] {a : α}

@[to_dual]
theorem Ioi_top : I((⊤ : α), …) = ∅ :=
  isMax_top.Ioi_eq

@[to_dual (attr := simp)]
theorem Iic_top : I(…, (⊤ : α)] = univ :=
  isTop_top.Iic_eq

@[to_dual (attr := simp)]
theorem Icc_top : I[a, ⊤] = I[a, …) := by simp [← Ici_inter_Iic]

@[to_dual (attr := simp)]
theorem Ioc_top : I(a, ⊤] = I(a, …) := by simp [← Ioi_inter_Iic]

end OrderTop

theorem Icc_bot_top [Preorder α] [BoundedOrder α] : I[(⊥ : α), ⊤] = univ := by simp

section Lattice

section Inf

variable [SemilatticeInf α]

@[to_dual (attr := simp)]
theorem Iic_inter_Iic {a b : α} : I(…, a] ∩ I(…, b] = I(…, a ⊓ b] := by
  ext x
  simp [Iic]

@[to_dual (reorder := a b) (attr := simp)]
theorem Ioc_inter_Iic (a b c : α) : I(a, b] ∩ I(…, c] = I(a, b ⊓ c] := by
  rw [← Ioi_inter_Iic, ← Ioi_inter_Iic, inter_assoc, Iic_inter_Iic]

end Inf

variable [Lattice α] {a₁ a₂ b₁ b₂ : α}

@[to_dual self]
theorem Icc_inter_Icc : I[a₁, b₁] ∩ I[a₂, b₂] = I[a₁ ⊔ a₂, b₁ ⊓ b₂] := by
  simp only [Ici_inter_Iic.symm, Ici_inter_Ici.symm, Iic_inter_Iic.symm]; ac_rfl

end Lattice

/-! ## Closed intervals in `α × β` -/

section Prod

variable {β : Type*} [Preorder α] [Preorder β]

@[to_dual (attr := simp)]
theorem Iic_prod_Iic (a : α) (b : β) : I(…, a] ×ˢ I(…, b] = I(…, (a, b)] :=
  rfl

@[to_dual]
theorem Iic_prod_eq (a : α × β) : I(…, a] = I(…, a.1] ×ˢ I(…, a.2] :=
  rfl

@[simp, to_dual self]
theorem Icc_prod_Icc (a₁ a₂ : α) (b₁ b₂ : β) : I[a₁, a₂] ×ˢ I[b₁, b₂] = I[(a₁, b₁), (a₂, b₂)] := by
  ext ⟨x, y⟩
  simp [and_assoc, and_left_comm]

@[to_dual self]
theorem Icc_prod_eq (a b : α × β) : I[a, b] = I[a.1, b.1] ×ˢ I[a.2, b.2] := by simp

end Prod

/-! ## Lemmas about intervals in dense orders -/

section Dense

variable (α) [Preorder α] [DenselyOrdered α] {x y : α}

@[to_dual] -- TODO: `to_dual` only works with the `mem_Ioo.mpr` in the proof.
instance : NoMinOrder I(x, y) :=
  ⟨fun ⟨a, ha⟩ => by
    rcases exists_between ha.1 with ⟨b, hb₁, hb₂⟩
    exact ⟨⟨b, mem_Ioo.mpr ⟨hb₁, hb₂.trans ha.2⟩⟩, hb₂⟩⟩

@[to_dual] -- TODO: `to_dual` only works with the `mem_Ioc.mpr` in the proof.
instance : NoMinOrder (I(x, y]) :=
  ⟨fun ⟨a, ha⟩ => by
    rcases exists_between ha.1 with ⟨b, hb₁, hb₂⟩
    exact ⟨⟨b, mem_Ioc.mpr ⟨hb₁, hb₂.le.trans ha.2⟩⟩, hb₂⟩⟩

@[to_dual]
instance : NoMinOrder (I(x, …)) :=
  ⟨fun ⟨a, ha⟩ => by
    rcases exists_between ha with ⟨b, hb₁, hb₂⟩
    exact ⟨⟨b, hb₁⟩, hb₂⟩⟩

end Dense

/-! ## Intervals in `Prop` -/

@[simp] lemma Iic_false : I(…, False] = {False} := by aesop
@[simp] lemma Iic_true : I(…, True] = univ := by aesop
@[simp] lemma Ici_false : I[False, …) = univ := by aesop
@[simp] lemma Ici_true : I[True, …) = {True} := by aesop
lemma Iio_false : I(…, False) = ∅ := by simp
@[simp] lemma Iio_true : I(…, True) = {False} := by aesop (add simp [Ioi, lt_iff_le_not_ge])
@[simp] lemma Ioi_false : I(False, …) = {True} := by aesop (add simp [Ioi, lt_iff_le_not_ge])
lemma Ioi_true : I(True, …) = ∅ := by simp

@[deprecated (since := "2026-10-27")] alias Iic_False := Iic_false
@[deprecated (since := "2026-10-27")] alias Iic_True := Iic_true
@[deprecated (since := "2026-10-27")] alias Ici_False := Ici_false
@[deprecated (since := "2026-10-27")] alias Ici_True := Ici_true
@[deprecated (since := "2026-10-27")] alias Iio_False := Iio_false
@[deprecated (since := "2026-10-27")] alias Iio_True := Iio_true
@[deprecated (since := "2026-10-27")] alias Ioi_False := Ioi_false
@[deprecated (since := "2026-10-27")] alias Ioi_True := Ioi_true

end Set
