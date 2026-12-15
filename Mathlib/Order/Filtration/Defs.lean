/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.SuccPred.Basic

/-!
# Increasing and decreasing filtrations

This file defines `IncFiltration ι α` and `DecFiltration ι α`,
the structures of increasing and decreasing filtrations
of a complete lattice `α` indexed by a preorder `ι`.

## Main definitions

* `IncFiltration ι α` : an increasing filtration; `F i` is monotone in `i`.
* `DecFiltration ι α` : a decreasing filtration; `F i` is antitone in `i`.

## Implementation note

An increasing (resp. decreasing) filtration comes with a field `lt` (resp. `gt`)
to control definitional equalities of graded pieces.

Most `DecFiltration` API is auto-generated from `IncFiltration` via
`@[to_dual (dont_translate := α)]`.
-/

@[expose] public section

insert_to_dual_translation IncFiltration DecFiltration

to_dual_name_hint Inc Dec

/-- An increasing filtration with values in `α`, indexed by `ι`.

The `lt` field is the join of all `F j` with `j < i`.
This is stored as data to give control over definitional equalities of graded pieces. -/
structure IncFiltration (ι α : Type*) [Preorder ι] [CompleteLattice α] where
  /-- The components of the filtration. -/
  toFun : ι → α
  /-- The filtration is increasing. -/
  le_of_le' ⦃i j : ι⦄ : i ≤ j → toFun i ≤ toFun j
  /-- The previous step: the join of all `F j` with `j < i`.
  Used in the definition of graded pieces, and stored as data to control definitional equalities. -/
  lt : ι → α := fun i ↦ ⨆ (j) (_ : j < i), toFun j
  /-- Proof that `lt` equals the join of all `F j` with `j < i`. -/
  lt_eq' (i : ι) : lt i = ⨆ (j) (_ : j < i), toFun j := by intros; rfl

/-- A decreasing filtration with values in `α`, indexed by `ι`.

The `gt` field is the join of all `F j` with `j > i`.
This is stored as data to give control over definitional equalities of graded pieces. -/
structure DecFiltration (ι α : Type*) [Preorder ι] [CompleteLattice α] where
  /-- The components of the filtration. -/
  toFun : ι → α
  /-- The filtration is decreasing. -/
  le_of_le' ⦃i j : ι⦄ : j ≤ i → toFun i ≤ toFun j
  /-- The next step: the join of all `F j` with `j > i`.
  Used in the definition of graded pieces, and stored as data to control definitional equalities. -/
  gt : ι → α := fun i ↦ ⨆ (j) (_ : i < j), toFun j
  /-- Proof that `gt` equals the join of all `F j` with `j > i`. -/
  gt_eq' (i : ι) : gt i = ⨆ (j) (_ : i < j), toFun j := by intros; rfl

insert_to_dual_translation IncFiltration.le_of_le' DecFiltration.le_of_le'
insert_to_dual_translation IncFiltration.lt DecFiltration.gt
insert_to_dual_translation IncFiltration.lt_eq' DecFiltration.gt_eq'

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

@[to_dual (dont_translate := α)]
instance : FunLike (IncFiltration ι α) ι α where
  coe F := F.toFun
  coe_injective F G h := by
    have : F.lt = G.lt := by
      ext i
      rw [F.lt_eq', G.lt_eq']
      simp only [h]
    cases F; cases G
    simp only at h
    subst h
    congr

@[to_dual (dont_translate := α) (attr := simp)]
theorem coe_mk (f : ι → α) (hf : ∀ ⦃i j : ι⦄, i ≤ j → f i ≤ f j) (lt : ι → α)
    (hlt : ∀ i, lt i = ⨆ (j : ι), ⨆ (_ : j < i), f j) (i : ι) :
    (⟨f, hf, lt, hlt⟩ : IncFiltration ι α) i = f i := rfl

/-- `@[to_dual (dont_translate := α) (attr := ext)]` generates `DecFiltration.ext`. -/
@[to_dual (dont_translate := α) (attr := ext)]
theorem ext {F G : IncFiltration ι α} (h : ∀ i, F i = G i) : F = G :=
  DFunLike.ext F G h

@[to_dual (dont_translate := α)]
theorem le_of_le (F : IncFiltration ι α) ⦃i j : ι⦄ (h : i ≤ j) : F i ≤ F j :=
  F.le_of_le' h

@[to_dual (dont_translate := α) (attr := simp)]
theorem lt_eq (F : IncFiltration ι α) (i : ι) :
    F.lt i = ⨆ (j) (_ : j < i), F j :=
  F.lt_eq' i

@[to_dual (dont_translate := α)]
theorem lt_le_self (F : IncFiltration ι α) (i : ι) : F.lt i ≤ F i := by
  rw [F.lt_eq']
  exact iSup_le fun j => iSup_le fun hj => F.le_of_le' (le_of_lt hj)

@[to_dual (dont_translate := α)]
theorem le_lt (F : IncFiltration ι α) {i j : ι} (h : j < i) : F j ≤ F.lt i := by
  rw [F.lt_eq']
  exact le_iSup_of_le j (le_iSup_of_le h le_rfl)

theorem monotone (F : IncFiltration ι α) : Monotone (F : ι → α) :=
  fun _ _ h => F.le_of_le h

/-- Copy of an increasing filtration providing definitional control over the data. -/
@[to_dual (dont_translate := α)
/-- Copy of a decreasing filtration providing definitional control over the data. -/]
def copy (F : IncFiltration ι α) (f : ι → α) (hf : ⇑F = f) (lt' : ι → α)
    (hlt : F.lt = lt') : IncFiltration ι α where
  toFun := f
  le_of_le' i j h := hf ▸ F.le_of_le' h
  lt := lt'
  lt_eq' i := by rw [← hlt, ← hf]; exact F.lt_eq' i

@[to_dual (dont_translate := α), simp]
theorem copy_apply (F : IncFiltration ι α) (f : ι → α) (hf : ⇑F = f) (lt' : ι → α)
    (hlt : F.lt = lt') (i : ι) : F.copy f hf lt' hlt i = f i := rfl

@[to_dual (dont_translate := α), simp]
theorem copy_lt (F : IncFiltration ι α) (f : ι → α) (hf : ⇑F = f) (lt' : ι → α)
    (hlt : F.lt = lt') (i : ι) : (F.copy f hf lt' hlt).lt i = lt' i := rfl

@[to_dual (dont_translate := α), simp]
theorem lt_eq_pred [PredOrder ι] [NoMinOrder ι] (F : IncFiltration ι α) (i : ι) :
    F.lt i = F (Order.pred i) := by
  rw [F.lt_eq]
  apply le_antisymm
  · apply iSup_le; intro j; apply iSup_le; intro hj
    exact F.le_of_le (Order.le_pred_of_lt hj)
  · exact le_iSup₂_of_le (Order.pred i) (Order.pred_lt i) le_rfl

@[to_dual (dont_translate := α), simp]
theorem lt_succ_eq {ι : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι]
    (F : IncFiltration ι α) (i : ι) :
    F.lt (Order.succ i) = F i := by
  rw [F.lt_eq]
  apply le_antisymm
  · apply iSup_le; intro j; apply iSup_le; intro hj
    exact F.le_of_le (Order.le_of_lt_succ hj)
  · exact le_iSup₂_of_le i (Order.lt_succ i) le_rfl

instance : OrderHomClass (IncFiltration ι α) ι α where
  map_rel F _ _ h := F.le_of_le h

/-- View an increasing filtration as an order homomorphism `ι →o α`. -/
def toOrderHom (F : IncFiltration ι α) : ι →o α :=
  ⟨fun i => F i, fun _ _ h => F.le_of_le h⟩

@[simp] theorem toOrderHom_apply (F : IncFiltration ι α) (i : ι) : F.toOrderHom i = F i := rfl

end IncFiltration

-- The following are not translated correctly by `@[to_dual]`.
namespace DecFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

theorem antitone (F : DecFiltration ι α) : Antitone (F : ι → α) :=
  fun _ _ h => F.le_of_le h

instance : OrderHomClass (DecFiltration ι α) ιᵒᵈ α where
  map_rel F _ _ h := F.le_of_le h

/-- View a decreasing filtration as an order homomorphism `ιᵒᵈ →o α`. -/
def toOrderHom (F : DecFiltration ι α) : ιᵒᵈ →o α :=
  ⟨fun i => F (OrderDual.ofDual i), fun _ _ h => F.le_of_le h⟩

@[simp] theorem toOrderHom_apply (F : DecFiltration ι α) (i : ιᵒᵈ) :
    F.toOrderHom i = F (OrderDual.ofDual i) := rfl

end DecFiltration

end
