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

This file defines `IncFiltration ι α` and `DecFiltration ι α`, the structures of increasing and
decreasing filtrations of a complete lattice `α` indexed by a preorder `ι`.

## Main definitions

* `IncFiltration ι α` : an increasing filtration; `F i` is monotone in `i`, and `F.lt i` stores
  the join `⨆ j < i, F j` as data.
* `DecFiltration ι α` : a decreasing filtration; `F i` is antitone in `i`, and `F.gt i` stores
  the join `⨆ j > i, F j` as data.
* `FunLike` instance for both.
* Basic lemmas: `le_of_le`, `lt_eq`, `le_lt`, `lt_le_self`, `monotone` / `antitone`.

## Implementation note

`lt` / `gt` is stored as data rather than computed so that graded pieces of related filtrations
are definitionally equal. For example, `(F.shift n).gr i = F.gr (i + n)` holds by `rfl`
(see `LinearAlgebra.Filtration.TensorProduct`).

Most `DecFiltration` API is auto-generated from `IncFiltration` via
`@[to_dual (dont_translate := α)]`. The `dont_translate := α` annotation prevents `to_dual`
from dualizing the value type, which would incorrectly swap `⨆` with `⨅`.
The structure pairing is established with
`insert_to_dual_translation IncFiltration DecFiltration`. Exceptions hand-written for both
directions: `monotone`/`antitone`, `coe_mk`, `FunLike`, `instOrderHomClass`, `toOrderHom`.
-/

@[expose] public section

insert_to_dual_translation IncFiltration DecFiltration

to_dual_name_hint Inc Dec, Lt Gt

/-- An increasing filtration with values in `α`, indexed by `ι`.
`lt i` is the join `⨆ j < i, toFun j`, stored as data so that graded pieces of related
filtrations are definitionally equal. -/
structure IncFiltration (ι α : Type*) [Preorder ι] [CompleteLattice α] where
  /-- The underlying function of the filtration. -/
  toFun : ι → α
  /-- Monotonicity: `i ≤ j → F i ≤ F j`. -/
  le_of_le' ⦃i j : ι⦄ : i ≤ j → toFun i ≤ toFun j
  /-- The previous step: the join of all `F j` with `j < i`. -/
  lt : ι → α := fun i ↦ ⨆ (j) (_ : j < i), toFun j
  /-- Proof that `lt` equals the formula `⨆ j < i, F j`. -/
  lt_eq' (i : ι) : lt i = ⨆ (j) (_ : j < i), toFun j := by intros; rfl

/-- A decreasing filtration with values in `α`, indexed by `ι`.
`gt i` is the join `⨆ j > i, toFun j`, stored as data. -/
structure DecFiltration (ι α : Type*) [Preorder ι] [CompleteLattice α] where
  /-- The underlying function of the filtration. -/
  toFun : ι → α
  /-- Antitonicity condition: `j ≤ i → F i ≤ F j`. -/
  le_of_le' ⦃i j : ι⦄ : j ≤ i → toFun i ≤ toFun j
  /-- The next step: the join of all `F j` with `j > i`. -/
  gt : ι → α := fun i ↦ ⨆ (j) (_ : i < j), toFun j
  /-- Proof that `gt` equals the formula `⨆ j > i, F j`. -/
  gt_eq' (i : ι) : gt i = ⨆ (j) (_ : i < j), toFun j := by intros; rfl

/- Register field-level pairings for `to_dual`. -/
insert_to_dual_translation IncFiltration.le_of_le' DecFiltration.le_of_le'
insert_to_dual_translation IncFiltration.lt DecFiltration.gt
insert_to_dual_translation IncFiltration.lt_eq' DecFiltration.gt_eq'

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

instance : FunLike (IncFiltration ι α) ι α where
  coe F := F.toFun
  coe_injective F G h := by
    cases F; cases G
    simp only at h
    subst h
    congr 1
    funext i
    simp [*]

end IncFiltration

namespace DecFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

instance : FunLike (DecFiltration ι α) ι α where
  coe F := F.toFun
  coe_injective F G h := by
    cases F; cases G
    simp only at h
    subst h
    congr 1
    funext i
    simp [*]

end DecFiltration

/- Register the FunLike instance pairing for `to_dual`. -/
insert_to_dual_translation IncFiltration.instFunLike DecFiltration.instFunLike

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

@[simp]
theorem coe_mk (f : ι → α) (hf : ∀ ⦃i j : ι⦄, i ≤ j → f i ≤ f j) (lt : ι → α)
    (hlt : ∀ i, lt i = ⨆ (j : ι), ⨆ (_ : j < i), f j) (i : ι) :
    (⟨f, hf, lt, hlt⟩ : IncFiltration ι α) i = f i := rfl

/-- `@[to_dual (dont_translate := α) (attr := ext)]` generates `DecFiltration.ext`. -/
@[to_dual (dont_translate := α) (attr := ext)]
theorem ext {F G : IncFiltration ι α} (h : ∀ i, F i = G i) : F = G :=
  DFunLike.ext F G h

/-- Monotonicity: `i ≤ j → F i ≤ F j`. -/
@[to_dual (dont_translate := α)]
theorem le_of_le (F : IncFiltration ι α) ⦃i j : ι⦄ (h : i ≤ j) : F i ≤ F j :=
  F.le_of_le' h

/-- `F.lt i` equals the join of all `F j` with `j < i`. -/
@[to_dual (dont_translate := α) (attr := simp)]
theorem lt_eq (F : IncFiltration ι α) (i : ι) :
    F.lt i = ⨆ (j) (_ : j < i), F j :=
  F.lt_eq' i

/-- `F.lt i` is at most `F i`. -/
@[to_dual (dont_translate := α)]
theorem lt_le_self (F : IncFiltration ι α) (i : ι) : F.lt i ≤ F i := by
  rw [F.lt_eq']
  exact iSup_le fun j => iSup_le fun hj => F.le_of_le' (le_of_lt hj)

/-- For any `j < i`, `F j ≤ F.lt i`. -/
@[to_dual (dont_translate := α)]
theorem le_lt (F : IncFiltration ι α) {i j : ι} (h : j < i) : F j ≤ F.lt i := by
  rw [F.lt_eq']
  exact le_iSup_of_le j (le_iSup_of_le h le_rfl)

/-- `F` is monotone as a function `ι → α`.
Note: `Monotone` does not translate to `Antitone` via `@[to_dual]` due to implicit argument
conventions; `DecFiltration.antitone` is stated separately. -/
theorem monotone (F : IncFiltration ι α) : Monotone (F : ι → α) :=
  fun _ _ h => F.le_of_le h

end IncFiltration

namespace DecFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

@[simp]
theorem coe_mk (f : ι → α) (hf : ∀ ⦃i j : ι⦄, j ≤ i → f i ≤ f j) (gt : ι → α)
    (hgt : ∀ i, gt i = ⨆ (j : ι), ⨆ (_ : i < j), f j) (i : ι) :
    (⟨f, hf, gt, hgt⟩ : DecFiltration ι α) i = f i := rfl

/-- `F` is antitone as a function `ι → α`. -/
theorem antitone (F : DecFiltration ι α) : Antitone (F : ι → α) :=
  fun _ _ h => F.le_of_le h

end DecFiltration

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- Replace `toFun` and `lt` by definitionally better (propositionally equal) functions. -/
@[to_dual (dont_translate := α)]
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

/-- `F.lt i = F (Order.pred i)` when `ι` is a pred-order. -/
@[simp]
theorem lt_eq_pred [PredOrder ι] [NoMinOrder ι] (F : IncFiltration ι α) (i : ι) :
    F.lt i = F (Order.pred i) := by
  rw [F.lt_eq]
  apply le_antisymm
  · apply iSup_le; intro j; apply iSup_le; intro hj
    exact F.le_of_le (Order.le_pred_of_lt hj)
  · exact le_iSup₂_of_le (Order.pred i) (Order.pred_lt i) le_rfl

/-- `IncFiltration` is an `OrderHomClass`: the coercion to `ι → α` is monotone. -/
instance instOrderHomClass : OrderHomClass (IncFiltration ι α) ι α where
  map_rel F _ _ h := F.le_of_le h

/-- View an increasing filtration as an order homomorphism `ι →o α`. -/
def toOrderHom (F : IncFiltration ι α) : ι →o α :=
  ⟨fun i => F i, fun _ _ h => F.le_of_le h⟩

@[simp] theorem toOrderHom_apply (F : IncFiltration ι α) (i : ι) : F.toOrderHom i = F i := rfl

end IncFiltration

namespace DecFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- `DecFiltration` is an `OrderHomClass` from `ιᵒᵈ` to `α`: the coercion is antitone on `ι`,
hence monotone when the domain is equipped with the dual order. -/
instance instOrderHomClass : OrderHomClass (DecFiltration ι α) ιᵒᵈ α where
  map_rel F _ _ h := F.le_of_le h

/-- View a decreasing filtration as an order homomorphism `ιᵒᵈ →o α`. -/
def toOrderHom (F : DecFiltration ι α) : ιᵒᵈ →o α :=
  ⟨fun i => F (OrderDual.ofDual i), fun _ _ h => F.le_of_le h⟩

/-- `F.gt i = F (Order.succ i)` when `ι` is a succ-order without maximum.
Dual of `IncFiltration.lt_eq_pred`. Written explicitly rather than generated via `@[to_dual]`
because the dual of `Order.pred` on `ι` is `Order.succ` on `ι`, which would produce a theorem
named `gt_eq_pred` whose content is about `Order.succ` — a misleading name. -/
@[simp]
theorem gt_eq_succ [SuccOrder ι] [NoMaxOrder ι] (F : DecFiltration ι α) (i : ι) :
    F.gt i = F (Order.succ i) := by
  rw [F.gt_eq]
  apply le_antisymm
  · apply iSup_le; intro j; apply iSup_le; intro hj
    exact F.le_of_le (Order.succ_le_of_lt hj)
  · exact le_iSup₂_of_le (Order.succ i) (Order.lt_succ i) le_rfl

end DecFiltration

-- `lt_succ_eq` and its dual need `LinearOrder` to avoid a Preorder diamond.
-- They are stated in a fresh section so that `LinearOrder` provides the unique `Preorder`.
namespace IncFiltration

section LinearSuccPred

variable {α : Type*} [CompleteLattice α]

/-- `F.lt (Order.succ i) = F i` when `ι` is a linear successor order without maximum.
Note: `LinearOrder` is required because `Order.le_of_lt_succ` lives in Mathlib's `LinearOrder`
section. This theorem and its dual `DecFiltration.gt_pred_eq` are written separately rather than
using `@[to_dual]`, because the dual of `Order.succ` on `ι` is `Order.pred` on `ι`, which would
produce a theorem about `pred` with a name containing `succ`. -/
@[simp]
theorem lt_succ_eq {ι : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι]
    (F : IncFiltration ι α) (i : ι) :
    F.lt (Order.succ i) = F i := by
  rw [F.lt_eq]
  apply le_antisymm
  · apply iSup_le; intro j; apply iSup_le; intro hj
    exact F.le_of_le (Order.le_of_lt_succ hj)
  · exact le_iSup₂_of_le i (Order.lt_succ i) le_rfl

end LinearSuccPred

end IncFiltration

namespace DecFiltration

section LinearSuccPred

variable {α : Type*} [CompleteLattice α]

/-- `F.gt (Order.pred i) = F i` when `ι` is a linear predecessor order without minimum.
Dual of `IncFiltration.lt_succ_eq`. -/
@[simp]
theorem gt_pred_eq {ι : Type*} [LinearOrder ι] [PredOrder ι] [NoMinOrder ι]
    (F : DecFiltration ι α) (i : ι) :
    F.gt (Order.pred i) = F i := by
  rw [F.gt_eq]
  apply le_antisymm
  · apply iSup_le; intro j; apply iSup_le; intro hj
    exact F.le_of_le (Order.le_of_pred_lt hj)
  · exact le_iSup₂_of_le i (Order.pred_lt i) le_rfl

end LinearSuccPred

end DecFiltration

end
