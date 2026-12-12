/-
Copyright (c) 2026 Pavel Zorin-Kranich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Zorin-Kranich
-/
module

public import Mathlib.Order.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.DiscreteOrder
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Ordering orders by inclusion

Preorders and partial orders on a fixed type are ordered by inclusion of their LE relations.
Preorders form a `CompleteLattice` with this order.

Partial orders admit infima of nonempty sets (`PartialOrders.csInf`)
and suprema of sets bounded above (`PartialOrders.csSup`).
-/

@[expose] public section

/- Delaborating `LE.le` to `≤` is confusing when several orders are present.
We delaborate to an explicit form instead. -/
open Lean.PrettyPrinter.Delaborator in
@[local delab app.LE.le] private meta def delabLe : Delab :=
  withOptionAtCurrPos `pp.explicit true delabApp

variable {α : Type*}

namespace Preorders

instance : PartialOrder (Preorder α) :=
  PartialOrder.lift (fun p : Preorder α ↦ p.le) (by intro _ _ h; dsimp at h; ext _ _; rw [h])

@[simp] theorem le_eq (p q : Preorder α) : p ≤ q ↔ ∀ a b, p.le a b → q.le a b := Iff.rfl

/-- The smallest preorder that extends a given relation. -/
@[instance_reducible]
def Preorder.reflTransGen (r : α → α → Prop) : Preorder α where
  le := Relation.ReflTransGen r
  le_refl a := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- Reflexive transitive closure is lower adjoint to taking the `le` relation. -/
def giReflTransGen :
    GaloisInsertion Preorder.reflTransGen (fun p : Preorder α ↦ p.le) where
  choice r h : Preorder α :=
    have r_of_reflTransGen {a b : α} (hab : Relation.ReflTransGen r a b) : r a b := h a b hab
    {
      le := r
      le_refl a := r_of_reflTransGen .refl
      le_trans a b c hab hbc :=
        r_of_reflTransGen <| (Relation.ReflTransGen.single hab).tail hbc
    }
  gc r p := by
    change (∀ a b, Relation.ReflTransGen r a b → p.le a b) ↔
      (∀ a b, r a b → p.le a b)
    constructor
    · intro h a b hab
      exact h a b (Relation.ReflTransGen.single hab)
    · intro h a b hab
      induction hab with
      | refl => exact p.le_refl _
      | tail _ hbc ih => exact p.le_trans _ _ _ ih (h _ _ hbc)
  le_l_u p a b hab := .single hab
  choice_eq r h := by
    ext a b
    constructor
    · exact Relation.ReflTransGen.single
    · exact h a b

instance : CompleteLattice (Preorder α) where
  top := {
    le _ _ := True
    lt _ _ := False
    le_refl := by tauto
    le_trans := by tauto
    lt_iff_le_not_ge := by tauto }
  le_top _ _ _ _ := trivial
  bot := {
    le := Eq
    lt _ _ := False
    le_refl := Eq.refl
    le_trans _ _ _ := Eq.trans
    lt_iff_le_not_ge := by tauto }
  bot_le p a b h_a_eq_b := by rw [h_a_eq_b]
  __ := giReflTransGen.liftCompleteLattice

theorem inf_le_iff (p q : Preorder α) (a b : α) :
    (p ⊓ q).le a b ↔ p.le a b ∧ q.le a b := Iff.rfl

theorem sup_le_iff (p q : Preorder α) (a b : α) :
    (p ⊔ q).le a b ↔ Relation.ReflTransGen (fun x y ↦ p.le x y ∨ q.le x y) a b := Iff.rfl

@[simp] theorem sInf_le_iff (s : Set (Preorder α)) (a b : α) :
    (sInf s).le a b ↔ ∀ p ∈ s, p.le a b := by
  change sInf ((fun p : Preorder α ↦ p.le) '' s) a b ↔ _
  simp

@[simp] theorem sSup_le_iff (s : Set (Preorder α)) (a b : α) :
    (sSup s).le a b ↔ Relation.ReflTransGen (fun x y ↦ ∃ p ∈ s, p.le x y) a b := by
  change Relation.ReflTransGen (sSup ((fun p : Preorder α ↦ p.le) '' s)) a b ↔ _
  congr! 3
  simp

end Preorders

namespace PartialOrders

instance : PartialOrder (PartialOrder α) :=
  PartialOrder.lift (@PartialOrder.toPreorder α) PartialOrder.toPreorder_injective

instance : OrderBot (PartialOrder α) where
  toBot := PartialOrder.instBot
  bot_le p a b h_a_eq_b := by rw [h_a_eq_b]

instance : SemilatticeInf (PartialOrder α) where
  inf p q := {
    toPreorder := p.toPreorder ⊓ q.toPreorder
    le_antisymm a b hab hba := p.le_antisymm a b hab.1 hba.1 }
  inf_le_left _ _ _ _ h := h.left
  inf_le_right _ _ _ _ h := h.right
  le_inf _ _ _ hp hq a b h := ⟨hp a b h, hq a b h⟩

/-- The infimum of a nonempty set of partial orders. -/
@[instance_reducible]
def csInf {s : Set (PartialOrder α)} (hs : s.Nonempty) : PartialOrder α where
  toPreorder := sInf <| (·.toPreorder) '' s
  le_antisymm a b hab hba := by
    obtain ⟨p, hp⟩ := hs
    rw [Preorders.sInf_le_iff, Set.forall_mem_image] at hab hba
    exact p.le_antisymm a b (hab hp) (hba hp)

theorem csInf_le_iff {s : Set (PartialOrder α)} (hs : s.Nonempty) (a b : α) :
    (csInf hs).le a b ↔ ∀ p ∈ s, p.le a b := by
  simp

theorem isGLB_csInf {s : Set (PartialOrder α)} (hs : s.Nonempty) : IsGLB s (csInf hs) where
  /- is lower bound -/
  left p hp a b hab := (csInf_le_iff hs a b).mp hab p hp
  /- is greater than every lower bound -/
  right _l hl a b hab := (csInf_le_iff hs a b).mpr fun _p hp ↦ hl hp a b hab

/-- The supremum of a bounded-above set of partial orders. -/
@[instance_reducible]
def csSup {s : Set (PartialOrder α)} (hs : BddAbove s) : PartialOrder α where
  toPreorder := sSup <| (·.toPreorder) '' s
  le_antisymm a b hab hba := by
    obtain ⟨q, hq⟩ := hs
    have h : sSup ((·.toPreorder) '' s) ≤ q.toPreorder :=
      sSup_le (by rw [Set.forall_mem_image]; intro _p hp; exact hq hp)
    exact q.le_antisymm a b (h a b hab) (h b a hba)

theorem csSup_le_iff {s : Set (PartialOrder α)} (hs : BddAbove s) (a b : α) :
    (csSup hs).le a b ↔ Relation.ReflTransGen (fun x y ↦ ∃ p ∈ s, p.le x y) a b := by
  simp

theorem isLUB_csSup {s : Set (PartialOrder α)} (hs : BddAbove s) : IsLUB s (csSup hs) where
  /- is upper bound -/
  left p hp := le_sSup (Set.mem_image_of_mem (·.toPreorder) hp)
  /- is less than every upper bound -/
  right q h := by
    change sSup _ ≤ q.toPreorder
    apply sSup_le
    rw [Set.forall_mem_image]
    intro _p hp
    exact h hp

theorem bddAbove_of_directed {d : Set (PartialOrder α)} (hd : DirectedOn (· ≤ ·) d) :
    BddAbove d := by
  let preorder := sSup <| (·.toPreorder) '' d
  have h {a b} :
      preorder.le a b ↔ Relation.ReflTransGen (fun x y ↦ ∃ p ∈ d, p.le x y) a b := by
    simp
  have eq_or_exists_le {a b} (hab : preorder.le a b) : a = b ∨ ∃ p ∈ d, p.le a b := by
    rw [h] at hab
    induction hab with
    | refl => left; rfl
    | tail _ hbc ih =>
      right
      obtain ⟨q, hq, hbc⟩ := hbc
      rcases ih with rfl | ⟨p, hp, hab⟩
      · exact ⟨q, hq, hbc⟩
      · obtain ⟨r, hr, hpr, hqr⟩ := hd p hp q hq
        exact ⟨r, hr, r.le_trans _ _ _ (hpr _ _ hab) (hqr _ _ hbc)⟩
  use {
    toPreorder := preorder
    le_antisymm a b hab hba := by
      rcases eq_or_exists_le hab with hEq | ⟨p, hp, hab⟩
      · exact hEq
      rcases eq_or_exists_le hba with hEq | ⟨q, hq, hba⟩
      · exact hEq.symm
      obtain ⟨r, _, hpr, hqr⟩ := hd p hp q hq
      exact r.le_antisymm _ _ (hpr _ _ hab) (hqr _ _ hba)
  }
  intro p hp
  exact le_sSup (Set.mem_image_of_mem (·.toPreorder) hp)

noncomputable section CompletePartialOrder

instance instSupSet : SupSet (PartialOrder α) where
  sSup s :=
    letI := Classical.propDecidable (BddAbove s)
    if h : BddAbove s then csSup h else ⊥

@[simp] theorem sSup_eq_csSup {s : Set (PartialOrder α)} (h : BddAbove s) : sSup s = csSup h :=
  dite_eq_left h

instance : CompletePartialOrder (PartialOrder α) where
  toSupSet := instSupSet
  lubOfDirected d hd := by
    rw [sSup_eq_csSup (bddAbove_of_directed hd)]
    exact isLUB_csSup _

instance instInfSet : InfSet (PartialOrder α) where
  sInf s :=
    letI := Classical.propDecidable (s.Nonempty)
    if h : s.Nonempty then csInf h else ⊥

@[simp] theorem sInf_eq_csInf {s : Set (PartialOrder α)} (h : s.Nonempty) : sInf s = csInf h :=
  dite_eq_left h

instance : ConditionallyCompletePartialOrder (PartialOrder α) where
  toSupSet := instSupSet
  isLUB_csSup_of_directed _s _directed _nonempty bddAbove := by
    rw [sSup_eq_csSup bddAbove]
    exact isLUB_csSup bddAbove
  toInfSet := instInfSet
  isGLB_csInf_of_directed _s _directed nonempty _bddBelow := by
    rw [sInf_eq_csInf nonempty]
    exact isGLB_csInf nonempty

end CompletePartialOrder

end PartialOrders
