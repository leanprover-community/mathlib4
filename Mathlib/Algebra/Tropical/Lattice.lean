/-
Copyright (c) 2021 Yakov Pechersky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yakov Pechersky
-/
module

public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Order.Bounds.OrderIso

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Order on tropical algebraic structure

This file defines the orders induced on tropical algebraic structures by the underlying type.

## Main declarations

* `ConditionallyCompleteLattice (MinTropical R)`/`ConditionallyCompleteLattice (MaxTropical R)`
* `ConditionallyCompleteLinearOrder (MinTropical R)`/
  `ConditionallyCompleteLinearOrder (MaxTropical R)`

## Implementation notes

The order induced is the definitionally equal underlying order, which makes the proofs and
constructions quicker to implement.
-/

public section


variable {R : Type*}

namespace MinTropical

@[to_dual]
instance [SemilatticeInf R] : SemilatticeInf (MinTropical R) where
  inf := fun x y ↦ trop (untrop x ⊓ untrop y)
  le_inf := fun _ _ _ ↦ @SemilatticeInf.le_inf R _ _ _ _
  inf_le_left := fun _ _ ↦ inf_le_left
  inf_le_right := fun _ _ ↦ inf_le_right

@[to_dual]
instance [SemilatticeSup R] : SemilatticeSup (MinTropical R) where
  sup := fun x y ↦ trop (untrop x ⊔ untrop y)
  sup_le := fun _ _ _ ↦ @SemilatticeSup.sup_le R _ _ _ _
  le_sup_left := fun _ _ ↦ le_sup_left
  le_sup_right := fun _ _ ↦ le_sup_right

@[to_dual]
instance [Lattice R] : Lattice (MinTropical R) where

@[to_dual]
instance [SupSet R] : SupSet (MinTropical R) where sSup s := trop (sSup (untrop '' s))

@[to_dual]
instance [InfSet R] : InfSet (MinTropical R) where sInf s := trop (sInf (untrop '' s))

@[to_dual]
instance [Preorder R] [OrderSupSet R] : OrderSupSet (MinTropical R) where
  isLUB_sSup_of_isLUB _ _ hx := by
    rw [← tropOrderIso.symm.isLUB_image'] at hx ⊢
    exact hx.isLUB_sSup

@[to_dual]
instance [Preorder R] [OrderInfSet R] : OrderInfSet (MinTropical R) where
  isGLB_sInf_of_isGLB _ _ hx := by
    rw [← tropOrderIso.symm.isGLB_image'] at hx ⊢
    exact hx.isGLB_sInf

@[to_dual]
instance [ConditionallyCompleteLattice R] : ConditionallyCompleteLattice (MinTropical R) where
  exists_isLUB_of_nonempty_bddAbove s hn hb := ⟨sSup s,
    .of_image untrop_le_iff <| isLUB_csSup (hn.image _) (untrop_monotone.map_bddAbove hb)⟩
  exists_isGLB_of_nonempty_bddBelow s hn hb := ⟨sInf s,
    .of_image untrop_le_iff <| isGLB_csInf (hn.image _) (untrop_monotone.map_bddBelow hb)⟩

instance [ConditionallyCompleteLinearOrder R] : ConditionallyCompleteLinearOrder (MinTropical R) :=
  { instConditionallyCompleteLattice, instLinearOrder with
    csSup_of_not_bddAbove := by
      intro s hs
      have : Set.range untrop = (Set.univ : Set R) := Equiv.range_eq_univ tropEquiv.symm
      simp only [sSup, Set.image_empty, trop_inj_iff]
      apply csSup_of_not_bddAbove
      contrapose hs
      change BddAbove (tropOrderIso.symm '' s) at hs
      exact tropOrderIso.symm.bddAbove_image.1 hs
    csInf_of_not_bddBelow := by
      intro s hs
      have : Set.range untrop = (Set.univ : Set R) := Equiv.range_eq_univ tropEquiv.symm
      simp only [sInf, Set.image_empty, trop_inj_iff]
      apply csInf_of_not_bddBelow
      contrapose hs
      change BddBelow (tropOrderIso.symm '' s) at hs
      exact tropOrderIso.symm.bddBelow_image.1 hs }

end MinTropical
