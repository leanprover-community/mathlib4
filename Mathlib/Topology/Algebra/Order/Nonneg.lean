/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Algebra.Order.Nonneg.Basic
public import Mathlib.Algebra.Order.Nonneg.Interval
public import Mathlib.Algebra.Order.Nonneg.Module
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.Nonneg

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Topological algebra on the nonnegative elements of an ordered type

This file shows that `Nonneg α` inherits the order topology and the continuity of the algebraic
operations of `α`.
-/

public section

open Set

variable {α : Type*} [TopologicalSpace α]

namespace Nonneg

instance [Zero α] [LinearOrder α] [OrderTopology α] : OrderTopology (Nonneg α) :=
  ⟨strictMono_val.induced_topology_eq_preorder <| by rw [range_val]; exact ordConnected_Ici⟩

instance [AddMonoid α] [Preorder α] [AddLeftMono α] [ContinuousAdd α] :
    ContinuousAdd (Nonneg α) :=
  ⟨(continuous_val.fst'.add continuous_val.snd').nonnegMk _⟩

instance [MulZeroClass α] [Preorder α] [PosMulMono α] [ContinuousMul α] :
    ContinuousMul (Nonneg α) :=
  ⟨(continuous_val.fst'.mul continuous_val.snd').nonnegMk _⟩

instance [Semiring α] [PartialOrder α] [IsOrderedRing α] [IsTopologicalSemiring α] :
    IsTopologicalSemiring (Nonneg α) where

instance [Zero α] [SemilatticeSup α] [Sub α] [ContinuousSub α] [ContinuousSup α] :
    ContinuousSub (Nonneg α) :=
  ⟨((continuous_val.fst'.sub continuous_val.snd').sup continuous_const).nonnegMk _⟩

instance {β : Type*} [Semiring α] [PartialOrder α] [SMul α β] [TopologicalSpace β]
    [ContinuousSMul α β] : ContinuousSMul (Nonneg α) β :=
  ⟨continuous_val.fst'.smul continuous_snd⟩

end Nonneg
