/-
Copyright (c) 2026 Jordan D. Endres. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jordan D. Endres
-/
module

public import Mathlib.Order.CompleteLattice.DirectedSupClosed
public import Mathlib.Algebra.Group.Subsemigroup.Defs

/-!
# Commutativity of Directed Suprema for `SetLike.DirectedSupClosed`

This module factors the duplicated `isMulCommutative_iSup` / `isAddCommutative_iSup` proofs across
`Subsemigroup`, `AddSubsemigroup`, `Submonoid`, `AddSubmonoid`, `Subgroup`, `AddSubgroup`,
`Subsemiring`, `Subring`, `NonUnitalSubsemiring`, `NonUnitalSubring`, `Subalgebra`,
`NonUnitalSubalgebra`, `StarSubalgebra`, `NonUnitalStarSubalgebra`, `Subfield`, and
`IntermediateField`, and adds the missing `sSup` and `OrderHom` variants.

## Main results

* `SetLike.isMulCommutative_sSup` / `SetLike.isAddCommutative_sSup`: a nonempty directed `sSup` of
  commutative subobjects is commutative.
* `SetLike.isMulCommutative_iSup` / `SetLike.isAddCommutative_iSup`: a nonempty directed `iSup` of
  commutative subobjects is commutative.
* `SetLike.isMulCommutative_iSup_of_coe_bot` / `SetLike.isAddCommutative_iSup_of_coe_bot`:
  nonemptiness-free variant when `((⊥ : A) : Set B) = ∅`.
* `SetLike.isMulCommutative_iSup_of_orderHom` / `SetLike.isAddCommutative_iSup_of_orderHom`:
  specialization to order homomorphisms from nonempty directed preorders.

## Tags

SetLike, directed supremum, commutative, subobjects
-/

@[expose] public section

namespace SetLike

section SupSet

variable {A B : Type*} [Mul B] [SetLike A B] [LE A] [SupSet A] [IsMemLE A B]
  [MulMemClass A B] [DirectedSupClosed A B]

/-- The supremum of a nonempty directed set of commutative subobjects is commutative. -/
@[to_additive
/-- The supremum of a nonempty directed set of additive commutative subobjects is commutative. -/]
theorem isMulCommutative_sSup {S : Set A} (hSne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S)
    [hComm : ∀ s : S, IsMulCommutative s.val] : IsMulCommutative (sSup S : A) := by
  refine .of_setLike_mul_comm ?_
  simp_rw [← SetLike.mem_coe, coe_sSup_of_directedOn hSne hS, Set.mem_iUnion,
    SetLike.mem_coe, exists_prop, forall_exists_index, and_imp]
  intro a s hs ha b t ht hb
  obtain ⟨u, huS, hsu, htu⟩ := hS s hs t ht
  have : IsMulCommutative u := hComm ⟨u, huS⟩
  exact setLike_mul_comm (le_iff_mem_imp_mem.mp hsu ha) (le_iff_mem_imp_mem.mp htu hb)

/-- The supremum of a nonempty directed family of commutative subobjects is commutative. -/
@[to_additive
/-- The supremum of a nonempty directed family of additive commutative subobjects is
commutative. -/]
theorem isMulCommutative_iSup {ι : Sort*} [Nonempty ι] {S : ι → A}
    [hS : ∀ i, IsMulCommutative (S i)] (dir : Directed (· ≤ ·) S) :
    IsMulCommutative (⨆ i, S i : A) := by
  refine .of_setLike_mul_comm ?_
  simp_rw [← SetLike.mem_coe, coe_iSup_of_directed dir, Set.mem_iUnion,
    SetLike.mem_coe, forall_exists_index]
  intro a i ha b j hb
  obtain ⟨k, hik, hjk⟩ := dir i j
  exact setLike_mul_comm (le_iff_mem_imp_mem.mp hik ha) (le_iff_mem_imp_mem.mp hjk hb)

end SupSet

section Preorder

variable {A B : Type*} [Mul B] [SetLike A B] [Preorder A] [SupSet A] [IsMemLE A B]
  [MulMemClass A B] [DirectedSupClosed A B]

/-- The supremum of an order homomorphism of commutative subobjects from a nonempty directed
preorder is commutative. -/
@[to_additive
/-- The supremum of an order homomorphism of additive commutative subobjects from a nonempty
directed preorder is commutative. -/]
theorem isMulCommutative_iSup_of_orderHom {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    (S : ι →o A) [∀ i, IsMulCommutative (S i)] : IsMulCommutative (⨆ i, S i : A) :=
  isMulCommutative_iSup S.monotone.directed_le

end Preorder

section CompleteLattice

variable {A B : Type*} [Mul B] [SetLike A B] [CompleteLattice A] [IsMemLE A B]
  [MulMemClass A B] [DirectedSupClosed A B]

/-- When `⊥` has empty carrier, the supremum of any directed family (even empty) of commutative
subobjects is commutative. -/
@[to_additive
/-- When `⊥` has empty carrier, the supremum of any directed family (even empty) of additive
commutative subobjects is commutative. -/]
theorem isMulCommutative_iSup_of_coe_bot (hbot : ((⊥ : A) : Set B) = ∅)
    {ι : Sort*} {S : ι → A} [hS : ∀ i, IsMulCommutative (S i)] (dir : Directed (· ≤ ·) S) :
    IsMulCommutative (⨆ i, S i : A) := by
  refine .of_setLike_mul_comm ?_
  simp_rw [← SetLike.mem_coe, coe_iSup_of_directed_of_coe_bot hbot dir, Set.mem_iUnion,
    SetLike.mem_coe, forall_exists_index]
  intro a i ha b j hb
  obtain ⟨k, hik, hjk⟩ := dir i j
  exact setLike_mul_comm (le_iff_mem_imp_mem.mp hik ha) (le_iff_mem_imp_mem.mp hjk hb)

end CompleteLattice

end SetLike
