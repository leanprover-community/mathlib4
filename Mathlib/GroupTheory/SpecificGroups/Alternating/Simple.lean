/-
Copyright (c) 2025 Antoine Chambert-Loir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir
-/
module

public import Mathlib.GroupTheory.GroupAction.Iwasawa
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-! # The alternating group is simple

## Main results

* `Equiv.Perm.alternatingGroup_le_of_normal`:
  If `α` has at least 5 elements, then a nontrivial normal subgroup
  of `Equiv.Perm α` contains the alternating group.

* `alternatingGroup.normal_subgroup_eq_bot_or_eq_top`:
  If `α` has at least 5 elements, then a nontrivial normal subgroup of `alternatingGroup` is `⊤`.
* `alternatingGroup.isSimpleGroup`:
  If `α` has at least 5 elements, then `alternatingGroup α` is a simple group.

## Main definitions

The proofs of the above results follow from the Iwasawa criterion
applied to the following Iwasawa structures. Their definitions are similar:
the groups `Equiv.Perm α` and `alternatingGroup α` act on `α` hence
they act on `Set.powersetCard α n`, for any natural number `n`.
For `n = 2`, this gives an Iwaswa structure of `Equiv.Perm α`,
for `n = 3` or `n = 4`, this gives an Iwasawa structure of `alternatingGroup α`.

* `Equiv.Perm.iwasawaStructureTwo`:
  the natural `IwasawaStructure` of `Equiv.Perm α` acting on `Set.powersetCard α 2`.
  Its commutative subgroups consist of the permutations with support in a given element
  of `Set.powersetCard α 2`. They are cyclic of order 2.
* `alternatingGroup.iwasawaStructureThree`:
  the natural `IwasawaStructure` of `alternatingGroup α` acting on `Set.powersetCard α 3`.

  Its commutative subgroups consist of the permutations with support
  in a given element of `Set.powersetCard α 2`. They are cyclic of order 3.
* `alternatingGroup.iwasawaStructureFour`:
  the natural `IwasawaStructure` of `alternatingGroup α` acting on `Set.powersetCard α 4`

  Its commutative subgroups consist of the permutations of cycleType (2, 2) with support
  in a given element of `Set.powersetCard α 2`. They have order 4 and exponent 2 (`IsKleinFour`).

## TODO

This file contains one uncomfortable use of `convert`: on line 78, to identify `MulAut.conj`
and `ConjAct.toConjAct`.
-/

@[expose] public section

open scoped Pointwise

open MulAction Equiv.Perm Equiv Set.powersetCard Subgroup

namespace Equiv.Perm

variable {α : Type*} [Finite α] [DecidableEq α]

set_option backward.isDefEq.respectTransparency.types false in
/-- The Iwasawa structure of `Perm α` acting on `Set.powersetCard α 2`. -/
def iwasawaStructureTwo [∀ s : Set α, DecidablePred fun x ↦ x ∈ s] :
    IwasawaStructure (Perm α) (Set.powersetCard α 2) where
  T s := (ofSubtype : Perm (s : Set α) →* Perm α).range
  is_comm s := by
    have : IsMulCommutative (Perm s) := isMulCommutative_iff_card_le_two.mpr (by simp)
    infer_instance
  is_conj g s := by
    convert! (conj_smul_range_ofSubtype g s).symm
  is_generator := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro g hg
    obtain ⟨a, b, hab, rfl⟩ := Equiv.Perm.isSwap_iff_exists_ne_eq_swap.1 hg
    apply Subgroup.mem_iSup_of_mem ⟨{a, b}, Finset.card_pair hab⟩
    exact ⟨swap ⟨a, by simp⟩ ⟨b, by simp⟩, Equiv.Perm.ofSubtype_swap_eq _ _⟩

@[deprecated (since := "2026-12-21")]
alias iwasawaStructure_two := iwasawaStructureTwo

/-- If `α` has at least 5 elements, then any nontrivial
normal subgroup of `Equiv.Perm α` contains `alternatingGroup α`. -/
theorem alternatingGroup_le_of_normal
    {α : Type*} [DecidableEq α] [Fintype α] (hα : 5 ≤ Nat.card α)
    {N : Subgroup (Perm α)} [N.Normal] (ntN : Nontrivial N) :
    alternatingGroup α ≤ N := by
  rw [← alternatingGroup.commutator_perm_eq hα]
  have : IsPreprimitive (Perm α) (Set.powersetCard α 2) := by
    apply Set.powersetCard.isPreprimitive_perm <;> grind
  classical
  apply iwasawaStructureTwo.commutator_le
  exact fixedPoints_ne_univ_of_faithfulSMul (by simp) (by grind)

end Equiv.Perm

namespace alternatingGroup

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The Iwasawa structure of `alternatingGroup α` acting on `Set.powersetCard α 3`. -/
def iwasawaStructureThree : IwasawaStructure (alternatingGroup α) (Set.powersetCard α 3) where
  T s := (alternatingGroup.ofSubtype s).range
  is_comm s := by
    have : IsMulCommutative (alternatingGroup s) := isMulCommutative_of_card_le_three (by simp)
    infer_instance
  is_conj g s := (conj_smul_range_ofSubtype s g).symm
  is_generator := by
    rw [eq_top_iff, ← closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro g hg
    apply Subgroup.mem_iSup_of_mem ⟨(g : Perm α).supportFinset, hg.card_supportFinset⟩
    rw [mem_range_ofSubtype_iff]

@[deprecated (since := "2026-12-21")]
alias iwasawaStructure_three := iwasawaStructureThree

/-- If `α` has at least 5 elements, but not 6,
then the only nontrivial normal subgroup of `alternatingGroup α`
is `⊤`. -/
theorem normal_subgroup_eq_bot_or_eq_top_of_card_ne_six
    (hα : 5 ≤ Nat.card α) (hα' : Nat.card α ≠ 6)
    {N : Subgroup (alternatingGroup α)} [N.Normal] :
    N = ⊥ ∨ N = ⊤ := by
  rw [or_iff_not_imp_left, ← ne_eq, ← Subgroup.nontrivial_iff_ne_bot]
  intro hN
  have : IsPreprimitive (alternatingGroup α) (Set.powersetCard α 3) := by
    refine Set.powersetCard.isPreprimitive_alternatingGroup (by simp) ?_ ?_
    · exact lt_of_lt_of_le (by simp) hα
    · simpa using hα'
  rw [eq_top_iff, ← commutator_alternatingGroup_eq_top (by simpa using hα)]
  apply iwasawaStructureThree.commutator_le
  exact fixedPoints_ne_univ_of_faithfulSMul (by simp) (by grind)

theorem mem_map_kleinFour_ofSubtype {s : Finset α} (hs : s.card = 4) (k : alternatingGroup α) :
    k ∈ (kleinFour s).map (ofSubtype s) ↔
      (k : Perm α).supportFinset ⊆ s ∧ ((k : Perm α) = 1 ∨ (k : Perm α).cycleType = {2, 2}) := by
  have hs : Nat.card s = 4 := by simpa [Nat.card_eq_finsetCard]
  by_cases hk : (k : Perm α).supportFinset ⊆ s
  · obtain ⟨σ, rfl⟩ := (mem_range_ofSubtype_iff s k).mpr hk
    simp_rw [and_iff_right hk, Subgroup.mem_map, ofSubtype_inj, existsAndEq, and_true,
      ← SetLike.mem_coe, coe_kleinFour_of_card_eq_four hs]
    simp [cycleType_ofSubtype, coe_ofSubtype, map_eq_one_iff _ Perm.ofSubtype_injective]
  · simp_rw [hk, false_and, iff_false]
    contrapose hk
    exact (mem_range_ofSubtype_iff s k).mp (Subgroup.map_le_range _ _ hk)

theorem map_kleinFour_conj (s : Finset α) (hs : s.card = 4) (g : alternatingGroup α) :
    (kleinFour _).map (ofSubtype (g • s)) = MulAut.conj g • ((kleinFour s).map (ofSubtype s)) := by
  rcases g with ⟨g, hg⟩
  ext ⟨k, hk⟩
  simp_rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_map_kleinFour_ofSubtype hs,
    mk_smul, MulAut.smul_def, ← map_inv, MulAut.coe_conj_apply,
        supportFinset_conj_eq_smul_supportFinset,
    mem_map_kleinFour_ofSubtype (s := g • s) (by simpa), Finset.subset_smul_finset_iff,
    MulEquiv.map_eq_one_iff, Subgroup.coe_inv, MulAut.conj_apply, cycleType_conj]

/-- The Iwasawa structure of `alternatingGroup α` acting on `Set.powersetCard α 4`,
provided `α` has at least 5 elements. -/
def iwasawaStructureFour (h5 : 5 ≤ Nat.card α) :
    IwasawaStructure (alternatingGroup α) (Set.powersetCard α 4) where
  T s := (kleinFour s).map (ofSubtype s)
  is_comm s := by
    have : IsMulCommutative (kleinFour s) :=
      (kleinFour_isKleinFour (by simp)).isMulCommutative
    infer_instance
  is_conj g s := map_kleinFour_conj s.val s.prop g
  is_generator := by
    rw [eq_top_iff, ← closure_cycleType_eq_two_two_eq_top h5, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg
    apply Subgroup.mem_iSup_of_mem ⟨(g : Perm α).supportFinset, by simp [← sum_cycleType, hg]⟩
    rw [mem_map_kleinFour_ofSubtype] <;> simp [hg, ← sum_cycleType]

@[deprecated (since := "2026-12-21")]
alias iwasawaStructure_four := iwasawaStructureFour

/-- If `α` has at least 5 elements, but not 8,
then the only nontrivial normal subgroup of `alternatingGroup α`
is `⊤`. -/
theorem normal_subgroup_eq_bot_or_eq_top_of_card_ne_eight
    (hα : 5 ≤ Nat.card α) (hα' : Nat.card α ≠ 8)
    {N : Subgroup (alternatingGroup α)} [N.Normal] :
    N = ⊥ ∨ N = ⊤ := by
  rw [or_iff_not_imp_left, ← ne_eq, ← Subgroup.nontrivial_iff_ne_bot]
  intro hN
  have : IsPreprimitive (alternatingGroup α) (Set.powersetCard α 4) := by
    apply Set.powersetCard.isPreprimitive_alternatingGroup (by simp) <;> grind
  rw [eq_top_iff, ← commutator_alternatingGroup_eq_top hα]
  apply (iwasawaStructureFour hα).commutator_le
  exact fixedPoints_ne_univ_of_faithfulSMul (by simp) (by grind)

/- If `α` has at least 5 elements,
then the only nontrivial normal subgroup of `alternatingGroup α`
is `⊤`. -/
theorem normal_subgroup_eq_bot_or_eq_top
    (hα : 5 ≤ Nat.card α)
    {N : Subgroup (alternatingGroup α)} [N.Normal] :
    N = ⊥ ∨ N = ⊤ := by
  by_cases hα' : Nat.card α = 6
  · apply normal_subgroup_eq_bot_or_eq_top_of_card_ne_eight hα (by grind)
  · apply normal_subgroup_eq_bot_or_eq_top_of_card_ne_six hα hα'

/-- When `α` has at least 5 elements, then `alternatingGroup α` is a simple group. -/
theorem isSimpleGroup (hα : 5 ≤ Nat.card α) :
    IsSimpleGroup (alternatingGroup α) where
  exists_pair_ne := by
    rw [← _root_.nontrivial_iff]
    refine nontrivial_of_three_le_card ?_
    simpa using le_trans (by simp) hα
  eq_bot_or_eq_top_of_normal H _ := normal_subgroup_eq_bot_or_eq_top hα

theorem isSolvable (hα : Nat.card α ≤ 4) : Group.IsSolvable (alternatingGroup α) := by
  rcases Nat.le_succ_iff.mp hα with hα | hα
  · have := alternatingGroup.isMulCommutative_of_card_le_three hα
    infer_instance
  · rw [← Group.isSolvable_commutator_iff, ← kleinFour_eq_commutator hα]
    have := (kleinFour_isKleinFour hα).isMulCommutative
    infer_instance

end alternatingGroup

namespace Equiv.Perm

theorem isSolvable {α : Type*} [Finite α] (hα : Nat.card α ≤ 4) :
    Group.IsSolvable (Equiv.Perm α) := by
  classical
  cases nonempty_fintype α
  have : Group.IsSolvable (alternatingGroup α) := alternatingGroup.isSolvable hα
  have : IsMulCommutative (Equiv.Perm α ⧸ alternatingGroup α) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr alternatingGroup.commutator_perm_le
  exact Group.isSolvable_of_subgroup_quotient (alternatingGroup α)

end Equiv.Perm
