/-
Copyright (c) 2018 Chris Hughes (c) 2026 Kry10. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Aaron Anderson, Yakov Pechersky, Wrenna Robson
-/
module

public import Mathlib.GroupTheory.Perm.Disjoint
public import Mathlib.GroupTheory.Perm.Support.Basic

import Mathlib.Data.Set.Disjoint

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Disjoint permutations and the support

## Main theorems

`disjoint_iff_disjoint_support`: two permutations are disjoint just when their supports are
disjoint sets.

-/

public section

namespace Equiv.Perm

variable {α : Type*}

section Disjoint

variable {f g h : Perm α}

theorem disjoint_iff_disjoint_support : f.Disjoint g ↔ Disjoint f.support g.support := by
  simp only [disjoint_def, Set.disjoint_iff_inter_eq_empty, Set.ext_iff,
    Set.mem_inter_iff, mem_support_iff, Set.mem_empty_iff_false, iff_false, not_and_or, not_not]

theorem _root_.Disjoint.disjoint_perm (h : Disjoint f.support g.support) : f.Disjoint g :=
  disjoint_iff_disjoint_support.mpr h

theorem Disjoint.disjoint_support (h : f.Disjoint g) : Disjoint f.support g.support :=
  disjoint_iff_disjoint_support.mp h

theorem Disjoint.mono {x y : Perm α} (hf : x.support ⊆ f.support) (hg : y.support ⊆ g.support)
    (h : f.Disjoint g) : x.Disjoint y := (h.disjoint_support.mono hf hg).disjoint_perm

theorem Disjoint.mem_left_imp (h : f.Disjoint g) {x : α}
    (hx : x ∈ f.support) : x ∉ g.support := Set.disjoint_left.mp h.disjoint_support hx

@[deprecated (since := "2026-11-17")] alias Disjoint.mem_imp := Disjoint.mem_left_imp

theorem Disjoint.mem_right_imp (h : f.Disjoint g) {x : α}
    (hx : x ∈ g.support) : x ∉ f.support := Set.disjoint_right.mp h.disjoint_support hx

theorem Disjoint.support_mul (h : f.Disjoint g) :
    (f * g).support = f.support ∪ g.support := by
  refine le_antisymm (support_mul_subset _ _) fun a => ?_
  rw [Set.mem_union, mem_support_iff, mem_support_iff, mem_support_iff, mul_apply, ← not_and_or,
    not_imp_not]
  exact (h.fixed a).elim
    (fun hf h => ⟨hf, f.apply_eq_iff_eq.mp (h.trans hf.symm)⟩)
    fun hg h => ⟨(f.congr_arg hg.symm).trans h, hg⟩

end Disjoint

section Support

variable {f : Perm α}

theorem support_prod_of_pairwise_disjoint (l : List (Perm α)) (h : l.Pairwise Perm.Disjoint) :
    l.prod.support = (l.map support).foldr (· ∪ ·) ⊥ := by
  induction h with | nil => simp | cons ha => simp_all [(disjoint_prod_right _ ha).support_mul]

theorem eq_on_support_mem_disjoint {l : List (Perm α)} (h : f ∈ l)
    (hl : l.Pairwise Perm.Disjoint) : ∀ x ∈ f.support, f x = l.prod x := by
  induction hl with
  | nil => simp at h
  | cons ha hl IH =>
    intro x hx
    rcases List.eq_or_mem_of_mem_cons h with (rfl | h)
    · rw [List.prod_cons, mul_apply,
        (disjoint_prod_right _ ha).apply_right_eq_of_apply_left_ne (apply_ne_of_mem_support hx)]
    · rw [List.prod_cons, mul_apply, ← IH h _ hx, eq_comm, ← notMem_support_iff]
      exact (ha _ h).symm.mem_left_imp <| by simpa using hx

theorem support_subset_prod_of_mem {l : List (Perm α)} (h : f ∈ l)
    (hl : l.Pairwise Perm.Disjoint) : f.support ⊆ l.prod.support := fun x hx => by
  rwa [mem_support_iff, ← eq_on_support_mem_disjoint h hl _ hx, ← mem_support_iff]

end Support

end Equiv.Perm
