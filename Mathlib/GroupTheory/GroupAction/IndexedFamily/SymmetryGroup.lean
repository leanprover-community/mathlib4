/-
Copyright (c) 2026 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise

import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Symmetry groups

This file defines symmetry groups of indexed families acted on by a group.

## Main definitions

* `symmetryGroup`: The group of symmetries preserving an indexed family up to permutation of the
  indices.

## References

* {cite "GrunbaumShephard1987"}[B. Grünbaum, G. C. Shephard, _Tilings and Patterns_]
-/


public section

namespace IndexedFamily

open Function
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

variable {ι ι' E : Type*}
variable [EquivLike E ι' ι]

/-- The action of both a group element and a permutation of the index type on an indexed family,
used in defining the symmetry group. -/
scoped instance : MulAction (G × Equiv.Perm ι) (ι → X) where
  smul g t := (g.fst • t) ∘ g.snd.symm
  one_smul _ := funext <| fun _ ↦ one_smul _ _
  mul_smul g h t := funext <| fun i ↦ by
    change (g.1 * h.1) • t ((g.2 * h.2)⁻¹ i) = g.1 • h.1 • t (h.2⁻¹ (g.2⁻¹ i))
    simp [mul_smul]

lemma prodMk_smul_def (g : G) (f : Equiv.Perm ι) (t : ι → X) :
    (g, f) • t = (g • t) ∘ f.symm :=
  rfl

lemma prodMk_smul_apply (g : G) (f : Equiv.Perm ι) (t : ι → X) (i : ι) :
    ((g, f) • t) i = g • t (f.symm i) :=
  rfl

@[simp] lemma prodMk_one_smul (g : G) (t : ι → X) : (g, (1 : Equiv.Perm ι)) • t = g • t :=
  rfl

@[simp] lemma prodMk_refl_smul (g : G) (t : ι → X) :
    (g, (Equiv.refl ι : Equiv.Perm ι)) • t = g • t :=
  rfl

variable (G) in
/-- The symmetry group of an indexed family is the subgroup of `G` that preserves the members of the
family up to permutation of the indices. -/
def symmetryGroup (t : ι → X) : Subgroup G :=
  (MulAction.stabilizer (G × Equiv.Perm ι) t).map (MonoidHom.fst _ _)

lemma mem_symmetryGroup_iff_exists {t : ι → X} {g : G} :
    g ∈ symmetryGroup G t ↔ ∃ f : Equiv.Perm ι, (g • t) ∘ f = t := by
  simp_rw [symmetryGroup, Subgroup.mem_map, MulAction.mem_stabilizer_iff]
  change (∃ x : G × Equiv.Perm ι, _ ∧ x.1 = g) ↔ _
  refine ⟨fun ⟨⟨g', f⟩, ⟨h, hg⟩⟩ ↦ ⟨f.symm, ?_⟩, fun ⟨f, h⟩ ↦ ⟨(g, f.symm), h, rfl⟩⟩
  dsimp only at hg
  subst hg
  exact h

lemma exists_smul_eq_of_mem_symmetryGroup {t : ι → X} {g : G} (i : ι)
    (hg : g ∈ symmetryGroup G t) : ∃ j, g • (t i) = t j := by
  rw [mem_symmetryGroup_iff_exists] at hg
  rcases hg with ⟨f, h⟩
  refine ⟨f.symm i, ?_⟩
  nth_rewrite 2 [← h]
  simp

lemma exists_smul_eq_of_mem_symmetryGroup' {t : ι → X} {g : G} (i : ι)
    (hg : g ∈ symmetryGroup G t) : ∃ j, g • (t j) = t i := by
  rcases exists_smul_eq_of_mem_symmetryGroup i (inv_mem hg) with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  simp [← hj]

lemma smul_mem_range_of_mem_symmetryGroup_of_mem_range {t : ι → X} {g : G} {x : X}
    (hg : g ∈ symmetryGroup G t) (hx : x ∈ Set.range t) : g • x ∈ Set.range t := by
  rcases hx with ⟨i, rfl⟩
  rcases exists_smul_eq_of_mem_symmetryGroup i hg with ⟨j, hj⟩
  simp_rw [Set.mem_range]
  exact ⟨j, hj.symm⟩

lemma exists_smul_eq_of_mem_symmetryGroup_of_mem_range {t : ι → X} {g : G} {x : X}
    (hg : g ∈ symmetryGroup G t) (hx : x ∈ Set.range t) : ∃ x' ∈ Set.range t, g • x' = x := by
  rcases hx with ⟨i, rfl⟩
  rcases exists_smul_eq_of_mem_symmetryGroup' i hg with ⟨j, hj⟩
  exact ⟨t j, Set.mem_range_self _, hj⟩

variable (G) in
@[simp] lemma symmetryGroup_of_isEmpty [IsEmpty ι] (t : ι → X) : symmetryGroup G t = ⊤ := by
  ext g
  rw [mem_symmetryGroup_iff_exists]
  simp only [Subgroup.mem_top, iff_true]
  exact ⟨Equiv.refl _, Subsingleton.elim _ _⟩

variable (G) in
@[simp] lemma symmetryGroup_comp_equiv (t : ι → X) (e : E) :
    symmetryGroup G (t ∘ e) = symmetryGroup G t := by
  ext g
  simp_rw [mem_symmetryGroup_iff_exists]
  refine ⟨fun ⟨e', he'⟩ ↦ ?_, fun ⟨e', he'⟩ ↦ ?_⟩
  · refine ⟨((EquivLike.toEquiv e).symm.trans e').trans (EquivLike.toEquiv e), ?_⟩
    ext i
    simpa using congr($he' ((EquivLike.toEquiv e).symm i))
  · refine ⟨((EquivLike.toEquiv e).trans e').trans (EquivLike.toEquiv e).symm, ?_⟩
    ext i
    simpa using congr(($he' ∘ e) i)

variable (G) in
@[simp] lemma symmetryGroup_comp_of_bijective (t : ι → X) {f : ι' → ι} (h : Bijective f) :
    symmetryGroup G (t.comp f) = symmetryGroup G t :=
  symmetryGroup_comp_equiv G t <| Equiv.ofBijective f h

lemma symmetryGroup_smul (t : ι → X) (g : G) :
    symmetryGroup G (g • t) = (ConjAct.toConjAct g) • symmetryGroup G t := by
  simp_rw [← prodMk_one_smul, symmetryGroup, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  ext h
  simp only [Subgroup.mem_map, MulAction.mem_stabilizer_iff, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, Prod.inv_mk, inv_one, Prod.exists, Prod.mk_mul_mk, one_mul, mul_one,
    MonoidHom.coe_fst, Prod.mk.injEq, exists_eq_right_right, exists_and_right, exists_eq_right,
    Subgroup.mem_smul_pointwise_iff_exists, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
  rw [exists_comm]
  convert Iff.rfl
  rw [exists_and_right]

lemma mem_symmetryGroup_smul_iff {t : ι → X} (g : G) {g' : G} :
    g * g' * g⁻¹ ∈ symmetryGroup G (g • t) ↔ g' ∈ symmetryGroup G t := by
  simp [symmetryGroup_smul, Subgroup.mem_smul_pointwise_iff_exists, ConjAct.smul_def]

lemma mem_symmetryGroup_smul_iff' {t : ι → X} {g g' : G} :
    g' ∈ symmetryGroup G (g • t) ↔ g⁻¹ * g' * g ∈ symmetryGroup G t := by
  convert mem_symmetryGroup_smul_iff g
  simp [mul_assoc]

variable (G) in
lemma symmetryGroup_le_stabilizer_range (t : ι → X) :
    symmetryGroup G t ≤ MulAction.stabilizer G (Set.range t) := by
  simp_rw [IsMemLE.le_iff_mem_imp_mem, mem_symmetryGroup_iff_exists, MulAction.mem_stabilizer_iff]
  rintro g ⟨f, hf⟩
  nth_rewrite 2 [← hf]
  simp [Set.smul_set_range, Pi.smul_def]

variable (G) in
lemma symmetryGroup_eq_stabilizer_range_of_injective (t : ι → X) (h : Injective t) :
    symmetryGroup G t = MulAction.stabilizer G (Set.range t) := by
  refine le_antisymm (symmetryGroup_le_stabilizer_range G t) ?_
  simp_rw [IsMemLE.le_iff_mem_imp_mem, mem_symmetryGroup_iff_exists, MulAction.mem_stabilizer_iff]
  intro g hg
  rw [Set.smul_set_range] at hg
  exact ⟨Equiv.ofInjectiveRange t (g • t) h ((MulAction.injective _).comp h) hg.symm, by simp⟩

end IndexedFamily
