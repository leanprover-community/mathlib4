/-
Copyright (c) 2026 Vladimir Ushakov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Ushakov
-/
module

public import Mathlib.RingTheory.Length.AdjacentLemma

/-!
# Maximal ideals associated with adjacent submodules
-/

@[expose] public section

variable (R : Type) [CommRing R]
variable (M : Type) [AddCommGroup M] [Module R M]

/-- The ideal of scalars sending a given element into a submodule. -/
def glueIdeal (P : Submodule R M) (x : M) : Ideal R where
  carrier := {a | a • x ∈ P}
  zero_mem' := by
    simp
  add_mem' := by
    intro a b ha hb
    change (a + b) • x ∈ P
    rw [add_smul]
    exact P.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change (a * b) • x ∈ P
    rw [mul_smul]
    exact P.smul_mem a hb

theorem glueIdeal_isMaximal
    (P Q : Submodule R M)
    (adjacent : CovBy P Q)
    (x : M)
    (x_in_Q : x ∈ Q)
    (x_not_in_P : x ∉ P) :
    (glueIdeal R M P x).IsMaximal := by
  let I := glueIdeal R M P x
  have I_proper : I ≠ ⊤ := by
    intro I_eq_top
    have one_in_I : (1 : R) ∈ I := by
      rw [I_eq_top]
      simp
    change (1 : R) • x ∈ P at one_in_I
    rw [one_smul] at one_in_I
    exact x_not_in_P one_in_I
  apply Ideal.IsMaximal.mk
  refine ⟨I_proper, ?_⟩
  intro J I_lt_J
  let scalarMap : R →ₗ[R] M :=
    {
      toFun := fun a => a • x
      map_add' := by
        intro a b
        exact add_smul a b x
      map_smul' := by
        intro a b
        exact mul_smul a b x
    }
  let T : Submodule R M :=
    P ⊔ Submodule.map scalarMap J
  have P_le_T : P ≤ T :=
    le_sup_left
  have T_le_Q : T ≤ Q := by
    apply sup_le adjacent.lt.le
    intro y hy
    rcases Submodule.mem_map.mp hy with
      ⟨a, ha, rfl⟩
    change a • x ∈ Q
    exact Q.smul_mem a x_in_Q
  have P_ne_T : P ≠ T := by
    intro P_eq_T
    obtain ⟨a, a_in_J, a_not_in_I⟩ :=
      exists_mem_notMem_of_lt I_lt_J
    have ax_in_T : a • x ∈ T := by
      have map_le_T : Submodule.map scalarMap J ≤ T :=
        le_sup_right
      apply map_le_T
      exact Submodule.mem_map.mpr
        ⟨a, a_in_J, rfl⟩
    rw [← P_eq_T] at ax_in_T
    exact a_not_in_I ax_in_T
  have P_lt_T : P < T :=
    lt_of_le_of_ne P_le_T P_ne_T
  have T_eq_Q : T = Q := by
    by_contra T_ne_Q
    exact adjacent.2 P_lt_T
      (lt_of_le_of_ne T_le_Q T_ne_Q)
  have x_in_T : x ∈ T := by
    rw [T_eq_Q]
    exact x_in_Q
  change x ∈ P ⊔ Submodule.map scalarMap J at x_in_T
  obtain ⟨p, p_in_P, y, y_in_map, sum_eq_x⟩ :=
    Submodule.mem_sup.mp x_in_T
  obtain ⟨a, a_in_J, ha⟩ :=
    Submodule.mem_map.mp y_in_map
  change a • x = y at ha
  have remaining_in_I : 1 - a ∈ I := by
    change (1 - a) • x ∈ P
    rw [sub_smul, one_smul, ha]
    have remaining_eq_p : x - y = p := by
      rw [← sum_eq_x]
      abel
    rw [remaining_eq_p]
    exact p_in_P
  have remaining_in_J : 1 - a ∈ J :=
    I_lt_J.le remaining_in_I
  have one_in_J : (1 : R) ∈ J := by
    have h := J.add_mem remaining_in_J a_in_J
    simpa using h
  exact (Ideal.eq_top_iff_one J).mpr one_in_J
