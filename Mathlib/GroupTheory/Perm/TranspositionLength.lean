/-
Copyright (c) 2026 Zhide Duan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhide Duan
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cycle count and Cayley's transposition length formula

This file defines `Equiv.Perm.cycleCount`, the total number of orbits (including fixed points) of a
permutation on a type `α`, and proves Cayley's formula for the minimum length of a transposition
factorization on a finite type:

* `Equiv.Perm.cycleCount_one`: `(1 : Perm α).cycleCount = Nat.card α`.
* `Equiv.Perm.cycleCount_eq_card_iff`: `π.cycleCount = Fintype.card α ↔ π = 1`.
* `Equiv.Perm.cycleCount_swap_mul_le`: `(swap x y * π).cycleCount ≤ π.cycleCount + 1`.
* `Equiv.Perm.cycleCount_swap_mul_of_not_sameCycle`: multiplying by `swap x y` merges two cycles
  when `¬ π.SameCycle x y`.
* `Equiv.Perm.isLeast_length_isSwap_prod`: the minimum length of a transposition factorization of
  `π : Equiv.Perm α` is `Fintype.card α - π.cycleCount`.

## Implementation notes

The swap-effect lemmas use the `ℚ`-vector space of `π`-invariant functions `α → ℚ`, whose dimension
equals `π.cycleCount`, together with an elementary pairing identity describing how
left-multiplication by a swap acts on invariant functions.
-/

@[expose] public section

noncomputable section

open Module Function

namespace Equiv.Perm

variable {α : Type*}

/-- The total number of cycles (including fixed points) of a permutation `π`, defined as the
cardinality of the quotient by `Equiv.Perm.SameCycle`. Returns `0` if there are infinitely many
cycles (following `Nat.card`). -/
def cycleCount (π : Perm α) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid π))

@[simp]
theorem cycleCount_one : (1 : Perm α).cycleCount = Nat.card α := by
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.mk (SameCycle.setoid (1 : Perm α)))
    ⟨fun x y h => ?_, Quotient.mk_surjective⟩)).symm
  exact sameCycle_one.mp (Quotient.exact h)

/-- A permutation on a finite type has `Fintype.card α` cycles if and only if it is the identity. -/
theorem cycleCount_eq_card_iff [Fintype α] (π : Perm α) :
    π.cycleCount = Fintype.card α ↔ π = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, cycleCount_one, Nat.card_eq_fintype_card]⟩
  classical
  have : Fintype (Quotient (SameCycle.setoid π)) := Fintype.ofFinite _
  rw [cycleCount, Nat.card_eq_fintype_card] at h
  have hbij := (Fintype.bijective_iff_surjective_and_card (Quotient.mk (SameCycle.setoid π))).mpr
    ⟨Quotient.mk_surjective, h.symm⟩
  ext x
  exact hbij.1 (Quotient.sound (sameCycle_apply_left.mpr .rfl))

private def fixedSpace (π : Perm α) : Submodule ℚ (α → ℚ) where
  carrier := {c | ∀ v, c (π v) = c v}
  zero_mem' _ := rfl
  add_mem' ha hb v := congrArg₂ (· + ·) (ha v) (hb v)
  smul_mem' r _ ha v := congrArg (r • ·) (ha v)

private def diffMap (x y : α) : (α → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (R := ℚ) (φ := fun _ : α => ℚ) x -
    LinearMap.proj (R := ℚ) (φ := fun _ : α => ℚ) y

private lemma mem_ker_diffMap {x y : α} {c : α → ℚ} :
    c ∈ LinearMap.ker (diffMap x y) ↔ c x = c y := by
  simp [diffMap, sub_eq_zero]

private lemma finrank_fixedSpace [Finite α] (π : Perm α) :
    finrank ℚ (fixedSpace π) = π.cycleCount := by
  classical
  let _ := Fintype.ofFinite α
  let Q := Quotient (SameCycle.setoid π)
  let _ := Fintype.ofFinite Q
  let f : (Q → ℚ) →ₗ[ℚ] fixedSpace π :=
    { toFun := fun a =>
        ⟨a ∘ Quotient.mk _, fun v => congrArg a (Quotient.sound (sameCycle_apply_left.mpr .rfl))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Bijective f := by
    refine ⟨fun a b h => funext fun q => ?_, fun ⟨c, hc⟩ => ?_⟩
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact congrFun (congrArg Subtype.val h) x
    · refine ⟨Quotient.lift c fun u v huv => ?_, rfl⟩
      obtain ⟨n, hn, rfl⟩ := huv.exists_pow_eq'
      clear hn huv
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, hc, ih]
  rw [← (LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_pi, cycleCount,
    Nat.card_eq_fintype_card]

private lemma finrank_le_inf_ker_add_one [Finite α]
    (S : Submodule ℚ (α → ℚ)) (x y : α) :
    finrank ℚ S ≤ finrank ℚ (S ⊓ LinearMap.ker (diffMap x y) : Submodule _ _) + 1 := by
  have _ := Fintype.ofFinite α
  have h := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker (diffMap x y))
  have r := (diffMap x y).finrank_range_add_finrank_ker
  have h₁ : finrank ℚ (LinearMap.range (diffMap x y)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (diffMap x y))
  have h₂ := Submodule.finrank_le (S ⊔ LinearMap.ker (diffMap x y) : Submodule _ _)
  omega

private lemma fixedSpace_swap [DecidableEq α] (x y : α) :
    fixedSpace (swap x y) = LinearMap.ker (diffMap x y) := by
  ext c
  rw [mem_ker_diffMap]
  refine ⟨fun h => by simpa using (h x).symm, fun h v => ?_⟩
  by_cases hx : v = x
  · rw [hx, swap_apply_left, h]
  by_cases hy : v = y
  · rw [hy, swap_apply_right, h]
  rw [swap_apply_of_ne_of_ne hx hy]

private lemma fixedSpace_swap_mul_inf [DecidableEq α] (π : Perm α) (x y : α) :
    fixedSpace (swap x y * π) ⊓ LinearMap.ker (diffMap x y) =
      fixedSpace π ⊓ LinearMap.ker (diffMap x y) := by
  rw [← fixedSpace_swap]
  ext c
  exact ⟨fun ⟨h, g⟩ => ⟨fun v => (g (π v)).symm.trans (h v), g⟩,
    fun ⟨h, g⟩ => ⟨fun v => (g (π v)).trans (h v), g⟩⟩

/-- Multiplying a permutation by a swap increases the cycle count by at most `1`. -/
theorem cycleCount_swap_mul_le [Finite α] [DecidableEq α] (π : Perm α) (x y : α) :
    (swap x y * π).cycleCount ≤ π.cycleCount + 1 := by
  rw [← finrank_fixedSpace, ← finrank_fixedSpace]
  refine (finrank_le_inf_ker_add_one _ x y).trans ?_
  rw [fixedSpace_swap_mul_inf]
  exact Nat.add_le_add_right (Submodule.finrank_mono inf_le_left) 1

private lemma cycleCount_swap_mul_of_sep [Finite α] [DecidableEq α] {π : Perm α} {x y : α}
    {a : α → ℚ} (ha : a ∈ fixedSpace π) (hxy : a x ≠ a y) :
    (swap x y * π).cycleCount + 1 = π.cycleCount := by
  let _ := Fintype.ofFinite α
  have hle : fixedSpace (swap x y * π) ≤ LinearMap.ker (diffMap x y) := fun b hb => by
    have hne : x ≠ y := fun e => hxy (congrArg a e)
    have hsum : ∑ v, a v * b (swap x y v) = ∑ v, a v * b v := by
      rw [← Equiv.sum_comp π (fun v => a v * b (swap x y v))]
      exact Finset.sum_congr rfl fun v _ => congrArg₂ (· * ·) (ha v) (hb v)
    have hterm (v : α) : a v * b (swap x y v) - a v * b v =
        (if v = x then a x * (b y - b x) else 0) + (if v = y then a y * (b x - b y) else 0) := by
      by_cases hx : v = x
      · simp [hx, hne, mul_sub]
      by_cases hy : v = y
      · simp [hy, hne.symm, mul_sub]
      simp [swap_apply_of_ne_of_ne hx hy, hx, hy]
    rw [mem_ker_diffMap]
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hxy.symm))
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hsum
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    rw [← hsum]
    ring
  have heq : fixedSpace (swap x y * π) = fixedSpace π ⊓ LinearMap.ker (diffMap x y) :=
    (inf_eq_left.mpr hle).symm.trans (fixedSpace_swap_mul_inf π x y)
  rw [← finrank_fixedSpace, ← finrank_fixedSpace, heq]
  exact le_antisymm (Submodule.finrank_lt_finrank_of_lt <|
    lt_of_le_not_ge inf_le_left fun h => hxy (mem_ker_diffMap.mp (h ha).2))
    (finrank_le_inf_ker_add_one _ x y)

/-- Multiplying by `swap x y` merges two cycles when `x` and `y` lie in distinct cycles of `π`. -/
theorem cycleCount_swap_mul_of_not_sameCycle [Finite α] [DecidableEq α] {π : Perm α} {x y : α}
    (h : ¬ π.SameCycle x y) :
    (swap x y * π).cycleCount + 1 = π.cycleCount := by
  classical
  exact cycleCount_swap_mul_of_sep (a := fun v => if π.SameCycle x v then 1 else 0)
    (fun v => by simp [sameCycle_apply_right]) (by simp [SameCycle.rfl, h])

/-- Multiplying `π` by `swap x (π x)` splits off `x` as a fixed point when `π x ≠ x`. -/
theorem cycleCount_swap_apply_mul [Finite α] [DecidableEq α] {π : Perm α} {x : α}
    (hx : π x ≠ x) :
    (swap x (π x) * π).cycleCount = π.cycleCount + 1 := by
  have hfix : (swap x (π x) * π) x = x := by simp
  have hsep : ¬ (swap x (π x) * π).SameCycle x (π x) :=
    fun h => hx (h.eq_of_left hfix).symm
  have h := cycleCount_swap_mul_of_not_sameCycle hsep
  rw [swap_mul_self_mul] at h
  exact h.symm

private lemma exists_isSwap_prod [Fintype α] [DecidableEq α] (π : Perm α) :
    ∃ w : List (Perm α), (∀ g ∈ w, g.IsSwap) ∧ w.prod = π ∧
      w.length + π.cycleCount = Fintype.card α := by
  by_cases hp : π = 1
  · exact ⟨[], by simp, hp.symm, by rw [(cycleCount_eq_card_iff _).mpr hp]; simp⟩
  obtain ⟨x, hx⟩ : ∃ x, π x ≠ x := by
    by_contra! h
    exact hp (Perm.ext h)
  obtain ⟨w, hw, hp', hl⟩ := exists_isSwap_prod (swap x (π x) * π)
  refine ⟨swap x (π x) :: w, List.forall_mem_cons.mpr ⟨⟨x, π x, hx.symm, rfl⟩, hw⟩,
    by rw [List.prod_cons, hp', swap_mul_self_mul], ?_⟩
  rw [cycleCount_swap_apply_mul hx] at hl
  rw [List.length_cons]
  omega
termination_by π.supportFinset.card
decreasing_by exact card_supportFinset_swap_mul hx

/-- **Cayley's formula**: the minimum number of transpositions whose product equals `π` is
`Fintype.card α - π.cycleCount`. -/
theorem isLeast_length_isSwap_prod [Fintype α] [DecidableEq α] (π : Perm α) :
    IsLeast {l | ∃ w : List (Perm α), (∀ g ∈ w, g.IsSwap) ∧ w.prod = π ∧ w.length = l}
      (Fintype.card α - π.cycleCount) := by
  refine ⟨let ⟨w, hw, hp, hl⟩ := exists_isSwap_prod π; ⟨w, hw, hp, by omega⟩, ?_⟩
  rintro l ⟨w, hw, rfl, rfl⟩
  have hle : Fintype.card α ≤ w.prod.cycleCount + w.length := by
    induction w with
    | nil =>
      rw [List.prod_nil, (cycleCount_eq_card_iff 1).mpr rfl]
      simp
    | cons g w ih =>
      obtain ⟨x, y, _, rfl⟩ := hw g List.mem_cons_self
      have := ih fun p hp => hw p (List.mem_cons_of_mem _ hp)
      have := cycleCount_swap_mul_le (swap x y * w.prod) x y
      rw [swap_mul_self_mul] at this
      rw [List.prod_cons, List.length_cons]
      omega
  omega

end Equiv.Perm
