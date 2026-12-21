/-
Copyright (c) 2021 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.RingTheory.Polynomial.Selmer

/-!
# Construction of an algebraic number that is not solvable by radicals

The main ingredients are:
* `solvableByRad.isSolvable'` in `Mathlib/FieldTheory/AbelRuffini.lean` :
  an irreducible polynomial with an `IsSolvableByRad` root has solvable Galois group
* `Polynomial.X_pow_sub_X_sub_one_irreducible_rat` and `Polynomial.X_pow_sub_X_sub_one_gal` in
  `RingTheory/Polynomial/Selmer.lean`: `X ^ 5 - X - 1` is irreducible and has full Galois group
* `Equiv.Perm.not_solvable` in `Mathlib/GroupTheory/Solvable.lean` : the symmetric group is not
  solvable.

-/

@[expose] public section

namespace AbelRuffini

open IsAlgClosed Polynomial Polynomial.Gal

attribute [local instance] splits_ℚ_ℂ

/-- A quintic polynomial that we will show is not solvable by radicals -/
noncomputable def quintic : ℚ[X] := X ^ 5 - X - 1

theorem degree_quintic : quintic.degree = 5 := by
  rw [quintic]
  compute_degree!

theorem irreducible_quintic : Irreducible quintic :=
  X_pow_sub_X_sub_one_irreducible_rat (by norm_num)

theorem gal_quintic : Function.Bijective (galActionHom quintic ℂ) :=
  X_pow_sub_X_sub_one_gal

theorem not_solvable_by_rad (x : ℂ) (hx : aeval x quintic = 0) : x ∉ solvableByRad ℚ ℂ := by
  refine mt (fun h ↦ isSolvable_gal_of_irreducible h irreducible_quintic hx)
    fun h ↦ Equiv.Perm.not_isSolvable (rootSet quintic ℂ) ?_
      (Group.isSolvable_of_surjective gal_quintic.2)
  rw [Cardinal.mk_fintype, card_rootSet_eq_natDegree irreducible_quintic.separable (splits _),
    natDegree_eq_of_degree_eq_some degree_quintic, Nat.ofNat_le_cast]

/-- **Abel-Ruffini Theorem** -/
theorem exists_not_solvable_by_rad : ∃ x : ℂ, IsAlgebraic ℚ x ∧ x ∉ solvableByRad ℚ ℂ := by
  have h : quintic.degree > 0 := by rw [degree_quintic]; norm_num
  obtain ⟨x, hx⟩ := Splits.exists_eval_eq_zero (splits (quintic.map (algebraMap ℚ ℂ)))
    (by rw [degree_map]; exact h.ne')
  rw [eval_map_algebraMap] at hx
  refine ⟨x, ⟨quintic, ne_zero_of_degree_gt h, hx⟩, not_solvable_by_rad x hx⟩

end AbelRuffini
