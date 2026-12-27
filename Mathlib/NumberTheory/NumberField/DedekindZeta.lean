/-
Copyright (c) 2025 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics

import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# The Dedekind zeta function of a number field

In this file, we define and prove results about the Dedekind zeta function of a number field.

## Main definitions and results

* `NumberField.dedekindZeta`: the Dedekind zeta function, defined as a Dirichlet series.
  It has a junk value of `0` outside the half-plane of convergence `1 < re s`.
* `NumberField.dedekindZetaResidue`: the value of the residue at `s = 1` of the Dedekind
  zeta function.
* `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`: *Dirichlet class number formula*
  computation of the residue of the Dedekind zeta function at `s = 1`, see Chap. 7 of
  {cite "marcus1977number"}[D. Marcus, _Number Fields_]

## TODO

Generalize the construction of the Dedekind zeta function.

## References

* {cite "marcus1977number"}[D. Marcus, _Number Fields_]
-/

@[expose] public section

variable (K : Type*) [Field K] [NumberField K]

noncomputable section

open Filter Ideal NumberField.InfinitePlace NumberField.Units nonZeroDivisors

open scoped Topology

namespace NumberField

open scoped Real

/--
The Dedekind zeta function of a number field, defined as the Dirichlet series whose `n`-th
coefficient is the number of integral ideals of norm `n`. Its half-plane of convergence is
`1 < re s`. For `re s ≤ 1`, `dedekindZeta K s` has a junk value of `0`.

TODO: Replace this definition with the meromorphic continuation of the Dedekind zeta function.
-/
def dedekindZeta (s : ℂ) :=
  LSeries (fun n ↦ Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s

/--
The value of the residue at `s = 1` of the Dedekind zeta function, see
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`.
-/
def dedekindZetaResidue : ℝ :=
  (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K * classNumber K) /
    (torsionOrder K * Real.sqrt |discr K|)

@[deprecated (since := "2026-12-21")]
alias dedekindZeta_residue := dedekindZetaResidue

theorem dedekindZetaResidue_def :
    dedekindZetaResidue K =
      (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K * classNumber K) /
      (torsionOrder K * Real.sqrt |discr K|) := rfl

@[deprecated (since := "2026-12-21")]
alias dedekindZeta_residue_def := dedekindZetaResidue_def

theorem dedekindZetaResidue_pos : 0 < dedekindZetaResidue K := by
  refine div_pos ?_ ?_
  · exact mul_pos (mul_pos (by positivity) (regulator_pos K)) (Nat.cast_pos.mpr (classNumber_pos K))
  · exact mul_pos (Nat.cast_pos.mpr (torsionOrder_pos K)) <|
      Real.sqrt_pos_of_pos <| abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))

@[deprecated (since := "2026-12-21")]
alias dedekindZeta_residue_pos := dedekindZetaResidue_pos

theorem dedekindZetaResidue_ne_zero : dedekindZetaResidue K ≠ 0 :=
  (dedekindZetaResidue_pos K).ne'

@[deprecated (since := "2026-12-21")]
alias dedekindZeta_residue_ne_zero := dedekindZetaResidue_ne_zero

/--
*Dirichlet class number formula*
-/
theorem tendsto_sub_one_mul_dedekindZeta_nhdsGT :
    Tendsto (fun s : ℝ ↦ (s - 1) * dedekindZeta K s) (𝓝[>] 1) (𝓝 (dedekindZetaResidue K)) := by
  refine LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg _ ?_
    (fun _ ↦ Nat.cast_nonneg _)
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp,
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

end NumberField
