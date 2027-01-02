/-
Copyright (c) 2026 Boris Batenin, Andrei Preece. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Batenin, Andrei Preece
-/
module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.TensorProduct.SymmetricMap

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Polarization of multilinear maps

The *polarization identity* recovers the values of a symmetric multilinear map from its values on
the diagonal. For a multilinear map `f` in the variables `ι` and a family `v : ι → M` it reads
`∑ σ : Perm ι, f (v ∘ σ) = ∑ s : Finset ι, (-1) ^ #sᶜ • f (fun _ ↦ ∑ i ∈ s, v i)`,
and for symmetric `f` the left-hand side is `(Fintype.card ι)! • f v`.

## Main statements

* `MultilinearMap.sum_perm_apply_comp`: the polarization identity for multilinear maps.
* `SymmetricMap.factorial_smul_apply`: the polarization identity for symmetric multilinear maps.
* `SymmetricMap.ext_diagonal`: a symmetric multilinear map with values in a torsion-free group is
  determined by its values on the diagonal.

## Tags

polarization, symmetric multilinear map
-/

public section

open Equiv Finset Function
open scoped Nat

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
  [Fintype ι] [DecidableEq ι]

/-- The alternating sum over all sets containing the range of `r` detects surjectivity of `r`. -/
private lemma sum_neg_one_pow_card_compl (r : ι → ι) :
    ∑ s : Finset ι with ∀ i, r i ∈ s, (-1 : ℤ) ^ #sᶜ = if Surjective r then 1 else 0 := by
  have h : ∑ s : Finset ι with ∀ i, r i ∈ s, (-1 : ℤ) ^ #sᶜ =
      ∑ t ∈ (univ.image r)ᶜ.powerset, (-1 : ℤ) ^ #t := by
    refine sum_nbij' compl compl ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual [subset_compl_comm (t := univ.image r), image_subset_iff]
  rw [h, sum_powerset_neg_one_pow_card]
  congr 1
  simp [eq_univ_iff_forall, Surjective]

namespace MultilinearMap

/-- **Polarization identity** for multilinear maps: the sum of the values of `f` over all
permutations of the arguments is an alternating sum of values of `f` on the diagonal. -/
theorem sum_perm_apply_comp (f : (ι → M) →ₘₗ[R] N) (v : ι → M) :
    ∑ σ : Perm ι, f (v ∘ σ) =
      ∑ s : Finset ι, (-1 : ℤ) ^ #sᶜ • f fun _ ↦ ∑ i ∈ s, v i := by
  have expand (s : Finset ι) :
      (f fun _ ↦ ∑ i ∈ s, v i) = ∑ r : ι → ι, if ∀ i, r i ∈ s then f (v ∘ r) else 0 := by
    rw [f.map_sum_finset (fun _ ↦ v) fun _ ↦ s, ← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ ↦ rfl
  calc ∑ σ : Perm ι, f (v ∘ σ)
      = ∑ r : ι → ι with Surjective r, f (v ∘ r) :=
        sum_bij (fun σ _ ↦ σ) (by simp [Equiv.surjective]) (by simp)
          (fun r hr ↦ ⟨ofBijective r (Finite.surjective_iff_bijective.1 (by simpa using hr)),
            by simp⟩) (by simp)
    _ = ∑ r : ι → ι, (∑ s : Finset ι with ∀ i, r i ∈ s, (-1 : ℤ) ^ #sᶜ) • f (v ∘ r) := by
        simp_rw [sum_neg_one_pow_card_compl, ite_smul, one_smul, zero_smul, sum_filter]
    _ = ∑ s : Finset ι, (-1 : ℤ) ^ #sᶜ • f fun _ ↦ ∑ i ∈ s, v i := by
        simp_rw [expand, smul_sum, sum_smul, sum_filter, smul_ite, smul_zero]
        exact sum_comm

end MultilinearMap

namespace SymmetricMap

/-- **Polarization identity** for symmetric multilinear maps: up to the factor
`(Fintype.card ι)!`, the value of `f` at `v` is an alternating sum of values of `f` on the
diagonal. -/
theorem factorial_smul_apply (f : M [Σ^ι]→ₗ[R] N) (v : ι → M) :
    (Fintype.card ι)! • f v = ∑ s : Finset ι, (-1 : ℤ) ^ #sᶜ • f fun _ ↦ ∑ i ∈ s, v i := by
  have h := f.toMultilinearMap.sum_perm_apply_comp v
  simpa [comp_def, Fintype.card_perm] using h

omit [DecidableEq ι] in
/-- Two symmetric multilinear maps that agree on the diagonal are equal, provided that
multiplication by `(Fintype.card ι)!` is injective on the codomain. -/
theorem ext_diagonal_of_isSMulRegular (hN : IsSMulRegular N (Fintype.card ι)!)
    {f g : M [Σ^ι]→ₗ[R] N} (h : ∀ m, (f fun _ ↦ m) = g fun _ ↦ m) : f = g := by
  classical
  ext v
  apply hN
  simp only [factorial_smul_apply, h]

omit [Fintype ι] [DecidableEq ι] in
/-- A symmetric multilinear map with values in a torsion-free group is determined by its values on
the diagonal. -/
theorem ext_diagonal [Finite ι] [HasUniqueDiv N] {f g : M [Σ^ι]→ₗ[R] N}
    (h : ∀ m, (f fun _ ↦ m) = g fun _ ↦ m) : f = g :=
  have := Fintype.ofFinite ι
  ext_diagonal_of_isSMulRegular (nsmul_right_injective (Nat.factorial_ne_zero _)) h

end SymmetricMap
