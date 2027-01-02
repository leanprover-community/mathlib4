/-
Copyright (c) 2026 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suzuka Yu, Oliver Nash
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetrizable

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Z-matrices

A matrix whose off-diagonal entries are all non-positive is known as a Z-matrix. Cartan matrices
are examples of Z-matrices.

## Main results

* `Matrix.lt_two_mul_of_mul_diagonal_posDef_of_for_le_of_hasEigen`: a spectral bound result for
  Z-matrices satisfying a positive-definiteness condition.
-/

namespace Matrix

variable {ι R : Type*} [Fintype ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {A : Matrix ι ι R}

section

variable (hA : ∀ i j, i ≠ j → A i j ≤ 0)
include hA

public lemma mul_mulVec_le {v : ι → R} (hv : ∀ i, v i ≤ 0) (i : ι) :
    v i * (A *ᵥ v) i ≤ A i i * v i ^ 2 := by
  classical
  rw [mulVec, dotProduct, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine (add_le_of_nonpos_right (Finset.sum_nonpos fun k hk ↦ ?_)).trans_eq (by ring)
  nlinarith [hA i k (Finset.ne_of_mem_erase hk).symm, mul_nonneg_of_nonpos_of_nonpos (hv i) (hv k)]

public lemma dotProduct_mulVec_le {v : ι → R} (hv : ∀ i, v i ≤ 0) :
    v ⬝ᵥ A *ᵥ v ≤ ∑ i, A i i * v i ^ 2 :=
  Finset.sum_le_sum fun i _ ↦ mul_mulVec_le hA hv i

omit [Fintype ι] in
public lemma sum_le_apply_of_mem {s : Finset ι} {k l : ι} (hk : k ∉ s) (hl : l ∈ s) :
    ∑ j ∈ s, A k j ≤ A k l := by
  simpa using Finset.sum_le_sum_of_subset_of_nonpos (Finset.singleton_subset_iff.mpr hl)
    fun j hj _ ↦ hA k j (ne_of_mem_of_not_mem hj hk).symm

open Finset in
public lemma posDef_diagonal_mul_of_mulVec_pos [DecidableEq ι] [Star R] [StarRing R] [TrivialStar R]
    {d u : ι → R} (hd : ∀ i, 0 < d i) (hsymm : (diagonal d * A).IsSymm) (hu : ∀ i, 0 < u i)
    (hAu : ∀ i, 0 < (A *ᵥ u) i) :
    (diagonal d * A).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr hsymm, fun x hx ↦ ?_⟩
  let y i := (∏ k ∈ univ.erase i, u k) * x i
  suffices 0 < (u * y) ⬝ᵥ (diagonal d * A) *ᵥ (u * y) by
    have hy : u * y = (∏ k, u k) • x := funext fun _ ↦ by simp [y, ← mul_assoc, mul_prod_erase]
    simpa [hy, dotProduct_smul, mulVec_smul, mul_pos_iff_of_pos_left (prod_pos fun k _ ↦ hu k)]
  let C i j := d i * A i j * u i * u j
  have : ∑ i, ∑ j, C i j * y j ^ 2 = ∑ i, ∑ j, C i j * y i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by grind [hsymm.apply i j, diagonal_mul]
  have : 2 * (u * y) ⬝ᵥ (diagonal d * A) *ᵥ (u * y) = ∑ i, ∑ j, C i j * y i ^ 2 +
      ∑ i, ∑ j, C i j * y j ^ 2 - ∑ i, ∑ j, C i j * (y i - y j) ^ 2 := by
    simpa [mulVec, dotProduct, mul_sum, ← sum_add_distrib, ← sum_sub_distrib] using sum_congr rfl
      fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have : ∑ i, ∑ j, C i j * (y i - y j) ^ 2 ≤ 0 := by
    refine sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ ?_
    by_cases h : i = j
    · simp [h]
    · linarith [mul_nonpos_of_nonpos_of_nonneg (hA i j h) <|
        mul_nonneg (mul_pos (hd i) (mul_pos (hu i) (hu j))).le (sq_nonneg (y i - y j))]
  have : 0 < ∑ i, ∑ j, C i j * y i ^ 2 := by
    have hr j : ∑ k, C j k * y j ^ 2 = d j * u j * (A *ᵥ u) j * y j ^ 2 := by
      simpa [C, mulVec, dotProduct, mul_sum, sum_mul] using sum_congr rfl fun _ _ ↦ by ring
    have hr' j : 0 < d j * u j * (A *ᵥ u) j := mul_pos (mul_pos (hd j) (hu j)) (hAu j)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have : y i ≠ 0 := mul_ne_zero (prod_pos fun k _ ↦ hu k).ne' hi
    simpa only [hr] using sum_pos' (fun j _ ↦ mul_nonneg (hr' j).le (sq_nonneg _))
      ⟨i, mem_univ i, mul_pos (hr' i) <| by positivity⟩
  linarith

public lemma exists_posDef_diagonal_mul_of_isPosSymmetrizable [DecidableEq ι] [Star R] [StarRing R]
    [TrivialStar R] {u : ι → R} (h : A.IsPosSymmetrizable) (hu : ∀ i, 0 < u i)
    (hAu : ∀ i, 0 < (A *ᵥ u) i) :
    ∃ d, (∀ i, 0 < d i) ∧ (diagonal d * A).PosDef := by
  obtain ⟨d, hd, hsymm⟩ := isPosSymmetrizable_iff.mp h
  exact ⟨d, hd, posDef_diagonal_mul_of_mulVec_pos hA hd hsymm hu hAu⟩

end

open Module.End

variable [DecidableEq ι] [Star R] [TrivialStar R] (d : ι → R)
  (hA : (diagonal d * A).PosDef) (hD : ∀ i, 0 < d i)

include hA hD

public lemma diag_pos_of_mul_diagonal_posDef (i : ι) :
    0 < A i i := by
  rw [← mul_pos_iff_of_pos_left (hD i)]
  simpa using hA.2 (x := Finsupp.single i 1) (by simp)

/--
A spectral bound result for Z-matrices satisfying a positive-definiteness condition.

It is important because it applies to Cartan matrices, and shows that all (real) eigenvalues must
be strictly less than 4 (a fact which is necessary in the proof of
`RootPairing.GeckConstruction.instIsIrreducible`).
-/
public lemma lt_two_mul_of_mul_diagonal_posDef_of_for_le_of_hasEigen [StarRing R]
    (μ ρ : R) (hμ : ∀ i j, A i j ≤ if i = j then μ else 0) (hρ : HasEigenvalue A.mulVecLin ρ) :
    ρ < 2 * μ := by
  by_contra! contra
  set N := μ • 1 - A with N_def
  have hN (i j : ι) : 0 ≤ N i j := by specialize hμ i j; aesop
  obtain ⟨v, hv, hv₀⟩ : ∃ v, N *ᵥ v = (μ - ρ) • v ∧ v ≠ 0 := by
    replace hρ : HasEigenvalue N.mulVecLin (μ - ρ) := by simpa [N_def, hasEigenvalue_sub'_iff]
    simpa [hasEigenvector_iff, mulVec_transpose] using hρ.exists_hasEigenvector
  set q := |v| ⬝ᵥ (diagonal d * N) *ᵥ |v| with q_def
  set Q := μ * ∑ i, d i * |v i| ^ 2 with Q_def
  have hq₀ : q < Q := by
    replace hv₀ : |v| ≠ 0 := by simpa
    have h₁ : 0 < ∑ j, ∑ i, |v i| * (d i * A i j) * |v j| := by
      simpa [dot_mulVec_eq_sum_sum] using hA.dotProduct_mulVec_pos hv₀
    have h₂ : Q = ∑ i, |v i| * (d i * μ) * |v i| := by
      rw [Q_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [q_def, N_def, dot_mulVec_eq_sum_sum]
    simpa [mul_sub, sub_mul, Matrix.one_apply, h₂]
  have hq₁ : Q ≤ q := by
    rw [Q_def, q_def, ← mulVec_mulVec, dotProduct_mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h₀ : 0 ≤ ρ - μ := by grind [diag_pos_of_mul_diagonal_posDef d hA hD hρ.nonempty.some]
    have h₁ : μ ≤ ρ - μ := by grind
    have h₂ : 0 ≤ d i := (hD i).le
    have h₃ : (ρ - μ) * |v i| ≤ (N *ᵥ |v|) i := by
      calc (ρ - μ) * |v i|
          = |μ - ρ| * |v i| := by rw [← abs_eq_self.mpr h₀, abs_sub_comm]
        _ = |(N *ᵥ v) i| := by simp [hv]
        _ = |∑ j, N i j * v j| := by simp [mulVec_eq_sum, mul_comm]
        _ ≤ ∑ j, |N i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, N i j * |v j| := by simp [abs_eq_self.mpr (hN i _)]
        _ = (N *ᵥ |v|) i := by simp [mulVec_eq_sum, mul_comm]
    calc μ * (d i * |v i| ^ 2)
        = μ * |v i| * (d i * |v i|) := by ring
      _ ≤ (ρ - μ) * |v i| * (d i * |v i|) := by gcongr
      _ ≤ (N *ᵥ |v|) i * (d i * |v i|) := by gcongr
      _ = (N *ᵥ |v|) i * (diagonal d *ᵥ |v|) i := by simp [mulVec_eq_sum, diagonal_apply, mul_comm]
      _ = (|v| ᵥ* diagonal d) i * (N *ᵥ |v|) i := by simp [mulVec_eq_sum, vecMul_eq_sum, mul_comm]
  rw [← not_lt] at hq₁
  contradiction

end Matrix
