/-
Copyright (c) 2026 Janos Wolosz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Janos Wolosz, Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Block triangular matrices at a given level

The motivating case is an upper triangular matrix whose first `k` diagonals on or above the main
diagonal vanish. This file studies this concept in the generality of block triangular matrices.

`Matrix.BlockTriangularAtLevel M b k` says that `M i j = 0` whenever the signed distance from
`b i` to `b j` is less than the integer `k`. The block labels belong to a locally finite linear
order. Levels zero and one recover `Matrix.BlockTriangular` and `Matrix.StrictBlockTriangular`,
respectively. Negative levels allow entries on a specified number of subdiagonals.

The API follows `Mathlib.LinearAlgebra.Matrix.Block`.

## Main definitions

* `Order.signedDist`: the signed number of steps between two elements of a locally finite
  linear order.
* `Matrix.BlockTriangularAtLevel`: block triangularity with a specified number of vanishing
  diagonals.
* `Matrix.IsUpperTriangularAtLevel` and `Matrix.IsLowerTriangularAtLevel`: the upper and lower
  triangular specializations of `Matrix.BlockTriangularAtLevel`.

## Main results

* `Matrix.BlockTriangularAtLevel.mul`: multiplication adds levels.
* `Matrix.BlockTriangularAtLevel.commutator`: the commutator adds levels.
* `Matrix.IsUpperTriangular.commutator` and `Matrix.IsLowerTriangular.commutator`:
  over a commutative ring, the commutator of triangular matrices is strictly triangular.

## Tags

matrix, block triangular, commutator
-/

@[expose] public section

section SignedDist

open Finset OrderDual

namespace Order

variable {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] {a b c : α}

/-- The signed number of steps from `a` to `b` in a locally finite linear order. -/
def signedDist (a b : α) : ℤ :=
  #(Ico a b) - #(Ico b a)

@[simp]
theorem signedDist_self (a : α) : signedDist a a = 0 := by
  simp [signedDist]

theorem signedDist_of_le (h : a ≤ b) : signedDist a b = #(Ico a b) := by
  simp [signedDist, Ico_eq_empty_of_le h]

theorem signedDist_of_ge (h : b ≤ a) : signedDist a b = -#(Ico b a) := by
  simp [signedDist, Ico_eq_empty_of_le h]

theorem signedDist_swap (a b : α) : signedDist b a = -signedDist a b := by
  simp only [signedDist, neg_sub]

theorem signedDist_lt_zero_iff : signedDist a b < 0 ↔ b < a := by
  rcases le_or_gt a b with h | h
  · rw [signedDist_of_le h]
    exact iff_of_false (not_lt.mpr (Nat.cast_nonneg _)) (not_lt.mpr h)
  · rw [signedDist_of_ge h.le]
    exact iff_of_true (neg_neg_of_pos (Nat.cast_pos.mpr (card_pos.mpr (nonempty_Ico.mpr h)))) h

theorem signedDist_nonneg_iff : 0 ≤ signedDist a b ↔ a ≤ b :=
  not_lt.symm.trans (signedDist_lt_zero_iff.not.trans not_lt)

theorem signedDist_nonpos_iff : signedDist a b ≤ 0 ↔ b ≤ a := by
  rw [← neg_nonneg, ← signedDist_swap, signedDist_nonneg_iff]

theorem signedDist_cycle_of_le (hab : a ≤ b) (hbc : b ≤ c) :
    signedDist a b + signedDist b c + signedDist c a = 0 := by
  rw [signedDist_of_le hab, signedDist_of_le hbc, signedDist_of_ge (hab.trans hbc),
    ← Ico_union_Ico_eq_Ico hab hbc, card_union_of_disjoint (Ico_disjoint_Ico_consecutive a b c),
    Nat.cast_add]
  abel

theorem signedDist_add_signedDist (a b c : α) :
    signedDist a b + signedDist b c = signedDist a c := by
  rw [← sub_eq_zero, signedDist_swap c a, sub_neg_eq_add]
  wlog hab : a ≤ b generalizing a b c
  · linarith [this b a c ((le_total a b).resolve_left hab),
      signedDist_swap a b, signedDist_swap b c, signedDist_swap c a]
  rcases le_total b c with hbc | hcb
  · exact signedDist_cycle_of_le hab hbc
  rcases le_total a c with hac | hca
  · linarith [signedDist_cycle_of_le hac hcb,
      signedDist_swap a b, signedDist_swap b c, signedDist_swap c a]
  · linarith [signedDist_cycle_of_le hca hab]

@[simp]
theorem signedDist_toDual (a b : α) :
    signedDist (toDual a) (toDual b) = signedDist b a := by
  simp only [signedDist, card_Ico_eq_card_Icc_sub_one, Icc_toDual, card_map]

theorem signedDist_lt_iff_card_Icc_le (n : ℕ) :
    signedDist a b < (n : ℤ) ↔ (Icc a b).card ≤ n := by
  by_cases h : a ≤ b
  · rw [signedDist_of_le h, Icc_eq_cons_Ico h, card_cons]
    omega
  · have h' : b < a := lt_of_not_ge h
    have hd := signedDist_lt_zero_iff.mpr h'
    rw [Icc_eq_empty h, card_empty]
    omega

end Order

end SignedDist

open Function Order OrderDual

namespace Matrix

variable {α m n R : Type*} {M N : Matrix m m R} {b : m → α} {k l : ℤ}

section LinearOrder

variable [LinearOrder α] [LocallyFiniteOrder α]

section Zero

variable [Zero R]

/-- Entries vanish when the signed distance between their block labels is less than `k`. -/
def BlockTriangularAtLevel (M : Matrix m m R) (b : m → α) (k : ℤ) : Prop :=
  ∀ ⦃i j⦄, signedDist (b i) (b j) < k → M i j = 0

/-- `M` is upper triangular at level `k`: for `k ≥ 0`, entries below the diagonal vanish,
together with the first `k` diagonals on or above it. For `k < 0`, nonzero entries can also
occur on the first `-k` subdiagonals. -/
abbrev IsUpperTriangularAtLevel [LinearOrder m] [LocallyFiniteOrder m]
    (M : Matrix m m R) (k : ℤ) : Prop :=
  M.BlockTriangularAtLevel id k

/-- `M` is lower triangular at level `k`: for `k ≥ 0`, entries above the diagonal vanish,
together with the first `k` diagonals on or below it. For `k < 0`, nonzero entries can also
occur on the first `-k` superdiagonals. -/
abbrev IsLowerTriangularAtLevel [LinearOrder m] [LocallyFiniteOrder m]
    (M : Matrix m m R) (k : ℤ) : Prop :=
  M.BlockTriangularAtLevel toDual k

@[simp]
protected theorem BlockTriangularAtLevel.submatrix {f : n → m}
    (h : M.BlockTriangularAtLevel b k) :
    (M.submatrix f f).BlockTriangularAtLevel (b ∘ f) k := fun _ _ hij => h hij

theorem blockTriangularAtLevel_reindex_iff {b : n → α} {e : m ≃ n} :
    (reindex e e M).BlockTriangularAtLevel b k ↔
      M.BlockTriangularAtLevel (b ∘ e) k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · convert h.submatrix
    simp only [reindex_apply, submatrix_submatrix, submatrix_id_id, Equiv.symm_comp_self]
  · convert! h.submatrix
    simp only [comp_assoc b e e.symm, Equiv.self_comp_symm, comp_id]

protected theorem BlockTriangularAtLevel.transpose :
    M.BlockTriangularAtLevel b k → Mᵀ.BlockTriangularAtLevel (toDual ∘ b) k :=
  fun h i j hij => h (by simpa only [Function.comp_apply, signedDist_toDual] using hij)

@[simp]
protected theorem blockTriangularAtLevel_transpose_iff {b : m → αᵒᵈ} :
    Mᵀ.BlockTriangularAtLevel b k ↔ M.BlockTriangularAtLevel (ofDual ∘ b) k :=
  ⟨fun h => h.transpose, fun h => h.transpose⟩

@[simp]
theorem isUpperTriangularAtLevel_transpose_iff [LinearOrder m] [LocallyFiniteOrder m] :
    Mᵀ.IsUpperTriangularAtLevel k ↔ M.IsLowerTriangularAtLevel k :=
  Matrix.blockTriangularAtLevel_transpose_iff (α := mᵒᵈ)

@[simp]
protected theorem BlockTriangularAtLevel.zero :
    BlockTriangularAtLevel (0 : Matrix m m R) b k := fun _ _ _ => rfl

instance decidableBlockTriangularAtLevel [DecidableEq R] [Fintype m] :
    Decidable (M.BlockTriangularAtLevel b k) :=
  decidable_of_iff (∀ ij : m × m, signedDist (b ij.1) (b ij.2) < k → M ij.1 ij.2 = 0)
    ⟨fun h i j hij => h (i, j) hij, fun h _ hij => h hij⟩

@[simp]
theorem blockTriangularAtLevel_zero_iff :
    M.BlockTriangularAtLevel b 0 ↔ M.BlockTriangular b := by
  simp only [BlockTriangularAtLevel, signedDist_lt_zero_iff, BlockTriangular]

@[simp]
theorem blockTriangularAtLevel_one_iff :
    M.BlockTriangularAtLevel b 1 ↔ M.StrictBlockTriangular b := by
  simp only [BlockTriangularAtLevel, ← Int.le_sub_one_iff, sub_self, signedDist_nonpos_iff,
    StrictBlockTriangular]

end Zero

protected theorem BlockTriangularAtLevel.neg [NegZeroClass R]
    (hM : M.BlockTriangularAtLevel b k) : (-M).BlockTriangularAtLevel b k :=
  fun _ _ h => by rw [Matrix.neg_apply, hM h, neg_zero]

@[simp]
theorem blockTriangularAtLevel_neg_iff [SubtractionMonoid R] :
    (-M).BlockTriangularAtLevel b k ↔ M.BlockTriangularAtLevel b k := by
  simp only [BlockTriangularAtLevel, Matrix.neg_apply, neg_eq_zero]

protected theorem BlockTriangularAtLevel.add [AddZeroClass R]
    (hM : M.BlockTriangularAtLevel b k) (hN : N.BlockTriangularAtLevel b k) :
    (M + N).BlockTriangularAtLevel b k :=
  fun _ _ h => by simp only [Matrix.add_apply, hM h, hN h, zero_add]

protected theorem BlockTriangularAtLevel.sub [SubNegZeroMonoid R]
    (hM : M.BlockTriangularAtLevel b k) (hN : N.BlockTriangularAtLevel b k) :
    (M - N).BlockTriangularAtLevel b k :=
  fun _ _ h => by simp only [Matrix.sub_apply, hM h, hN h, sub_zero]

lemma BlockTriangularAtLevel.add_iff_right [AddGroup R]
    (hM : M.BlockTriangularAtLevel b k) :
    (M + N).BlockTriangularAtLevel b k ↔ N.BlockTriangularAtLevel b k :=
  ⟨(by simpa using hM.neg.add ·), hM.add⟩

lemma BlockTriangularAtLevel.add_iff_left [AddGroup R]
    (hN : N.BlockTriangularAtLevel b k) :
    (M + N).BlockTriangularAtLevel b k ↔ M.BlockTriangularAtLevel b k :=
  ⟨(by simpa using ·.sub hN), (·.add hN)⟩

lemma BlockTriangularAtLevel.sub_iff_right [AddGroup R]
    (hM : M.BlockTriangularAtLevel b k) :
    (M - N).BlockTriangularAtLevel b k ↔ N.BlockTriangularAtLevel b k :=
  ⟨(by simpa using ·.neg.add hM), hM.sub⟩

lemma BlockTriangularAtLevel.sub_iff_left [AddGroup R]
    (hN : N.BlockTriangularAtLevel b k) :
    (M - N).BlockTriangularAtLevel b k ↔ M.BlockTriangularAtLevel b k :=
  ⟨(by simpa using ·.add hN), (·.sub hN)⟩

protected lemma BlockTriangularAtLevel.map {S F} [FunLike F R S] [Zero R] [Zero S]
    [ZeroHomClass F R S] (f : F) (h : M.BlockTriangularAtLevel b k) :
    (M.map f).BlockTriangularAtLevel b k := fun _ _ hij => by simp [h hij]

protected lemma BlockTriangularAtLevel.smul {S} [Zero R] [SMulZeroClass S R]
    (h : M.BlockTriangularAtLevel b k) (c : S) :
    (c • M).BlockTriangularAtLevel b k := fun _ _ hij => by simp [h hij]

lemma blockTriangularAtLevel_smul_iff_of_isSMulRegular {S} [Zero R] [SMulZeroClass S R]
    {c : S} (hc : IsSMulRegular R c) :
    (c • M).BlockTriangularAtLevel b k ↔ M.BlockTriangularAtLevel b k := by
  refine ⟨fun h i j hij => hc ?_, fun h => h.smul c⟩
  simp only [smul_zero]
  exact h hij

@[simp]
lemma blockTriangularAtLevel_smul_iff {S} [Zero R] [SMulZeroClass S R]
    [IsLeftCancelSMul S R] (c : S) :
    (c • M).BlockTriangularAtLevel b k ↔ M.BlockTriangularAtLevel b k :=
  blockTriangularAtLevel_smul_iff_of_isSMulRegular (IsSMulRegular.all c)

protected lemma BlockTriangularAtLevel.comp [Zero R] {M : Matrix m m (Matrix n n R)}
    (h : M.BlockTriangularAtLevel b k) :
    (M.comp m m n n R).BlockTriangularAtLevel (fun i ↦ b i.1) k :=
  fun _ _ hij => by simp [h hij]

end LinearOrder

section Order

variable [LinearOrder α] [LocallyFiniteOrder α] [Zero R]

theorem BlockTriangularAtLevel.of_le (hM : M.BlockTriangularAtLevel b k) (hlk : l ≤ k) :
    M.BlockTriangularAtLevel b l := fun _ _ hij => hM (hij.trans_le hlk)

theorem BlockTriangularAtLevel.blockTriangular (hM : M.BlockTriangularAtLevel b k) (hk : 0 ≤ k) :
    M.BlockTriangular b := blockTriangularAtLevel_zero_iff.mp (hM.of_le hk)

theorem BlockTriangularAtLevel.strictBlockTriangular
    (hM : M.BlockTriangularAtLevel b k) (hk : 1 ≤ k) : M.StrictBlockTriangular b :=
  blockTriangularAtLevel_one_iff.mp (hM.of_le hk)

theorem BlockTriangularAtLevel.diag_eq_zero
    (hM : M.BlockTriangularAtLevel b k) (hk : 1 ≤ k) : M.diag = 0 :=
  (hM.strictBlockTriangular hk).diag_eq_zero

theorem BlockTriangularAtLevel.toSquareBlock_eq_zero
    (hM : M.BlockTriangularAtLevel b k) (hk : 1 ≤ k) (a : α) : M.toSquareBlock b a = 0 :=
  (hM.strictBlockTriangular hk).toSquareBlock_eq_zero a

theorem BlockTriangularAtLevel.eq_zero_of_range_subset {lo hi : α}
    (hM : M.BlockTriangularAtLevel b k) (hb : Set.range b ⊆ Set.Icc lo hi)
    (hk : (Finset.Icc lo hi).card ≤ k) : M = 0 := by
  ext i j
  apply hM.of_le hk
  rw [signedDist_lt_iff_card_Icc_le]
  exact Finset.card_le_card (Finset.Icc_subset_Icc (hb ⟨i, rfl⟩).1 (hb ⟨j, rfl⟩).2)

theorem BlockTriangularAtLevel.eq_zero_of_card_le [Fintype α]
    (hM : M.BlockTriangularAtLevel b k) (hk : Fintype.card α ≤ k) : M = 0 := by
  ext i j
  apply hM.of_le hk
  rw [signedDist_lt_iff_card_Icc_le]
  exact Finset.card_le_univ _

end Order

section Multiplication

variable [LinearOrder α] [LocallyFiniteOrder α] [Fintype m]

protected theorem BlockTriangularAtLevel.mul [NonUnitalNonAssocSemiring R]
    (hM : M.BlockTriangularAtLevel b k) (hN : N.BlockTriangularAtLevel b l) :
    (M * N).BlockTriangularAtLevel b (k + l) := by
  intro i j hij
  apply Finset.sum_eq_zero
  intro a _
  have hd := signedDist_add_signedDist (b i) (b a) (b j)
  by_cases h : signedDist (b i) (b a) < k
  · simp only [hM h, zero_mul]
  · have h' : signedDist (b a) (b j) < l := by omega
    simp only [hN h', mul_zero]

theorem BlockTriangularAtLevel.mul_blockTriangular [NonUnitalNonAssocSemiring R]
    (hM : M.BlockTriangularAtLevel b k) (hN : N.BlockTriangular b) :
    (M * N).BlockTriangularAtLevel b k := by
  simpa only [add_zero] using hM.mul (blockTriangularAtLevel_zero_iff.mpr hN)

theorem BlockTriangular.mul_blockTriangularAtLevel [NonUnitalNonAssocSemiring R]
    (hM : M.BlockTriangular b) (hN : N.BlockTriangularAtLevel b k) :
    (M * N).BlockTriangularAtLevel b k := by
  simpa only [zero_add] using (blockTriangularAtLevel_zero_iff.mpr hM).mul hN

theorem BlockTriangularAtLevel.mul_strictBlockTriangular [NonUnitalNonAssocSemiring R]
    (hM : M.BlockTriangularAtLevel b k) (hN : N.StrictBlockTriangular b) :
    (M * N).BlockTriangularAtLevel b (k + 1) :=
  hM.mul (blockTriangularAtLevel_one_iff.mpr hN)

theorem StrictBlockTriangular.mul_blockTriangularAtLevel [NonUnitalNonAssocSemiring R]
    (hM : M.StrictBlockTriangular b) (hN : N.BlockTriangularAtLevel b k) :
    (M * N).BlockTriangularAtLevel b (k + 1) := by
  simpa only [add_comm] using (blockTriangularAtLevel_one_iff.mpr hM).mul hN

protected theorem BlockTriangularAtLevel.pow [DecidableEq m] [Semiring R]
    (hM : M.BlockTriangularAtLevel b k) (p : ℕ) :
    (M ^ p).BlockTriangularAtLevel b ((p : ℤ) * k) := by
  induction p with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, blockTriangularAtLevel_zero_iff,
      blockTriangular_one]
  | succ p ih => simpa only [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ih.mul hM

end Multiplication

section TraceDet

variable [LinearOrder α] [LocallyFiniteOrder α]

theorem BlockTriangularAtLevel.trace_eq_zero [Fintype m] [AddCommMonoid R]
    (hM : M.BlockTriangularAtLevel b k) (hk : 1 ≤ k) : M.trace = 0 :=
  (hM.strictBlockTriangular hk).trace_eq_zero

theorem BlockTriangularAtLevel.det_eq_zero [Fintype m] [DecidableEq m] [Nonempty m] [CommRing R]
    (hM : M.BlockTriangularAtLevel b k) (hk : 1 ≤ k) : M.det = 0 :=
  (hM.strictBlockTriangular hk).det_eq_zero

end TraceDet

section Triangular

variable [LinearOrder m] [LocallyFiniteOrder m] [Zero R]

theorem isUpperTriangularAtLevel_zero_iff : M.IsUpperTriangularAtLevel 0 ↔ M.IsUpperTriangular :=
  blockTriangularAtLevel_zero_iff

theorem isLowerTriangularAtLevel_zero_iff : M.IsLowerTriangularAtLevel 0 ↔ M.IsLowerTriangular :=
  blockTriangularAtLevel_zero_iff

theorem isUpperTriangularAtLevel_one_iff :
    M.IsUpperTriangularAtLevel 1 ↔ M.IsStrictlyUpperTriangular :=
  blockTriangularAtLevel_one_iff

theorem isLowerTriangularAtLevel_one_iff :
    M.IsLowerTriangularAtLevel 1 ↔ M.IsStrictlyLowerTriangular :=
  blockTriangularAtLevel_one_iff

theorem IsUpperTriangularAtLevel.eq_zero [Fintype m]
    (hM : M.IsUpperTriangularAtLevel k) (hk : Fintype.card m ≤ k) : M = 0 :=
  hM.eq_zero_of_card_le hk

theorem IsLowerTriangularAtLevel.eq_zero [Fintype m]
    (hM : M.IsLowerTriangularAtLevel k) (hk : Fintype.card m ≤ k) : M = 0 :=
  hM.eq_zero_of_card_le hk

end Triangular

section Commutator

variable [Fintype m]

theorem BlockTriangularAtLevel.commutator
    [LinearOrder α] [LocallyFiniteOrder α] [NonUnitalRing R]
    (hM : M.BlockTriangularAtLevel b k) (hN : N.BlockTriangularAtLevel b l) :
    ⁅M, N⁆.BlockTriangularAtLevel b (k + l) :=
  (hM.mul hN).sub (by simpa only [add_comm] using hN.mul hM)

variable [LinearOrder m] [CommRing R]

theorem IsUpperTriangular.commutator (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) :
    ⁅M, N⁆.IsStrictlyUpperTriangular := by
  refine strictBlockTriangular_iff_blockTriangular_and_eq_zero.mpr ⟨(hM.mul hN).sub (hN.mul hM), ?_⟩
  rintro i j rfl
  change (M * N).diag i - (N * M).diag i = 0
  rw [hM.diag_mul hN, hN.diag_mul hM]
  exact sub_eq_zero.mpr (mul_comm _ _)

theorem IsLowerTriangular.commutator (hM : M.IsLowerTriangular) (hN : N.IsLowerTriangular) :
    ⁅M, N⁆.IsStrictlyLowerTriangular :=
  IsUpperTriangular.commutator (m := mᵒᵈ) hM hN

end Commutator

end Matrix
