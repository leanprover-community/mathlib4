/-
Copyright (c) 2026 Janos Wolosz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Janos Wolosz
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Block triangular matrices at a given level

The motivating case is an upper triangular matrix whose first `k` diagonals on or above the main
diagonal vanish. This file extends this condition to block triangular matrices.

`Matrix.BlockTriangularAtLevel M b k` says that `M i j = 0` whenever `b j < b i + k`, where `b`
labels the blocks and `k` is a natural number. The level-zero and level-one characterizations
recover `Matrix.BlockTriangular` and `Matrix.StrictBlockTriangular`, respectively.

The API follows `Mathlib.LinearAlgebra.Matrix.Block`.

## Main definitions

* `Matrix.BlockTriangularAtLevel`: block triangularity with a specified additive separation.
* `Matrix.IsUpperTriangularAtLevel` and `Matrix.IsLowerTriangularAtLevel`: the upper and lower
  triangular specializations of `Matrix.BlockTriangularAtLevel`.

## Main results

* `Matrix.BlockTriangularAtLevel.mul`: multiplication adds levels.
* `Matrix.BlockTriangularAtLevel.pow`: taking the `p`th power multiplies the level by `p`.
* `Matrix.BlockTriangularAtLevel.eq_zero_of_range_subset`: a level exceeding the range of the
  block labels forces the matrix to vanish.
* `Matrix.BlockTriangularAtLevel.eq_zero_of_fin_labels` and
  `Matrix.BlockTriangularAtLevel.eq_zero_of_fin`: finite-label specializations of the zero theorem.
* `Matrix.BlockTriangularAtLevel.commutator`: the commutator has the sum of the levels.

## Tags

matrix, block triangular at level
-/

@[expose] public section

open Function OrderDual

namespace Matrix

variable {α m n R : Type*} {M N : Matrix m m R} {b : m → α} {k l : ℕ}

section LT

variable [LT α] [AddMonoidWithOne α]

section Zero

variable [Zero R]

/-- Entries less than `k` above the block diagonal specified by `b` vanish. -/
def BlockTriangularAtLevel (M : Matrix m m R) (b : m → α) (k : ℕ) : Prop :=
  ∀ ⦃i j⦄, b j < b i + k → M i j = 0

/-- `M` is upper triangular at level `k`: entries vanish whenever `j < i + k`. -/
abbrev IsUpperTriangularAtLevel [LT m] [AddMonoidWithOne m]
    (M : Matrix m m R) (k : ℕ) : Prop :=
  M.BlockTriangularAtLevel id k

/-- `M` is lower triangular at level `k`: entries vanish whenever `i < j + k`. -/
abbrev IsLowerTriangularAtLevel [LT m] [AddMonoidWithOne m]
    (M : Matrix m m R) (k : ℕ) : Prop :=
  Mᵀ.BlockTriangularAtLevel id k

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

section Transpose

variable {α : Type*} [AddCommGroupWithOne α] [PartialOrder α] [IsOrderedAddMonoid α]
  {b : m → α}

protected theorem BlockTriangularAtLevel.transpose
    (hM : M.BlockTriangularAtLevel b k) :
    Mᵀ.BlockTriangularAtLevel (fun i ↦ -b i) k := by
  intro i j hij
  apply hM (i := j) (j := i)
  dsimp at hij
  rw [← sub_lt_iff_lt_add]
  simpa only [neg_add, neg_neg, sub_eq_add_neg] using neg_lt_neg hij

@[simp]
theorem blockTriangularAtLevel_transpose_iff :
    Mᵀ.BlockTriangularAtLevel b k ↔ M.BlockTriangularAtLevel (fun i ↦ -b i) k := by
  constructor <;> intro h <;> simpa using h.transpose

end Transpose

@[simp]
protected theorem BlockTriangularAtLevel.zero :
    BlockTriangularAtLevel (0 : Matrix m m R) b k := fun _ _ _ => rfl

instance decidableBlockTriangularAtLevel [DecidableEq R] [Fintype m] [DecidableLT α] :
    Decidable (M.BlockTriangularAtLevel b k) :=
  decidable_of_iff (∀ ij : m × m, b ij.2 < b ij.1 + (k : α) → M ij.1 ij.2 = 0)
    ⟨fun h i j hij => h (i, j) hij, fun h _ hij => h hij⟩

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
    (M + N).BlockTriangularAtLevel b k := fun _ _ h => by simp [hM h, hN h]

protected theorem BlockTriangularAtLevel.sub [SubNegZeroMonoid R]
    (hM : M.BlockTriangularAtLevel b k) (hN : N.BlockTriangularAtLevel b k) :
    (M - N).BlockTriangularAtLevel b k := fun _ _ h => by simp [hM h, hN h]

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

end LT

@[simp]
theorem blockTriangularAtLevel_zero_iff [LT α] [AddMonoidWithOne α] [Zero R] :
    M.BlockTriangularAtLevel b 0 ↔ M.BlockTriangular b := by
  simp only [BlockTriangularAtLevel, Nat.cast_zero, add_zero, BlockTriangular]

@[simp]
theorem blockTriangularAtLevel_one_iff [AddMonoidWithOne α] [LinearOrder α]
    [SuccAddOrder α] [NoMaxOrder α] [Zero R] :
    M.BlockTriangularAtLevel b 1 ↔ M.StrictBlockTriangular b := by
  simp only [BlockTriangularAtLevel, Nat.cast_one, Order.lt_add_one_iff, StrictBlockTriangular]

section Order

variable [AddMonoidWithOne α] [PartialOrder α] [Zero R]

theorem BlockTriangularAtLevel.eq_zero_of_range_subset [AddRightMono α] {lo hi : α}
    (hM : M.BlockTriangularAtLevel b k)
    (hb : Set.range b ⊆ Set.Icc lo hi) (hk : hi < lo + k) : M = 0 := by
  ext i j
  apply hM
  exact ((hb ⟨j, rfl⟩).2.trans_lt hk).trans_le
    (add_le_add_left (hb ⟨i, rfl⟩).1 k)

section Fin

variable {r n : ℕ}

theorem BlockTriangularAtLevel.eq_zero_of_fin_labels
    {M : Matrix (Fin n) (Fin n) R} {b : Fin n → Fin r}
    (hM : M.BlockTriangularAtLevel (fun i ↦ (b i).val) k) (hk : r ≤ k) : M = 0 := by
  cases r with
  | zero =>
    ext i j
    exact Fin.elim0 (b i)
  | succ r =>
    apply hM.eq_zero_of_range_subset (lo := 0) (hi := r)
    · rintro _ ⟨i, rfl⟩
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (b i).isLt⟩
    · simpa only [Nat.cast_id, zero_add] using Nat.lt_of_succ_le hk

theorem BlockTriangularAtLevel.eq_zero_of_fin {M : Matrix (Fin n) (Fin n) R}
    (hM : M.BlockTriangularAtLevel Fin.val k) (hk : n ≤ k) : M = 0 :=
  hM.eq_zero_of_fin_labels (b := id) hk

end Fin

variable [AddLeftMono α] [ZeroLEOneClass α]

theorem BlockTriangularAtLevel.of_le (hM : M.BlockTriangularAtLevel b k) (hlk : l ≤ k) :
    M.BlockTriangularAtLevel b l :=
  fun _ _ hij => hM (hij.trans_le (add_le_add_right (Nat.mono_cast hlk) _))

theorem BlockTriangularAtLevel.blockTriangular (hM : M.BlockTriangularAtLevel b k) :
    M.BlockTriangular b :=
  blockTriangularAtLevel_zero_iff.mp (hM.of_le (Nat.zero_le k))

end Order

section Successor

variable [AddMonoidWithOne α] [LinearOrder α] [SuccAddOrder α] [NoMaxOrder α] [Zero R]

variable [AddLeftMono α] [ZeroLEOneClass α]

theorem BlockTriangularAtLevel.strictBlockTriangular
    (hM : M.BlockTriangularAtLevel b k) (hk : 1 ≤ k) : M.StrictBlockTriangular b :=
  blockTriangularAtLevel_one_iff.mp (hM.of_le hk)

theorem BlockTriangularAtLevel.diag_eq_zero
    (hM : M.BlockTriangularAtLevel b k) (hk : 1 ≤ k) : M.diag = 0 :=
  (hM.strictBlockTriangular hk).diag_eq_zero

theorem BlockTriangularAtLevel.toSquareBlock_eq_zero
    (hM : M.BlockTriangularAtLevel b k) (hk : 1 ≤ k) (a : α) :
    M.toSquareBlock b a = 0 :=
  (hM.strictBlockTriangular hk).toSquareBlock_eq_zero a

end Successor

section TraceDet

variable [AddMonoidWithOne α] [LinearOrder α] [SuccAddOrder α] [NoMaxOrder α]
  [AddLeftMono α] [ZeroLEOneClass α]

theorem BlockTriangularAtLevel.trace_eq_zero [Fintype m] [AddCommMonoid R]
    (hM : M.BlockTriangularAtLevel b k) (hk : 1 ≤ k) : M.trace = 0 :=
  (hM.strictBlockTriangular hk).trace_eq_zero

theorem BlockTriangularAtLevel.det_eq_zero [Fintype m] [DecidableEq m] [Nonempty m] [CommRing R]
    (hM : M.BlockTriangularAtLevel b k) (hk : 1 ≤ k) : M.det = 0 :=
  (hM.strictBlockTriangular hk).det_eq_zero

end TraceDet

section Multiplication

variable [AddMonoidWithOne α] [LinearOrder α] [AddRightMono α] [Fintype m]

protected theorem BlockTriangularAtLevel.mul [NonUnitalNonAssocSemiring R]
    (hM : M.BlockTriangularAtLevel b k) (hN : N.BlockTriangularAtLevel b l) :
    (M * N).BlockTriangularAtLevel b (k + l) := by
  intro i j hij
  apply Finset.sum_eq_zero
  intro a _
  by_cases hai : b a < b i + (k : α)
  · simp [hM hai]
  · have haj : b j < b a + (l : α) :=
      (hij.trans_eq (by rw [Nat.cast_add, add_assoc])).trans_le
        (add_le_add_left (le_of_not_gt hai) l)
    simp [hN haj]

protected theorem BlockTriangularAtLevel.pow [DecidableEq m] [Semiring R]
    (hM : M.BlockTriangularAtLevel b k) (p : ℕ) :
    (M ^ p).BlockTriangularAtLevel b (p * k) := by
  induction p with
  | zero => simp only [pow_zero, zero_mul, blockTriangularAtLevel_zero_iff, blockTriangular_one]
  | succ p ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul hM

end Multiplication

section Triangular

variable [LT m] [AddMonoidWithOne m] [Zero R]

theorem isUpperTriangularAtLevel_zero_iff : M.IsUpperTriangularAtLevel 0 ↔ M.IsUpperTriangular :=
  blockTriangularAtLevel_zero_iff

theorem isLowerTriangularAtLevel_zero_iff : M.IsLowerTriangularAtLevel 0 ↔ M.IsLowerTriangular := by
  rw [IsLowerTriangularAtLevel, blockTriangularAtLevel_zero_iff]
  exact forall_comm

@[simp]
theorem isUpperTriangularAtLevel_transpose_iff :
    Mᵀ.IsUpperTriangularAtLevel k ↔ M.IsLowerTriangularAtLevel k :=
  Iff.rfl

@[simp]
theorem isLowerTriangularAtLevel_transpose_iff :
    Mᵀ.IsLowerTriangularAtLevel k ↔ M.IsUpperTriangularAtLevel k := by
  simp only [IsLowerTriangularAtLevel, transpose_transpose, IsUpperTriangularAtLevel]

end Triangular

section TriangularSuccessor

variable [AddMonoidWithOne m] [LinearOrder m] [SuccAddOrder m] [NoMaxOrder m] [Zero R]

theorem isUpperTriangularAtLevel_one_iff :
    M.IsUpperTriangularAtLevel 1 ↔ M.IsStrictlyUpperTriangular :=
  blockTriangularAtLevel_one_iff

theorem isLowerTriangularAtLevel_one_iff :
    M.IsLowerTriangularAtLevel 1 ↔ M.IsStrictlyLowerTriangular := by
  rw [IsLowerTriangularAtLevel, blockTriangularAtLevel_one_iff]
  exact forall_comm

end TriangularSuccessor

section Commutator

variable [Fintype m]

theorem BlockTriangularAtLevel.commutator
    [AddMonoidWithOne α] [LinearOrder α] [AddRightMono α] [NonUnitalRing R]
    (hM : M.BlockTriangularAtLevel b k) (hN : N.BlockTriangularAtLevel b l) :
    ⁅M, N⁆.BlockTriangularAtLevel b (k + l) :=
  (hM.mul hN).sub (by simpa only [Nat.add_comm] using hN.mul hM)

variable [LinearOrder m] [CommRing R]

theorem IsUpperTriangular.commutator (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) :
    ⁅M, N⁆.IsStrictlyUpperTriangular := by
  intro i j hij
  rcases hij.lt_or_eq with hij | hij
  · exact ((hM.mul hN).sub (hN.mul hM)) hij
  · dsimp only [id_eq] at hij
    subst j
    change (M * N).diag i - (N * M).diag i = 0
    rw [hM.diag_mul hN, hN.diag_mul hM]
    exact sub_eq_zero.mpr (mul_comm _ _)

theorem IsLowerTriangular.commutator (hM : M.IsLowerTriangular) (hN : N.IsLowerTriangular) :
    ⁅M, N⁆.IsStrictlyLowerTriangular :=
  IsUpperTriangular.commutator (m := mᵒᵈ) hM hN

end Commutator

end Matrix
