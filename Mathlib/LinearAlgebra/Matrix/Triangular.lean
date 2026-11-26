/-
Copyright (c) 2026 Janos Wolosz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Janos Wolosz
-/
module

public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.SuccPred.Int

/-!
# Triangular matrices at a specified level

`Matrix.BlockTriangularAtLevel M b k` says that `M i j = 0` whenever
`b j < b i + k`. The level `k` is a natural number, cast into the additive block-label type.
Level zero recovers `Matrix.BlockTriangular`. For discrete block labels with successor given
by addition of one, level one recovers `Matrix.StrictBlockTriangular`.

The basic API follows `Mathlib.LinearAlgebra.Matrix.Block`. Multiplication adds levels, as does
the commutator. For ordinary upper or lower triangular matrices over a commutative ring,
the commutator is strictly triangular.

For matrices indexed by `Fin n`, `Matrix.IsUpperTriangularAtLevel` and
`Matrix.IsLowerTriangularAtLevel` measure the distance from the diagonal. Levels at least `n`
force the matrix to be zero. Integer block labels allow the lower triangular case to use
the same natural levels by negating the labels.
-/

@[expose] public section

open Function OrderDual

namespace Matrix

variable {α m n R : Type*} {M N : Matrix m m R} {b : m → α} {k l : ℕ}

section Basic

variable [LT α] [AddMonoidWithOne α]

/-- Entries less than `k` above the block diagonal specified by `b` vanish. -/
def BlockTriangularAtLevel [Zero R] (M : Matrix m m R) (b : m → α) (k : ℕ) : Prop :=
  ∀ ⦃i j⦄, b j < b i + (k : α) → M i j = 0

section Zero

variable [Zero R]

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

@[simp]
protected theorem BlockTriangularAtLevel.zero :
    BlockTriangularAtLevel (0 : Matrix m m R) b k := fun _ _ _ => rfl

instance decidableBlockTriangularAtLevel [DecidableEq R] [Fintype m] [DecidableLT α] :
    Decidable (M.BlockTriangularAtLevel b k) :=
  decidable_of_iff (∀ ij : m × m, b ij.2 < b ij.1 + (k : α) → M ij.1 ij.2 = 0)
    ⟨fun h i j hij => h (i, j) hij, fun h _ hij => h hij⟩

@[simp]
theorem blockTriangularAtLevel_zero_iff :
    M.BlockTriangularAtLevel b 0 ↔ M.BlockTriangular b := by
  simp only [BlockTriangularAtLevel, Nat.cast_zero, add_zero, BlockTriangular]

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

end Basic

section Order

variable [AddMonoidWithOne α] [PartialOrder α] [AddLeftMono α] [ZeroLEOneClass α] [Zero R]

/-- Increasing the level strengthens the vanishing condition. -/
theorem BlockTriangularAtLevel.of_le (hM : M.BlockTriangularAtLevel b k) (hlk : l ≤ k) :
    M.BlockTriangularAtLevel b l :=
  fun _ _ hij => hM (hij.trans_le (add_le_add_right (Nat.mono_cast hlk) _))

theorem BlockTriangularAtLevel.blockTriangular (hM : M.BlockTriangularAtLevel b k) :
    M.BlockTriangular b :=
  blockTriangularAtLevel_zero_iff.mp (hM.of_le (Nat.zero_le k))

end Order

section Successor

variable [AddMonoidWithOne α] [LinearOrder α] [SuccAddOrder α] [NoMaxOrder α] [Zero R]

@[simp]
theorem blockTriangularAtLevel_one_iff :
    M.BlockTriangularAtLevel b 1 ↔ M.StrictBlockTriangular b := by
  simp only [BlockTriangularAtLevel, Nat.cast_one, Order.lt_add_one_iff, StrictBlockTriangular]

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

/-- Multiplication adds levels; the coefficients need not commute. -/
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

/-- Taking the `p`th power multiplies the level by `p`. -/
protected theorem BlockTriangularAtLevel.pow [DecidableEq m] [Semiring R]
    (hM : M.BlockTriangularAtLevel b k) (p : ℕ) :
    (M ^ p).BlockTriangularAtLevel b (p * k) := by
  induction p with
  | zero => simp only [pow_zero, zero_mul, blockTriangularAtLevel_zero_iff, blockTriangular_one]
  | succ p ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul hM

/-- The commutator of matrices at levels `k` and `l` is at level `k + l`. -/
theorem BlockTriangularAtLevel.commutator [NonUnitalRing R]
    (hM : M.BlockTriangularAtLevel b k) (hN : N.BlockTriangularAtLevel b l) :
    (M * N - N * M).BlockTriangularAtLevel b (k + l) :=
  (hM.mul hN).sub (by simpa only [Nat.add_comm] using hN.mul hM)

end Multiplication

section Transpose

variable [AddCommGroupWithOne α] [LinearOrder α] [IsOrderedAddMonoid α] [Zero R]

/-- Transposition reverses additive block labels and preserves the natural level. -/
protected theorem BlockTriangularAtLevel.transpose (hM : M.BlockTriangularAtLevel b k) :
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

section Fin

variable {d : ℕ}

/-- An upper triangular matrix whose first `k` diagonals, including the main diagonal, vanish. -/
abbrev IsUpperTriangularAtLevel [Zero R] (M : Matrix (Fin d) (Fin d) R) (k : ℕ) : Prop :=
  M.BlockTriangularAtLevel (fun i ↦ (i.val : ℤ)) k

/-- A lower triangular matrix whose first `k` diagonals, including the main diagonal, vanish. -/
abbrev IsLowerTriangularAtLevel [Zero R] (M : Matrix (Fin d) (Fin d) R) (k : ℕ) : Prop :=
  M.BlockTriangularAtLevel (fun i ↦ -(i.val : ℤ)) k

variable [Zero R] {M : Matrix (Fin d) (Fin d) R}

@[simp]
theorem isUpperTriangularAtLevel_zero_iff : M.IsUpperTriangularAtLevel 0 ↔ M.IsUpperTriangular := by
  simp [IsUpperTriangularAtLevel, BlockTriangular, IsUpperTriangular]

@[simp]
theorem isLowerTriangularAtLevel_zero_iff : M.IsLowerTriangularAtLevel 0 ↔ M.IsLowerTriangular := by
  simp [IsLowerTriangularAtLevel, BlockTriangular, IsLowerTriangular]

@[simp]
theorem isUpperTriangularAtLevel_one_iff :
    M.IsUpperTriangularAtLevel 1 ↔ M.IsStrictlyUpperTriangular := by
  simp [IsUpperTriangularAtLevel, StrictBlockTriangular, IsStrictlyUpperTriangular]

@[simp]
theorem isLowerTriangularAtLevel_one_iff :
    M.IsLowerTriangularAtLevel 1 ↔ M.IsStrictlyLowerTriangular := by
  simp [IsLowerTriangularAtLevel, StrictBlockTriangular, IsStrictlyLowerTriangular]

@[simp]
theorem isUpperTriangularAtLevel_transpose_iff :
    Mᵀ.IsUpperTriangularAtLevel k ↔ M.IsLowerTriangularAtLevel k :=
  blockTriangularAtLevel_transpose_iff

@[simp]
theorem isLowerTriangularAtLevel_transpose_iff :
    Mᵀ.IsLowerTriangularAtLevel k ↔ M.IsUpperTriangularAtLevel k := by
  simp only [IsLowerTriangularAtLevel, blockTriangularAtLevel_transpose_iff, neg_neg]

theorem IsUpperTriangularAtLevel.eq_zero (hM : M.IsUpperTriangularAtLevel k) (hk : d ≤ k) :
    M = 0 := by
  ext i j
  apply hM
  have := i.isLt
  have := j.isLt
  dsimp
  omega

theorem IsLowerTriangularAtLevel.eq_zero (hM : M.IsLowerTriangularAtLevel k) (hk : d ≤ k) :
    M = 0 := by
  have : Mᵀ = 0 := (isUpperTriangularAtLevel_transpose_iff.mpr hM).eq_zero hk
  simpa using congrArg Matrix.transpose this

end Fin

section Diagonal

variable [LinearOrder m] [Fintype m] [NonUnitalNonAssocSemiring R]

/-- The diagonal of a product of upper triangular matrices is the product of their diagonals. -/
theorem IsUpperTriangular.diag_mul (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) :
    (M * N).diag = M.diag * N.diag := by
  funext i
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hij | hij
    · simp [hM hij]
    · simp [hN hij]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The diagonal of a product of lower triangular matrices is the product of their diagonals. -/
theorem IsLowerTriangular.diag_mul (hM : M.IsLowerTriangular) (hN : N.IsLowerTriangular) :
    (M * N).diag = M.diag * N.diag :=
  IsUpperTriangular.diag_mul (m := mᵒᵈ) hM hN

end Diagonal

section Commutator

variable [LinearOrder m] [Fintype m] [CommRing R]

/-- Over a commutative ring, an upper triangular commutator is strictly upper triangular. -/
theorem IsUpperTriangular.commutator (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) :
    (M * N - N * M).IsStrictlyUpperTriangular := by
  intro i j hij
  rcases hij.lt_or_eq with hij | hij
  · exact ((hM.mul hN).sub (hN.mul hM)) hij
  · dsimp only [id_eq] at hij
    subst j
    have hdiag := congrFun (hM.diag_mul hN) i
    have hdiag' := congrFun (hN.diag_mul hM) i
    change (M * N).diag i - (N * M).diag i = 0
    rw [hdiag, hdiag']
    exact sub_eq_zero.mpr (mul_comm _ _)

/-- Over a commutative ring, a lower triangular commutator is strictly lower triangular. -/
theorem IsLowerTriangular.commutator (hM : M.IsLowerTriangular) (hN : N.IsLowerTriangular) :
    (M * N - N * M).IsStrictlyLowerTriangular :=
  IsUpperTriangular.commutator (m := mᵒᵈ) hM hN

end Commutator

end Matrix
