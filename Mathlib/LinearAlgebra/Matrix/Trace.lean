/-
Copyright (c) 2019 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Trace of a matrix

This file defines the trace of a matrix, the map sending a matrix to the sum of its diagonal
entries.

See also `LinearAlgebra.Trace` for the trace of an endomorphism.

## Tags

matrix, trace, diagonal
-/

@[expose] public section

open Matrix

namespace Matrix

variable {ι m n p : Type*} {α R S : Type*}
variable [Fintype m] [Fintype n] [Fintype p]

section AddCommMonoid

variable [AddCommMonoid R]

/-- The trace of a square matrix. For more bundled versions, see:
* `Matrix.traceAddMonoidHom`
* `Matrix.traceLinearMap`
-/
def trace (A : Matrix n n R) : R :=
  ∑ i, diag A i

@[simp] lemma trace_diagonal {o} [Fintype o] [DecidableEq o] (d : o → R) :
    trace (diagonal d) = ∑ i, d i := by
  simp only [trace, diag_apply, diagonal_apply_eq]

variable (n R)

@[simp]
theorem trace_zero : trace (0 : Matrix n n R) = 0 :=
  (Finset.sum_const (0 : R)).trans <| smul_zero _

variable {n R}

@[simp]
lemma trace_eq_zero_of_isEmpty [IsEmpty n] (A : Matrix n n R) : trace A = 0 := by simp [trace]

@[simp]
theorem trace_add (A B : Matrix n n R) : trace (A + B) = trace A + trace B :=
  Finset.sum_add_distrib

@[simp]
theorem trace_smul [DistribSMul α R] (r : α) (A : Matrix n n R) :
    trace (r • A) = r • trace A :=
  Finset.smul_sum.symm

@[simp]
theorem trace_transpose (A : Matrix n n R) : trace Aᵀ = trace A :=
  rfl

@[simp]
theorem trace_conjTranspose [StarAddMonoid R] (A : Matrix n n R) : trace Aᴴ = star (trace A) :=
  (star_sum _ _).symm

variable (n α R)

/-- `Matrix.trace` as an `AddMonoidHom` -/
@[simps]
def traceAddMonoidHom : Matrix n n R →+ R where
  toFun := trace
  map_zero' := trace_zero n R
  map_add' := trace_add

/-- `Matrix.trace` as a `LinearMap` -/
@[simps]
def traceLinearMap [Semiring α] [Module α R] : Matrix n n R →ₗ[α] R where
  toFun := trace
  map_add' := trace_add
  map_smul' := trace_smul

variable {n α R}

@[simp]
theorem trace_list_sum (l : List (Matrix n n R)) : trace l.sum = (l.map trace).sum :=
  map_list_sum (traceAddMonoidHom n R) l

@[simp]
theorem trace_multiset_sum (s : Multiset (Matrix n n R)) : trace s.sum = (s.map trace).sum :=
  map_multiset_sum (traceAddMonoidHom n R) s

@[simp]
theorem trace_sum (s : Finset ι) (f : ι → Matrix n n R) :
    trace (∑ i ∈ s, f i) = ∑ i ∈ s, trace (f i) :=
  map_sum (traceAddMonoidHom n R) f s

theorem _root_.AddMonoidHom.map_trace [AddCommMonoid S] {F : Type*} [FunLike F R S]
    [AddMonoidHomClass F R S] (f : F) (A : Matrix n n R) :
    f (trace A) = trace (A.map f) :=
  map_sum f (fun i => diag A i) Finset.univ

lemma trace_blockDiagonal [DecidableEq p] (M : p → Matrix n n R) :
    trace (blockDiagonal M) = ∑ i, trace (M i) := by
  simp [blockDiagonal, trace, Finset.sum_comm (γ := n), Fintype.sum_prod_type]

lemma trace_blockDiagonal' [DecidableEq p] {m : p → Type*} [∀ i, Fintype (m i)]
    (M : ∀ i, Matrix (m i) (m i) R) :
    trace (blockDiagonal' M) = ∑ i, trace (M i) := by
  simp [blockDiagonal', trace, Finset.sum_sigma']

@[simp]
lemma trace_fromBlocks (A : Matrix n n R) (B : Matrix n m R) (C : Matrix m n R) (D : Matrix m m R) :
    trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace, fromBlocks]

@[simp]
lemma trace_comp (M : Matrix n n (Matrix m m R)) : trace (comp n n m m R M) = trace (trace M) := by
  simp [trace, Fintype.sum_prod_type, Finset.sum_comm (α := n)]

@[simp]
lemma trace_trace_comp_symm (M : Matrix (n × m) (n × m) R) :
    trace (trace ((comp n n m m R).symm M)) = trace M := by
  rw [← trace_comp, Equiv.apply_symm_apply]

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup R]

@[simp]
theorem trace_sub (A B : Matrix n n R) : trace (A - B) = trace A - trace B :=
  Finset.sum_sub_distrib ..

@[simp]
theorem trace_neg (A : Matrix n n R) : trace (-A) = -trace A :=
  Finset.sum_neg_distrib ..

end AddCommGroup

section One

variable [DecidableEq n] [AddCommMonoidWithOne R]

@[simp]
theorem trace_one : trace (1 : Matrix n n R) = Fintype.card n := by
  simp_rw [trace, diag_one, Pi.one_def, Finset.sum_const, nsmul_one, Finset.card_univ]

end One

section Mul

@[simp]
theorem trace_transpose_mul [AddCommMonoid R] [Mul R] (A : Matrix m n R) (B : Matrix n m R) :
    trace (Aᵀ * Bᵀ) = trace (A * B) :=
  Finset.sum_comm

theorem trace_mul_comm [AddCommMonoid R] [CommMagma R] (A : Matrix m n R) (B : Matrix n m R) :
    trace (A * B) = trace (B * A) := by rw [← trace_transpose, ← trace_transpose_mul, transpose_mul]

theorem trace_mul_cycle [NonUnitalCommSemiring R] (A : Matrix m n R) (B : Matrix n p R)
    (C : Matrix p m R) : trace (A * B * C) = trace (C * A * B) := by
  rw [trace_mul_comm, Matrix.mul_assoc]

theorem trace_mul_cycle' [NonUnitalCommSemiring R] (A : Matrix m n R) (B : Matrix n p R)
    (C : Matrix p m R) : trace (A * (B * C)) = trace (C * (A * B)) := by
  rw [← Matrix.mul_assoc, trace_mul_comm]

/--
The trace of a positive power of `A * B` is unchanged when the factors are reversed.
The matrices `A` and `B` may be rectangular.

This requires a positive exponent because the identity does not hold at exponent zero when the index
types have different cardinalities.
-/
theorem trace_mul_pow_comm_of_ne_zero [CommSemiring R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) (B : Matrix n m R) {k : ℕ} (hk : k ≠ 0) :
    trace ((A * B) ^ k) = trace ((B * A) ^ k) := by
  match k with
  | k + 1 =>
    rw [pow_succ, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_pow_mul, Matrix.mul_assoc,
      ← pow_succ]

/--
For square matrices, the trace of any power of `A * B` is unchanged when the factors
are reversed.

Unlike the rectangular version `trace_mul_pow_comm_of_ne_zero`, this also holds at exponent zero.
-/
theorem trace_mul_pow_comm [CommSemiring R] [DecidableEq n] (A B : Matrix n n R) (k : ℕ) :
    trace ((A * B) ^ k) = trace ((B * A) ^ k) :=
  match k with
  | 0 => rfl
  | k + 1 => trace_mul_pow_comm_of_ne_zero A B k.add_one_ne_zero

@[simp]
theorem trace_replicateCol_mul_replicateRow {ι : Type*} [Unique ι] [NonUnitalNonAssocSemiring R]
    (a b : n → R) : trace (replicateCol ι a * replicateRow ι b) = a ⬝ᵥ b := by
  apply Finset.sum_congr rfl
  simp [Matrix.mul_apply]

@[simp]
theorem trace_vecMulVec [NonUnitalNonAssocSemiring R] (a b : n → R) :
    trace (vecMulVec a b) = a ⬝ᵥ b := by
  rw [vecMulVec_eq Unit, trace_replicateCol_mul_replicateRow]

end Mul

lemma trace_submatrix_succ {n : ℕ} [AddCommMonoid R]
    (M : Matrix (Fin n.succ) (Fin n.succ) R) :
    M 0 0 + trace (submatrix M Fin.succ Fin.succ) = trace M := by
  delta trace
  rw [← (finSuccEquiv n).symm.sum_comp]
  simp

section CommSemiring

variable [DecidableEq m] [CommSemiring R]

-- TODO(https://github.com/leanprover-community/mathlib4/issues/6607): fix elaboration so that the ascription isn't needed
theorem trace_units_conj (M : (Matrix m m R)ˣ) (N : Matrix m m R) :
    trace ((M : Matrix _ _ _) * N * (↑M⁻¹ : Matrix _ _ _)) = trace N := by
  rw [trace_mul_cycle, Units.inv_mul, one_mul]

/-- The trace is invariant under conjugation by a unit, variant of `Matrix.trace_units_conj`
with the inverse on the left. -/
-- TODO(https://github.com/leanprover-community/mathlib4/issues/6607): fix elaboration so that the ascription isn't needed
theorem trace_units_conj' (M : (Matrix m m R)ˣ) (N : Matrix m m R) :
    trace ((↑M⁻¹ : Matrix _ _ _) * N * (↑M : Matrix _ _ _)) = trace N :=
  trace_units_conj M⁻¹ N

end CommSemiring

section Fin

variable [AddCommMonoid R]

/-! ### Special cases for `Fin n` for low values of `n`
-/

@[simp]
theorem trace_fin_zero (A : Matrix (Fin 0) (Fin 0) R) : trace A = 0 :=
  rfl

theorem trace_fin_one (A : Matrix (Fin 1) (Fin 1) R) : trace A = A 0 0 :=
  add_zero _

theorem trace_fin_two (A : Matrix (Fin 2) (Fin 2) R) : trace A = A 0 0 + A 1 1 :=
  congr(_ + $(add_zero (A 1 1)))

theorem trace_fin_three (A : Matrix (Fin 3) (Fin 3) R) : trace A = A 0 0 + A 1 1 + A 2 2 := by
  rw [← add_zero (A 2 2), add_assoc]
  rfl

@[simp]
theorem trace_fin_one_of (a : R) : trace !![a] = a :=
  trace_fin_one _

@[simp]
theorem trace_fin_two_of (a b c d : R) : trace !![a, b; c, d] = a + d :=
  trace_fin_two _

@[simp]
theorem trace_fin_three_of (a b c d e f g h i : R) :
    trace !![a, b, c; d, e, f; g, h, i] = a + e + i :=
  trace_fin_three _

end Fin

section single

variable {m n : Type*} {R α : Type*} [DecidableEq m] [DecidableEq n]
variable [Fintype n] [AddCommMonoid α] (i j : n) (c : α)

@[simp]
theorem trace_single_eq_of_ne (h : i ≠ j) : trace (single i j c) = 0 := by
  simp [trace, h]

@[simp]
theorem trace_single_eq_same : trace (single i i c) = c := by
  simp [trace]

theorem trace_single_mul [NonUnitalNonAssocSemiring R] [Fintype m]
    (i : n) (j : m) (a : R) (x : Matrix m n R) :
    (single i j a * x).trace = a • x j i := by
  simp [trace, Matrix.mul_apply, single, ite_and]

theorem trace_mul_single [NonUnitalNonAssocSemiring R] [Fintype m]
    (x : Matrix m n R) (i : n) (j : m) (a : R) :
    (x * single i j a).trace = MulOpposite.op a • x j i := by
  simp [trace, Matrix.mul_apply, single, ite_and]

end single

theorem trace_surjective [AddCommMonoid R] [Nonempty n] :
    Function.Surjective (trace : Matrix n n R → R) := fun r ↦ by
  classical
  inhabit n
  exact ⟨single default default r, trace_single_eq_same default r⟩

/-- Matrices `A` and `B` are equal iff `(x * A).trace = (x * B).trace` for all `x`. -/
theorem ext_iff_trace_mul_left [NonAssocSemiring R] {A B : Matrix m n R} :
    A = B ↔ ∀ x, (x * A).trace = (x * B).trace := by
  refine ⟨fun h x => h ▸ rfl, fun h => ?_⟩
  ext i j
  classical
  simpa [trace_single_mul] using h (single j i (1 : R))

/-- Matrices `A` and `B` are equal iff `(A * x).trace = (B * x).trace` for all `x`. -/
theorem ext_iff_trace_mul_right [NonAssocSemiring R] {A B : Matrix m n R} :
    A = B ↔ ∀ x, (A * x).trace = (B * x).trace := by
  refine ⟨fun h x => h ▸ rfl, fun h => ?_⟩
  ext i j
  classical
  simpa [trace_mul_single] using h (single j i (1 : R))

/-- The ordered words in the noncommutative expansion of `(A + B)^p`.
The recursive list appends one of the two possible factors on the right, so
the order of factors is preserved. Every choice word is retained, including
repeated products that happen to be equal as matrices. -/
def orderedWordExpansion [DecidableEq n] [Semiring R]
    (A B : Matrix n n R) : ℕ → List (Matrix n n R)
  | 0 => [1]
  | p + 1 =>
      (orderedWordExpansion A B p).map (fun X => X * A) ++
      (orderedWordExpansion A B p).map (fun X => X * B)

private theorem list_sum_map_mul_right [Semiring R]
    (xs : List (Matrix n n R)) (A : Matrix n n R) :
    (xs.map (fun X => X * A)).sum = xs.sum * A := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]

/-- The list of ordered choice words sums to the corresponding power of a sum. -/
theorem sum_orderedWordExpansion [DecidableEq n] [Semiring R]
    (A B : Matrix n n R) (p : ℕ) :
    (orderedWordExpansion A B p).sum = (A + B) ^ p := by
  induction p with
  | zero => simp [orderedWordExpansion]
  | succ p ih =>
      simp only [orderedWordExpansion, List.sum_append,
        list_sum_map_mul_right, ih]
      rw [pow_succ, mul_add]

/-- Trace-level ordered expansion of a power of a sum of matrices.
The right-hand side is a list sum rather than a set or a sum over cyclic
classes, so word order and multiplicity are preserved exactly. -/
theorem trace_orderedWordExpansion [DecidableEq n] [Semiring R]
    (A B : Matrix n n R) (p : ℕ) :
    trace ((A + B) ^ p) =
      ((orderedWordExpansion A B p).map trace).sum := by
  rw [← sum_orderedWordExpansion A B p]
  exact trace_list_sum _

end Matrix
