/-
Copyright (c) 2021 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Eric Wieser
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.SimpleModule.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Rank of matrices

The rank of a matrix `A` is defined to be the rank of range of the linear map corresponding to `A`.
This definition does not depend on the choice of basis, see `Matrix.rank_eq_finrank_range_toLin`.

## Main declarations

* `Matrix.rank`: the rank of a matrix
* `Matrix.cRank`: the rank of a matrix as a cardinal
* `Matrix.eRank`: the rank of a matrix as a term in `ℕ∞`.

## Main results

* `Matrix.rank_eq_finrank_range_toLin`: the rank equals the dimension of the range of the
  corresponding linear map, and is therefore independent of the choice of bases.
* `Matrix.finrank_span_range_col`, `Matrix.finrank_span_range_row`: the rank equals the
  dimension of the space spanned by the columns (resp. rows).
* `Matrix.rank_transpose`: transposing a matrix does not change its rank.
* `Matrix.rank_mul_le`: the rank of `A * B` is at most the rank of `A` and at most the rank of `B`.
* `Matrix.rank_mul_eq_left_of_isUnit_det`, `Matrix.rank_mul_eq_right_of_isUnit_det`: multiplying by
  an invertible matrix does not change the rank.
* `Matrix.exists_rank_normal_form`: every square matrix over a field can be brought, by left and
  right multiplication by invertible matrices, into the block form `fromBlocks 1 0 0 0`, where the
  identity block has size equal to the rank of the matrix.
-/

@[expose] public section

open Matrix

namespace Matrix

open Module Cardinal Set Submodule

universe ul um um₀ un un₀ uo uR
variable {l : Type ul} {m : Type um} {m₀ : Type um₀} {n : Type un} {n₀ : Type un₀} {o : Type uo}
variable {R : Type uR}

section Infinite

variable [Semiring R]

/-- The rank of a matrix, defined as the dimension of its column space, as a cardinal. -/
noncomputable def cRank (A : Matrix m n R) : Cardinal := Module.rank R <| span R <| range A.col

@[simp]
theorem cRank_subsingleton [Subsingleton R] (A : Matrix m n R) : A.cRank = 1 :=
  rank_subsingleton _ _

lemma cRank_toNat_eq_finrank (A : Matrix m n R) :
    A.cRank.toNat = Module.finrank R (span R (range A.col)) := rfl

lemma lift_cRank_submatrix_le (A : Matrix m n R) (r : m₀ → m) (c : n₀ → n) :
    lift.{um} (A.submatrix r c).cRank ≤ lift.{um₀} A.cRank := by
  have h : ((A.submatrix r id).submatrix id c).cRank ≤ (A.submatrix r id).cRank :=
    Submodule.rank_mono <| span_mono <| by rintro _ ⟨x, rfl⟩; exact ⟨c x, rfl⟩
  refine (Cardinal.lift_monotone h).trans ?_
  let f : (m → R) →ₗ[R] (m₀ → R) := LinearMap.funLeft R R r
  have h_eq : Submodule.map f (span R (range A.col)) = span R (range (A.submatrix r id).col) := by
    rw [map_span, ← image_univ, image_image]
    aesop
  rw [cRank, ← h_eq]
  have hwin := lift_rank_map_le f (span R (range Aᵀ))
  simp_rw [← lift_umax] at hwin ⊢
  exact hwin

/-- A special case of `lift_cRank_submatrix_le` for when `m₀` and `m` are in the same universe. -/
lemma cRank_submatrix_le {m m₀ : Type um} (A : Matrix m n R) (r : m₀ → m) (c : n₀ → n) :
    (A.submatrix r c).cRank ≤ A.cRank := by
  simpa using lift_cRank_submatrix_le A r c

lemma cRank_le_card_height [StrongRankCondition R] [Fintype m] (A : Matrix m n R) :
    A.cRank ≤ Fintype.card m :=
  (Submodule.rank_le (span R (range Aᵀ))).trans <| by rw [rank_fun']

lemma cRank_le_card_width [StrongRankCondition R] [Fintype n] (A : Matrix m n R) :
    A.cRank ≤ Fintype.card n :=
  (rank_span_le ..).trans <| by simpa using Cardinal.mk_range_le_lift (f := A.col)

/-- The rank of a matrix, defined as the dimension of its column space, as a term in `ℕ∞`. -/
noncomputable def eRank (A : Matrix m n R) : ℕ∞ := A.cRank.toENat

@[simp] theorem toENat_cRank (A : Matrix m n R) : A.cRank.toENat = A.eRank := rfl

@[simp]
theorem eRank_subsingleton [Subsingleton R] (A : Matrix m n R) : A.eRank = 1 := by
  simp [← toENat_cRank]

lemma eRank_toNat_eq_finrank (A : Matrix m n R) :
    A.eRank.toNat = Module.finrank R (span R (range A.col)) :=
  toNat_toENat ..

lemma eRank_submatrix_le (A : Matrix m n R) (r : m₀ → m) (c : n₀ → n) :
    (A.submatrix r c).eRank ≤ A.eRank := by
  simpa using! OrderHom.mono (β := ℕ∞) Cardinal.toENat.toOrderHom <| lift_cRank_submatrix_le A r c

lemma eRank_le_card_width [StrongRankCondition R] (A : Matrix m n R) : A.eRank ≤ ENat.card n := by
  wlog hfin : Finite n
  · simp [ENat.card_eq_top.2 (by simpa using hfin)]
  have _ := Fintype.ofFinite n
  grw [ENat.card_eq_coe_fintype_card, ← toENat_cRank, toENat_le_natCast, cRank_le_card_width]

lemma eRank_le_card_height [StrongRankCondition R] (A : Matrix m n R) : A.eRank ≤ ENat.card m := by
  wlog hfin : Finite m
  · simp [ENat.card_eq_top.2 (by simpa using hfin)]
  have _ := Fintype.ofFinite m
  grw [ENat.card_eq_coe_fintype_card, ← toENat_cRank, toENat_le_natCast, cRank_le_card_height]

end Infinite

/-- The rank of a matrix is the rank of its image. -/
noncomputable def rank [Semiring R] (A : Matrix m n R) : ℕ :=
  A.cRank.toNat

@[simp]
theorem cRank_toNat_eq_rank [Semiring R] (A : Matrix m n R) : A.cRank.toNat = A.rank := rfl

@[simp]
theorem eRank_toNat_eq_rank [Semiring R] (A : Matrix m n R) : A.eRank.toNat = A.rank := rfl

/-- The rank of a matrix is the rank of the space spanned by its columns. -/
@[simp]
theorem finrank_span_range_col [Semiring R] (A : Matrix m n R) :
    finrank R (Submodule.span R (Set.range A.col)) = A.rank := rfl

@[deprecated (since := "2026-10-21")] alias rank_eq_finrank_span_cols := finrank_span_range_col

theorem finrank_range_mulVecLin [Fintype n] [CommSemiring R] (A : Matrix m n R) :
    finrank R A.mulVecLin.range = A.rank := by
  rw [range_mulVecLin, ← finrank_span_range_col]

@[simp]
theorem rank_subsingleton [Semiring R] [Subsingleton R] (A : Matrix m n R) : A.rank = 1 :=
  finrank_subsingleton

@[simp]
theorem cRank_one [Semiring R] [DecidableEq m] [StrongRankCondition R] :
    (cRank (1 : Matrix m m R)) = lift.{uR} #m := by
  have h : LinearIndependent R (1 : Matrix m m R).col := by
    simp [← diagonal_one', funext <| col_diagonal 1, Pi.linearIndependent_single_one]
  rw [cRank, rank_span h, ← lift_umax, ← Cardinal.mk_range_eq_of_injective h.injective, lift_id']

@[simp] theorem eRank_one [Semiring R] [DecidableEq m] [StrongRankCondition R] :
    (eRank (1 : Matrix m m R)) = ENat.card m := by
  simp [← toENat_cRank, Cardinal.toENat_mk]

@[simp]
theorem rank_one [Fintype n] [Semiring R] [DecidableEq n] [StrongRankCondition R] :
    rank (1 : Matrix n n R) = Fintype.card n := by
  simp [← eRank_toNat_eq_rank]

@[simp]
theorem cRank_zero {m n : Type*} [Semiring R] [Nontrivial R] : cRank (0 : Matrix m n R) = 0 := by
  obtain hn | hn := isEmpty_or_nonempty n
  · rw [cRank, range_eq_empty, span_empty, rank_bot]
  rw [cRank, col_zero, range_zero, span_zero_singleton, rank_bot]

@[simp]
theorem eRank_zero {m n : Type*} [Semiring R] [Nontrivial R] : eRank (0 : Matrix m n R) = 0 := by
  simp [← toENat_cRank]

@[simp]
theorem rank_zero [Semiring R] [Nontrivial R] : rank (0 : Matrix m n R) = 0 := by
  simp [← eRank_toNat_eq_rank]

theorem rank_le_card_width [Fintype n] [Semiring R] [StrongRankCondition R] (A : Matrix m n R) :
    A.rank ≤ Fintype.card n := by
  simpa using toNat_le_toNat A.cRank_le_card_width

theorem rank_le_width [Semiring R] [StrongRankCondition R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : A.rank ≤ n :=
  A.rank_le_card_width.trans (Fintype.card_fin n).le

theorem rank_mul_le_left [Fintype n] [Finite o] [CommSemiring R] [StrongRankCondition R]
    (A : Matrix m n R) (B : Matrix n o R) : (A * B).rank ≤ A.rank := by
  have := Fintype.ofFinite o
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, mulVecLin_mul]
  exact Cardinal.toNat_le_toNat (LinearMap.rank_comp_le_left ..) (rank_lt_aleph0 R _)

theorem rank_mul_le_right [Fintype n] [Finite o] [CommSemiring R] [StrongRankCondition R]
    (A : Matrix m n R) (B : Matrix n o R) : (A * B).rank ≤ B.rank := by
  have := Fintype.ofFinite o
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, mulVecLin_mul]
  exact finrank_le_finrank_of_rank_le_rank (LinearMap.lift_rank_comp_le_right _ _)
    (rank_lt_aleph0 _ _)

theorem rank_mul_le [Fintype n] [Finite o] [CommSemiring R] [StrongRankCondition R]
    (A : Matrix m n R) (B : Matrix n o R) : (A * B).rank ≤ min A.rank B.rank :=
  le_min (rank_mul_le_left _ _) (rank_mul_le_right _ _)

theorem rank_mul_ge [Fintype n] [Finite o] [CommRing R] [IsDomain R] (A : Matrix m n R)
    (B : Matrix n o R) : A.rank + B.rank ≤ (A * B).rank + Fintype.card n := by
  have := Fintype.ofFinite o
  have hker : finrank R (A.mulVecLin.comp B.mulVecLin).ker ≤
      finrank R A.mulVecLin.ker + finrank R B.mulVecLin.ker := by
    have H := B.mulVecLin.lift_rank_comap_le A.mulVecLin.ker
    simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at H
    exact_mod_cast H
  have hf := A.mulVecLin.finrank_range_add_finrank_ker
  have hg := B.mulVecLin.finrank_range_add_finrank_ker
  have hfg := (A.mulVecLin.comp B.mulVecLin).finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card] at hf hg hfg
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    mulVecLin_mul]
  lia

theorem rank_vecMulVec_le [Finite n] [CommSemiring R] [StrongRankCondition R] (w : m → R)
    (v : n → R) : (Matrix.vecMulVec w v).rank ≤ 1 := by
  rw [Matrix.vecMulVec_eq Unit]
  refine le_trans (rank_mul_le_left _ _) ?_
  exact rank_le_card_width _

theorem rank_unit [Fintype n] [DecidableEq n] [CommSemiring R] [StrongRankCondition R]
    (A : (Matrix n n R)ˣ) : (A : Matrix n n R).rank = Fintype.card n := by
  apply le_antisymm (rank_le_card_width (A : Matrix n n R)) _
  have := rank_mul_le_left (A : Matrix n n R) (↑A⁻¹ : Matrix n n R)
  rwa [← Units.val_mul, mul_inv_cancel, Units.val_one, rank_one] at this

theorem rank_of_isUnit [Fintype n] [DecidableEq n] [CommSemiring R] [StrongRankCondition R]
    (A : Matrix n n R) (h : IsUnit A) : A.rank = Fintype.card n := by
  obtain ⟨A, rfl⟩ := h
  exact rank_unit A

theorem rank_of_det_mem_nonZeroDivisors {R : Type*} [CommRing R] [Nontrivial R] [Fintype m]
    [DecidableEq m] {A : Matrix m m R} (hA : A.det ∈ nonZeroDivisors R) :
    A.rank = Fintype.card m := by
  rw [← finrank_range_mulVecLin,
    LinearMap.finrank_range_of_inj (mulVec_injective_of_det_mem_nonZeroDivisors hA),
    Module.finrank_eq_card_basis (Pi.basisFun R m)]

theorem cRank_of_det_mem_nonZeroDivisors [CommRing R] [Nontrivial R] [Fintype m] [DecidableEq m]
    {A : Matrix m m R} (hA : A.det ∈ nonZeroDivisors R) :
    A.cRank = Fintype.card m := by
  have hlt : A.cRank < ℵ₀ := (cRank_le_card_height A).trans_lt natCast_lt_aleph0
  rw [← cast_toNat_of_lt_aleph0 hlt, cRank_toNat_eq_rank, rank_of_det_mem_nonZeroDivisors hA]

theorem eRank_of_det_mem_nonZeroDivisors [CommRing R] [Nontrivial R] [Fintype m] [DecidableEq m]
    {A : Matrix m m R} (hA : A.det ∈ nonZeroDivisors R) :
    A.eRank = ENat.card m := by
  simp [← toENat_cRank, cRank_of_det_mem_nonZeroDivisors hA, ENat.card_eq_coe_fintype_card]

theorem rank_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] [Fintype m] [DecidableEq m]
    {A : Matrix m m R} (h : A.det ≠ 0) : A.rank = Fintype.card m :=
  rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h)

lemma rank_smul_of_mem_nonZeroDivisors {R : Type*} [CommRing R] [Finite n] {c : R}
    (B : Matrix m n R) (hc : c ∈ nonZeroDivisors R) : (c • B).rank = B.rank := by
  have := Fintype.ofFinite n
  have hc' : IsSMulRegular R c := isSMulRegular_iff_mem_nonZeroSMulDivisors.mpr hc.1
  have hreg : IsSMulRegular (m → R) c := IsSMulRegular.pi fun _ => hc'
  let f := LinearMap.lsmul R (m → R) c
  have hcomp : (c • B).mulVecLin = f.comp B.mulVecLin := by aesop
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, hcomp, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective f hreg _).finrank_eq.symm

lemma rank_mul_eq_left_of_det_mem_nonZeroDivisors {R : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (B : Matrix m n R) (hA : A.det ∈ nonZeroDivisors R) :
    (B * A).rank = B.rank := by
  nontriviality R
  refine le_antisymm (rank_mul_le_left B A) ?_
  have key : (B * A) * A.adjugate = A.det • B := by
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  calc B.rank = (A.det • B).rank := (rank_smul_of_mem_nonZeroDivisors B hA).symm
    _ = ((B * A) * A.adjugate).rank := by rw [key]
    _ ≤ (B * A).rank := rank_mul_le_left _ _

lemma rank_mul_eq_left_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (B : Matrix m n R) (h : A.det ≠ 0) : (B * A).rank = B.rank :=
  rank_mul_eq_left_of_det_mem_nonZeroDivisors A B (mem_nonZeroDivisors_of_ne_zero h)

/-- Right multiplying by an invertible matrix does not change the rank -/
@[simp]
lemma rank_mul_eq_left_of_isUnit_det [Fintype n] {R : Type*} [CommRing R] [DecidableEq n]
    (A : Matrix n n R) (B : Matrix m n R) (hA : IsUnit A.det) : (B * A).rank = B.rank :=
  rank_mul_eq_left_of_det_mem_nonZeroDivisors A B hA.mem_nonZeroDivisors

lemma rank_mul_eq_right_of_det_mem_nonZeroDivisors {R : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] [Finite n] (A : Matrix m m R) (B : Matrix m n R)
    (hA : A.det ∈ nonZeroDivisors R) : (A * B).rank = B.rank := by
  have := Fintype.ofFinite n
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, mulVecLin_mul, LinearMap.range_comp,
    ← (Submodule.equivMapOfInjective A.mulVecLin
      (mulVec_injective_of_det_mem_nonZeroDivisors hA) _).finrank_eq]

lemma rank_mul_eq_right_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] [Fintype m]
    [DecidableEq m] [Finite n] (A : Matrix m m R) (B : Matrix m n R) (h : A.det ≠ 0) :
    (A * B).rank = B.rank :=
  rank_mul_eq_right_of_det_mem_nonZeroDivisors A B (mem_nonZeroDivisors_of_ne_zero h)

/-- Left multiplying by an invertible matrix does not change the rank -/
@[simp]
lemma rank_mul_eq_right_of_isUnit_det {R : Type*} [CommRing R] [Fintype m] [Finite n]
    [DecidableEq m] (A : Matrix m m R) (B : Matrix m n R) (hA : IsUnit A.det) :
    (A * B).rank = B.rank :=
  rank_mul_eq_right_of_det_mem_nonZeroDivisors A B hA.mem_nonZeroDivisors

lemma rank_mul_eq_right_of_isLowerTriangular {R : Type*} [CommRing R] [IsDomain R] [Fintype m]
    [Finite n] [LinearOrder m] (A : Matrix m m R) (B : Matrix m n R)
    (hA : A.IsLowerTriangular) (hd : ∀ i, A.diag i ≠ 0) : (A * B).rank = B.rank :=
  rank_mul_eq_right_of_det_ne_zero _ _ (hA.det_ne_zero_iff.mpr hd)

lemma rank_mul_eq_right_of_isUpperTriangular {R : Type*} [CommRing R] [IsDomain R] [Fintype m]
    [LinearOrder m] [Finite n] (A : Matrix m m R) (B : Matrix m n R)
    (hA : A.IsUpperTriangular) (hd : ∀ i, A.diag i ≠ 0) : (A * B).rank = B.rank :=
  rank_mul_eq_right_of_det_ne_zero _ _ (hA.det_ne_zero_iff.mpr hd)

lemma rank_mul_eq_left_of_isLowerTriangular {R : Type*} [CommRing R] [IsDomain R] [Fintype n]
    [LinearOrder n] (A : Matrix n n R) (B : Matrix m n R)
    (hA : A.IsLowerTriangular) (hd : ∀ i, A.diag i ≠ 0) : (B * A).rank = B.rank :=
  rank_mul_eq_left_of_det_ne_zero _ _ (hA.det_ne_zero_iff.mpr hd)

lemma rank_mul_eq_left_of_isUpperTriangular {R : Type*} [CommRing R] [IsDomain R] [Fintype n]
    [LinearOrder n] (A : Matrix n n R) (B : Matrix m n R)
    (hA : A.IsUpperTriangular) (hd : ∀ i, A.diag i ≠ 0) : (B * A).rank = B.rank :=
  rank_mul_eq_left_of_det_ne_zero _ _ (hA.det_ne_zero_iff.mpr hd)

theorem rank_of_isLowerTriangular {R : Type*} [CommRing R] [IsDomain R] [Fintype m]
    [LinearOrder m] {A : Matrix m m R} (hA : A.IsLowerTriangular) (hd : ∀ i, A.diag i ≠ 0) :
    A.rank = Fintype.card m :=
  rank_of_det_ne_zero (hA.det_ne_zero_iff.mpr hd)

theorem rank_of_isUpperTriangular {R : Type*} [CommRing R] [IsDomain R] [Fintype m]
    [LinearOrder m] {A : Matrix m m R} (hA : A.IsUpperTriangular) (hd : ∀ i, A.diag i ≠ 0) :
    A.rank = Fintype.card m :=
  rank_of_det_ne_zero (hA.det_ne_zero_iff.mpr hd)

/-- Taking a subset of the rows and columns reduces the rank. -/
theorem rank_submatrix_le [CommSemiring R] [StrongRankCondition R] [Finite n] [Finite n₀]
    (A : Matrix m n R) (r : m₀ → m) (c : n₀ → n) : (A.submatrix r c).rank ≤ A.rank := by
  have := Module.Finite.span_of_finite R (Set.finite_range (A.submatrix r id).col)
  have := Fintype.ofFinite n
  calc
    _ = (((A.submatrix r id)ᵀᵀ.submatrix id c)ᵀᵀ).rank := by simp
    _ ≤ finrank R (span R (range (A.submatrix r id).col)) := by
      have := Fintype.ofFinite n₀
      rw [← finrank_range_mulVecLin, Matrix.mulVecLin_transpose, Matrix.transpose_submatrix,
        transpose_transpose, range_vecMulLinear, ← Matrix.transpose_submatrix, row_transpose]
      exact Submodule.finrank_mono (Submodule.span_mono (fun v ⟨j, hj⟩ => ⟨c j, hj⟩))
    _ = (A.submatrix r id)ᵀᵀ.rank := by
      rw [← finrank_range_mulVecLin, Matrix.mulVecLin_transpose, range_vecMulLinear]
      rfl
    _ = (A.submatrix r (Equiv.refl n)).rank := by simp
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, mulVecLin_submatrix,
    LinearMap.range_comp, LinearMap.range_comp,
    show LinearMap.funLeft R R (Equiv.refl n).symm = LinearEquiv.funCongrLeft R R
      (Equiv.refl n).symm from rfl, LinearEquiv.range, Submodule.map_top]
  exact Submodule.finrank_map_le _ _

theorem card_le_rank_of_det_submatrix_mem_nonZeroDivisors [CommRing R] [Nontrivial R]
    [Finite n] [Fintype l] [DecidableEq l] (A : Matrix m n R) {r : l → m} {c : l → n}
    (h : (A.submatrix r c).det ∈ nonZeroDivisors R) : Fintype.card l ≤ A.rank :=
  (rank_of_det_mem_nonZeroDivisors h).ge.trans (rank_submatrix_le ..)

theorem card_le_cRank_of_det_submatrix_mem_nonZeroDivisors [CommRing R] [Nontrivial R]
    [Fintype l] [DecidableEq l] (A : Matrix m n R) {r : l → m} {c : l → n}
    (h : (A.submatrix r c).det ∈ nonZeroDivisors R) : Fintype.card l ≤ A.cRank := by
  simpa [cRank_of_det_mem_nonZeroDivisors h] using (lift_cRank_submatrix_le A r c)

theorem card_le_eRank_of_det_submatrix_mem_nonZeroDivisors [CommRing R] [Nontrivial R]
    [Fintype l] [DecidableEq l] (A : Matrix m n R) {r : l → m} {c : l → n}
    (h : (A.submatrix r c).det ∈ nonZeroDivisors R) : ENat.card l ≤ A.eRank :=
  (eRank_of_det_mem_nonZeroDivisors h).ge.trans (eRank_submatrix_le ..)

theorem card_le_rank_of_det_submatrix_ne_zero [CommRing R] [IsDomain R]
    [Finite n] [Fintype l] [DecidableEq l] (A : Matrix m n R) {r : l → m} {c : l → n}
    (h : (A.submatrix r c).det ≠ 0) : Fintype.card l ≤ A.rank :=
  (rank_of_det_ne_zero h).ge.trans (rank_submatrix_le ..)

theorem card_le_cRank_of_det_submatrix_ne_zero [CommRing R] [IsDomain R]
    [Fintype l] [DecidableEq l] (A : Matrix m n R) {r : l → m} {c : l → n}
    (h : (A.submatrix r c).det ≠ 0) : Fintype.card l ≤ A.cRank :=
  A.card_le_cRank_of_det_submatrix_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h)

theorem card_le_eRank_of_det_submatrix_ne_zero [CommRing R] [IsDomain R]
    [Fintype l] [DecidableEq l] (A : Matrix m n R) {r : l → m} {c : l → n}
    (h : (A.submatrix r c).det ≠ 0) : ENat.card l ≤ A.eRank :=
  A.card_le_eRank_of_det_submatrix_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h)

theorem card_le_rank_of_isLowerTriangular [CommRing R] [IsDomain R] [Finite n]
    [Fintype l] [LinearOrder l] (A : Matrix m n R) {r : l → m} {c : l → n}
    (htri : (A.submatrix r c).IsLowerTriangular) (hdiag : ∀ k, A (r k) (c k) ≠ 0) :
    Fintype.card l ≤ A.rank :=
  (rank_of_isLowerTriangular htri hdiag).ge.trans (rank_submatrix_le ..)

theorem card_le_rank_of_isUpperTriangular [CommRing R] [IsDomain R] [Finite n]
    [Fintype l] [LinearOrder l] (A : Matrix m n R) {r : l → m} {c : l → n}
    (htri : (A.submatrix r c).IsUpperTriangular) (hdiag : ∀ k, A (r k) (c k) ≠ 0) :
    Fintype.card l ≤ A.rank :=
  (rank_of_isUpperTriangular htri hdiag).ge.trans (rank_submatrix_le ..)

theorem card_le_cRank_of_isLowerTriangular [CommRing R] [IsDomain R] [Fintype l] [LinearOrder l]
    (A : Matrix m n R) {r : l → m} {c : l → n}
    (htri : (A.submatrix r c).IsLowerTriangular) (hdiag : ∀ k, A (r k) (c k) ≠ 0) :
    Fintype.card l ≤ A.cRank :=
  A.card_le_cRank_of_det_submatrix_ne_zero (htri.det_ne_zero_iff.mpr hdiag)

theorem card_le_eRank_of_isLowerTriangular [CommRing R] [IsDomain R] [Finite l] [LinearOrder l]
    (A : Matrix m n R) {r : l → m} {c : l → n}
    (htri : (A.submatrix r c).IsLowerTriangular) (hdiag : ∀ k, A (r k) (c k) ≠ 0) :
    ENat.card l ≤ A.eRank := by
  have := Fintype.ofFinite l
  exact A.card_le_eRank_of_det_submatrix_ne_zero (htri.det_ne_zero_iff.mpr hdiag)

theorem card_le_cRank_of_isUpperTriangular [CommRing R] [IsDomain R] [Fintype l] [LinearOrder l]
    (A : Matrix m n R) {r : l → m} {c : l → n}
    (htri : (A.submatrix r c).IsUpperTriangular) (hdiag : ∀ k, A (r k) (c k) ≠ 0) :
    (Fintype.card l : Cardinal) ≤ A.cRank :=
  A.card_le_cRank_of_det_submatrix_ne_zero (htri.det_ne_zero_iff.mpr hdiag)

theorem card_le_eRank_of_isUpperTriangular [CommRing R] [IsDomain R] [Finite l] [LinearOrder l]
    (A : Matrix m n R) {r : l → m} {c : l → n}
    (htri : (A.submatrix r c).IsUpperTriangular) (hdiag : ∀ k, A (r k) (c k) ≠ 0) :
    ENat.card l ≤ A.eRank := by
  have := Fintype.ofFinite l
  exact A.card_le_eRank_of_det_submatrix_ne_zero (htri.det_ne_zero_iff.mpr hdiag)

@[simp]
theorem lift_cRank_submatrix {n : Type un} [Semiring R] (A : Matrix m n R) (em : m₀ ≃ m)
    (en : n₀ ≃ n) : lift.{um} (cRank (A.submatrix em en)) = lift.{um₀} (cRank A) :=
  (A.lift_cRank_submatrix_le em en).antisymm
    <| by simpa using ((A.reindex em.symm en.symm).lift_cRank_submatrix_le em.symm en.symm)

/-- A special case of `lift_cRank_submatrix` for when the row types are in the same universe. -/
@[simp]
theorem cRank_submatrix {m₀ : Type um} {n : Type un} [Semiring R] (A : Matrix m n R) (em : m₀ ≃ m)
    (en : n₀ ≃ n) : cRank (A.submatrix em en) = cRank A := by
  simpa [-lift_cRank_submatrix] using A.lift_cRank_submatrix em en

@[simp]
theorem eRank_submatrix {n : Type un} [Semiring R] (A : Matrix m n R) (em : m₀ ≃ m) (en : n₀ ≃ n) :
    eRank (A.submatrix em en) = eRank A := by
  simpa [-lift_cRank_submatrix] using! congr(Cardinal.toENat $(A.lift_cRank_submatrix em en))

@[simp]
theorem rank_submatrix [Semiring R] (A : Matrix m n R) (em : m₀ ≃ m) (en : n₀ ≃ n) :
    rank (A.submatrix em en) = rank A := by
  simp [← eRank_toNat_eq_rank, eRank_submatrix]

theorem lift_cRank_reindex {n : Type un} [Semiring R] (A : Matrix m n R) (em : m ≃ m₀)
    (en : n ≃ n₀) : lift.{um} (cRank (A.reindex em en)) = lift.{um₀} (cRank A) :=
  lift_cRank_submatrix ..

/-- A special case of `lift_cRank_reindex` for when the row types are in the same universe. -/
theorem cRank_reindex {m₀ : Type um} {n : Type un} [Semiring R] (A : Matrix m n R) (em : m ≃ m₀)
    (en : n ≃ n₀) : cRank (A.reindex em en) = cRank A :=
  cRank_submatrix ..

theorem eRank_reindex {m₀ : Type um₀} {n : Type un} [Semiring R] (A : Matrix m n R) (em : m ≃ m₀)
    (en : n ≃ n₀) : eRank (A.reindex em en) = eRank A :=
  eRank_submatrix ..

theorem rank_reindex [Semiring R] (em : m ≃ m₀) (en : n ≃ n₀) (A : Matrix m n R) :
    rank (A.reindex em en) = rank A :=
  rank_submatrix ..

/-- The rank of a matrix equals the dimension of the range of the corresponding linear map,
and is therefore independent of the choice of bases. -/
theorem rank_eq_finrank_range_toLin [Fintype n] [Finite m] [DecidableEq n] {M₁ M₂ : Type*}
    [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R M₁] [Module R M₂]
    (A : Matrix m n R) (v₁ : Basis m R M₁) (v₂ : Basis n R M₂) :
    A.rank = finrank R (LinearMap.range (toLin v₂ v₁ A)) := by
  cases nonempty_fintype m
  let e₁ := (Pi.basisFun R m).equiv v₁ (Equiv.refl _)
  let e₂ := (Pi.basisFun R n).equiv v₂ (Equiv.refl _)
  refine LinearEquiv.finrank_eq (e₁.ofSubmodules _ _ ?_)
  rw [← range_mulVecLin, ← LinearMap.range_comp,
    ← LinearMap.range_comp_of_range_eq_top (toLin v₂ v₁ A) e₂.range]
  congr 1
  apply LinearMap.pi_ext'
  rintro i
  apply LinearMap.ext_ring
  have aux₁ := toLin_self (Pi.basisFun R n) (Pi.basisFun R m) A i
  have aux₂ := Basis.equiv_apply (Pi.basisFun R n) i v₂
  rw [toLin_eq_toLin', toLin'_apply'] at aux₁
  rw [Pi.basisFun_apply] at aux₁ aux₂
  simp only [e₁, e₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Equiv.refl_apply,
    aux₁, aux₂, LinearMap.coe_single, toLin_self, map_sum, map_smul, Basis.equiv_apply]

theorem rank_le_card_height [Fintype m] [Semiring R] [StrongRankCondition R]
    (A : Matrix m n R) : A.rank ≤ Fintype.card m :=
  (Submodule.finrank_le _).trans (finrank_pi R).le

theorem rank_le_height [Semiring R] [StrongRankCondition R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : A.rank ≤ m :=
  A.rank_le_card_height.trans (Fintype.card_fin m).le

/-- The rank of a matrix is at most the size of any finset containing all its nonzero rows. -/
theorem rank_le_card_of_support_subset [Finite n] [CommSemiring R] [StrongRankCondition R]
    (A : Matrix m n R) (s : Finset m) (hz : Function.support A.row ⊆ s) : A.rank ≤ s.card := by
  rw [Function.support_subset_iff'] at hz
  classical
  set B : Matrix m {x // x ∈ s} R := Matrix.of fun i a => if (a : m) = i then 1 else 0 with hBdef
  have hB : B * A.submatrix Subtype.val id = A := by
    ext i j
    simp only [hBdef, Matrix.mul_apply, of_apply, submatrix_apply, id_eq]
    by_cases hi : i ∈ s
    · rw [Fintype.sum_eq_single (⟨i, hi⟩ : {x // x ∈ s})
        fun a ha => by rw [ite_eq_right fun he => ha (Subtype.ext he), zero_mul],
        ite_eq_left rfl, one_mul]
    · have h0 : A i = 0 := hz i hi
      aesop
  calc A.rank = (B * A.submatrix Subtype.val id).rank := by rw [hB]
    _ ≤ (A.submatrix Subtype.val id).rank := rank_mul_le_right _ _
    _ ≤ Fintype.card {x // x ∈ s} := rank_le_card_height _
    _ = s.card := Fintype.card_coe s

section Field

variable [Field R]

/-- The rank of a diagonal matrix is the count of non-zero elements on its main diagonal -/
theorem rank_diagonal [Fintype m] [DecidableEq m] [DecidableEq R] (w : m → R) :
    (diagonal w).rank = Fintype.card {i // (w i) ≠ 0} := by
  rw [← finrank_range_mulVecLin, Module.finrank, ← LinearMap.rank,
    LinearMap.rank_diagonal, Cardinal.toNat_natCast]

open TransvectionStruct in
/-- Every square matrix over a field can be brought, by left and right multiplication by
invertible matrices, into the block form `fromBlocks 1 0 0 0`, where the identity block has size
equal to the rank of the matrix. -/
theorem exists_rank_normal_form [Fintype m] [DecidableEq m] (M : Matrix m m R) :
    ∃ (V U : Matrix m m R) (e : m ≃ Fin M.rank ⊕ Fin (Fintype.card m - M.rank)),
      IsUnit V ∧ IsUnit U ∧
      V * M * U = (fromBlocks 1 0 0 0).submatrix e e := by
  classical
  obtain ⟨L, L', D, hM0⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  set E := fun i ↦ if D i = 0 then 1 else (D i)⁻¹ with E_def
  set s : Finset m := .filter (fun i ↦ D i ≠ 0) .univ with s_def
  set V := diagonal E * (L.reverse.map (toMatrix ∘ .inv)).prod with V_def
  set U := (L'.reverse.map (toMatrix ∘ .inv)).prod with U_def
  have hUdet : IsUnit U.det := (isUnit_iff_isUnit_det _).1 <| isUnit_prod_comp_inverse _
  have hVdet : IsUnit V.det := by
    rw [V_def, det_mul, det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 (by grind)) |>.mul <|
      (isUnit_iff_isUnit_det _).1 (isUnit_prod_comp_inverse _)
  have hM : V * M * U = diagonal (fun i ↦ if i ∈ s then 1 else 0) := by
    rw [V_def, U_def, hM0, mul_assoc, mul_assoc _ (L'.map _).prod, prod_mul_reverse_inv_prod,
      mul_one, ← mul_assoc, mul_assoc _ (L.reverse.map _).prod, reverse_inv_prod_mul_prod, mul_one]
    ext
    simp only [E_def, mul_diagonal, diagonal_apply, ite_mul, one_mul, zero_mul, s_def,
      Finset.mem_filter, Finset.mem_univ, true_and, ite_not]
    split_ifs with h1 h2 <;> first | rw [← h1, h2] | rw [← h1, inv_mul_cancel₀ h2] | rfl
  have hs : s.card = M.rank := by
    simp [← rank_mul_eq_right_of_isUnit_det V M hVdet, ← rank_mul_eq_left_of_isUnit_det U (V * M)
      hUdet, hM, rank_diagonal]
  set e : m ≃ Fin M.rank ⊕ Fin (Fintype.card m - M.rank) :=
    (Equiv.sumCompl (· ∈ s)).symm.trans <| (Finset.equivFinOfCardEq hs).sumCongr <|
      Fintype.equivFinOfCardEq <| by rw [Fintype.card_subtype_compl, Fintype.card_coe, hs] with he
  refine ⟨V, U, e, (isUnit_iff_isUnit_det _).2 hVdet, isUnit_prod_comp_inverse _, ?_⟩
  rw [hM, ← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv]
  refine congrArg _ (funext fun i ↦ ?_)
  split_ifs with hi <;> simp [he, hi]

theorem cRank_diagonal [DecidableEq m] (w : m → R) :
    (diagonal w).cRank = lift.{uR} #{i // (w i) ≠ 0} := by
  classical
  set w' : {i // (w i) ≠ 0} → _ := fun i ↦ (diagonal w) i
  have h : LinearIndependent R w' := by
    have hli' := Pi.linearIndependent_single_of_ne_zero (R := R)
      (v := fun i : m ↦ if w i = 0 then (1 : R) else w i) (by simp [ite_eq_iff'])
    convert hli'.comp Subtype.val Subtype.val_injective
    ext ⟨j, hj⟩ k
    simp [w', diagonal, hj, Pi.single_apply, eq_comm]
  have hrw : insert 0 (range (diagonal w).col) = insert 0 (range w') := by
    suffices ∀ a, diagonal w a = 0 ∨ ∃ b, w b ≠ 0 ∧ diagonal w b = diagonal w a by
      ext
      simp_rw [← row_transpose, diagonal_transpose, mem_insert_iff, mem_range, Subtype.exists,
        row_apply']
      grind only
    simp_rw [or_iff_not_imp_right, not_exists, not_and, not_imp_not]
    simp +contextual [funext_iff, diagonal]
  rw [cRank, ← span_insert_zero, hrw, span_insert_zero, rank_span h,
    ← lift_umax, ← Cardinal.mk_range_eq_of_injective h.injective, lift_id']

theorem eRank_diagonal [DecidableEq m] (w : m → R) :
    (diagonal w).eRank = {i | (w i) ≠ 0}.encard := by
  simp [← toENat_cRank, cRank_diagonal, encard_ofPred]

end Field

/-! ### Lemmas about transpose and conjugate transpose

This section contains lemmas about the rank of `Matrix.transpose` and `Matrix.conjTranspose`.

Unfortunately the proofs are essentially duplicated between the two; `ℚ` is a linearly-ordered ring
but can't be a star-ordered ring, while `ℂ` is star-ordered (with `open ComplexOrder`) but
not linearly ordered. For now we don't prove the transpose case for `ℂ`.

TODO: the lemmas `Matrix.rank_transpose` and `Matrix.rank_conjTranspose` current follow a short
proof that is a simple consequence of `Matrix.rank_transpose_mul_self` and
`Matrix.rank_conjTranspose_mul_self`. This proof pulls in unnecessary assumptions on `R`, and should
be replaced with a proof that uses Gaussian reduction or argues via linear combinations.
-/

section StarOrderedField

variable [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

theorem ker_mulVecLin_conjTranspose_mul_self [Fintype n] [Fintype m] (A : Matrix m n R) :
    LinearMap.ker (Aᴴ * A).mulVecLin = LinearMap.ker (mulVecLin A) := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, conjTranspose_mul_self_mulVec_eq_zero]

theorem rank_conjTranspose_mul_self [Fintype m] [Finite n] (A : Matrix m n R) :
    (Aᴴ * A).rank = A.rank := by
  have := Fintype.ofFinite n
  simp_rw [← finrank_range_mulVecLin]
  refine add_left_injective (finrank R (LinearMap.ker (mulVecLin A))) ?_
  trans finrank R { x // x ∈ LinearMap.range (mulVecLin (Aᴴ * A)) } +
    finrank R { x // x ∈ LinearMap.ker (mulVecLin (Aᴴ * A)) }
  · rw [ker_mulVecLin_conjTranspose_mul_self]
  · simp only [LinearMap.finrank_range_add_finrank_ker]

-- this follows the proof here https://math.stackexchange.com/a/81903/1896
/-- TODO: prove this in greater generality. -/
@[simp]
theorem rank_conjTranspose [Finite m] [Finite n] (A : Matrix m n R) : Aᴴ.rank = A.rank :=
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  le_antisymm
    (((rank_conjTranspose_mul_self _).symm.trans_le <| rank_mul_le_left _ _).trans_eq <|
      congr_arg _ <| conjTranspose_conjTranspose _)
    ((rank_conjTranspose_mul_self _).symm.trans_le <| rank_mul_le_left _ _)

@[simp]
theorem rank_self_mul_conjTranspose [Finite m] [Fintype n] (A : Matrix m n R) :
    (A * Aᴴ).rank = A.rank := by
  simpa only [rank_conjTranspose, conjTranspose_conjTranspose] using rank_conjTranspose_mul_self Aᴴ

end StarOrderedField

section LinearOrderedField

variable [Fintype m] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem ker_mulVecLin_transpose_mul_self [Fintype n] (A : Matrix m n R) :
    LinearMap.ker (Aᵀ * A).mulVecLin = LinearMap.ker (mulVecLin A) := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
  constructor
  · intro h
    replace h := congr(dotProduct x $h)
    rwa [dotProduct_mulVec, dotProduct_zero, vecMul_transpose, dotProduct_self_eq_zero] at h
  · intro h
    rw [h, mulVec_zero]

theorem rank_transpose_mul_self [Finite n] (A : Matrix m n R) : (Aᵀ * A).rank = A.rank := by
  have := Fintype.ofFinite n
  simp_rw [← finrank_range_mulVecLin]
  refine add_left_injective (finrank R <| LinearMap.ker A.mulVecLin) ?_
  trans finrank R { x // x ∈ LinearMap.range (mulVecLin (Aᵀ * A)) } +
    finrank R { x // x ∈ LinearMap.ker (mulVecLin (Aᵀ * A)) }
  · rw [ker_mulVecLin_transpose_mul_self]
  · simp only [LinearMap.finrank_range_add_finrank_ker]

end LinearOrderedField

@[simp]
theorem rank_transpose [Field R] [Finite m] [Finite n] (A : Matrix m n R) : Aᵀ.rank = A.rank := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  classical
  rw [Aᵀ.rank_eq_finrank_range_toLin (Pi.basisFun R n).dualBasis (Pi.basisFun R m).dualBasis,
    toLin_transpose, ← LinearMap.dualMap_def, LinearMap.finrank_range_dualMap_eq_finrank_range,
    toLin_eq_toLin', toLin'_apply', ← finrank_range_mulVecLin]

@[simp]
theorem rank_self_mul_transpose [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Finite m]
    [Fintype n] (A : Matrix m n R) : (A * Aᵀ).rank = A.rank := by
  simpa only [rank_transpose, transpose_transpose] using rank_transpose_mul_self Aᵀ

/-- The rank of a matrix is the rank of the space spanned by its rows. -/
theorem finrank_span_range_row [Field R] [Finite m] [Finite n] (A : Matrix m n R) :
    finrank R (Submodule.span R (Set.range A.row)) = A.rank := by
  cases nonempty_fintype m
  rw [← rank_transpose, ← finrank_span_range_col, col_transpose]

@[deprecated finrank_span_range_row +typeChanged (since := "2026-11-16")]
theorem rank_eq_finrank_span_row [Field R] [Finite m] [Finite n] (A : Matrix m n R) :
    A.rank = finrank R (Submodule.span R (Set.range A.row)) :=
  A.finrank_span_range_row.symm

theorem _root_.LinearIndependent.rank_matrix [Field R] [Fintype m] [Finite n]
    {M : Matrix m n R} (h : LinearIndependent R M.row) : M.rank = Fintype.card m := by
  rw [← finrank_span_range_row, linearIndependent_iff_card_eq_finrank_span.mp h, Set.finrank]

/-- `M.mulVec` is surjective iff `M` has full row rank. -/
theorem mulVec_surjective_iff_rank_eq_card [Fintype n] [Field R] [Fintype m] {M : Matrix m n R} :
    M.mulVec.Surjective ↔ M.rank = Fintype.card m := by
  rw [← coe_mulVecLin, ← LinearMap.range_eq_top, ← finrank_range_mulVecLin, ← Module.finrank_pi R]
  exact ⟨fun h ↦ by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

/-- A matrix over a semisimple ring with linearly independent rows has surjective `mulVec`. -/
theorem _root_.LinearIndependent.mulVec_surjective [Fintype n] [Ring R] [IsSemisimpleRing R]
    {M : Matrix m n R} (h : LinearIndependent R M.row) : M.mulVec.Surjective := by
  nontriviality R using M.mulVec.surjective_to_subsingleton
  have := @Fintype.ofFinite m h.finite_of_isNoetherian
  classical
  have ⟨f, hf⟩ := IsSemisimpleModule.extension_property M.toLinearMapRight'
    (vecMul_injective_iff.mpr h) .id
  have : M * f.toMatrixRight' = 1 := toLinearMapRight'.injective <| by simpa using hf
  exact fun v ↦ ⟨f.toMatrixRight' *ᵥ v, by simp [this]⟩

/-- `M.vecMul` is surjective iff `M` has full column rank. -/
theorem vecMul_surjective_iff_rank_eq_card [Fintype n] [Field R] [Fintype m] {M : Matrix m n R} :
    M.vecMul.Surjective ↔ M.rank = Fintype.card n := by
  simp [← mulVec_transpose, mulVec_surjective_iff_rank_eq_card]

/-- A matrix with linearly independent columns has surjective `vecMul`. -/
theorem _root_.LinearIndependent.vecMul_surjective [CommRing R] [IsSemisimpleRing R]
    [Fintype m] {M : Matrix m n R} (h : LinearIndependent R M.col) : M.vecMul.Surjective := by
  rw [← row_transpose] at h
  simpa [← mulVec_transpose] using h.mulVec_surjective

lemma rank_add_rank_le_card_of_mul_eq_zero [Field R] [Finite l] [Fintype m] [Finite n]
    {A : Matrix l m R} {B : Matrix m n R} (hAB : A * B = 0) : A.rank + B.rank ≤ Fintype.card m := by
  have := Fintype.ofFinite n
  classical
  let el : Basis l R (l → R) := Pi.basisFun R l
  let em : Basis m R (m → R) := Pi.basisFun R m
  let en : Basis n R (n → R) := Pi.basisFun R n
  rw [Matrix.rank_eq_finrank_range_toLin A el em,
      Matrix.rank_eq_finrank_range_toLin B em en,
      ← Module.finrank_fintype_fun_eq_card R,
      ← LinearMap.finrank_range_add_finrank_ker (Matrix.toLin em el A),
      add_le_add_iff_left]
  apply Submodule.finrank_mono
  rw [LinearMap.range_le_ker_iff, ← Matrix.toLin_mul, hAB, map_zero]

end Matrix

set_option backward.isDefEq.respectTransparency false in
-- TODO: generalize to `cRank` then deprecate
theorem Matrix.rank_vecMulVec.{u} {K m n : Type u} [CommRing K] [Fintype n]
    (w : m → K) (v : n → K) : (Matrix.vecMulVec w v).mulVecLin.rank ≤ 1 := by
  nontriviality K
  rw [Matrix.vecMulVec_eq (Fin 1), Matrix.mulVecLin_mul]
  refine le_trans (LinearMap.rank_comp_le_left _ _) ?_
  refine (LinearMap.rank_le_domain _).trans_eq ?_
  rw [rank_fun', Fintype.card_ofSubsingleton, Nat.cast_one]
