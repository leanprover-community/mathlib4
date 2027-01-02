/-
Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Eric Wieser
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Matrices as a normed space

In this file we provide the following non-instances for norms on matrices:

* The elementwise norm (with `open scoped Matrix.Norms.Elementwise`):

  * `Matrix.seminormedAddCommGroup`
  * `Matrix.normedAddCommGroup`
  * `Matrix.normedSpace`
  * `Matrix.isBoundedSMul`
  * `Matrix.normSMulClass`
* The Frobenius norm (with `open scoped Matrix.Norms.Frobenius`):

  * `Matrix.frobeniusSeminormedAddCommGroup`
  * `Matrix.frobeniusNormedAddCommGroup`
  * `Matrix.frobeniusNormedSpace`
  * `Matrix.frobeniusNormedRing`
  * `Matrix.frobeniusNormedAlgebra`
  * `Matrix.frobeniusIsBoundedSMul`
  * `Matrix.frobeniusNormSMulClass`

* The $`L^\infty` operator norm (with `open scoped Matrix.Norms.Operator`):

  * `Matrix.linftyOpSeminormedAddCommGroup`
  * `Matrix.linftyOpNormedAddCommGroup`
  * `Matrix.linftyOpNormedSpace`
  * `Matrix.linftyOpIsBoundedSMul`
  * `Matrix.linftyOpNormSMulClass`
  * `Matrix.linftyOpNonUnitalSemiNormedRing`
  * `Matrix.linftyOpSemiNormedRing`
  * `Matrix.linftyOpNonUnitalNormedRing`
  * `Matrix.linftyOpNormedRing`
  * `Matrix.linftyOpNormedAlgebra`

These are not declared as instances because there are several natural choices for defining the norm
of a matrix.

We also show:

* `Matrix.norm_le_linfty_opNorm`
* `Matrix.linfty_opNorm_le_card_nsmul_norm`
* `Matrix.norm_le_frobenius_norm`
* `Matrix.frobenius_norm_le_sqrt_card_mul_norm`
* `Matrix.linfty_opNorm_le_sqrt_card_mul_frobenius_norm`
* `Matrix.frobenius_norm_le_sqrt_card_mul_linfty_opNorm`

The norm induced by the identification of `Matrix m n 𝕜` with
`EuclideanSpace n 𝕜 →L[𝕜] EuclideanSpace m 𝕜` (i.e., the ℓ² operator norm) can be found in
`Mathlib/Analysis/CStarAlgebra/Matrix.lean` and `open scoped Matrix.Norms.L2Operator`.
It is separated to avoid extraneous imports in this file.
-/

@[expose] public section

noncomputable section

open WithLp
open scoped NNReal

namespace Matrix

variable {R l m n α β ι : Type*} [Fintype l] [Fintype m] [Fintype n] [Unique ι]

/-! ## The elementwise supremum norm -/

section LinfLinf

section SeminormedAddCommGroup

variable [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]

/-- Seminormed group instance (using sup norm of sup norm) for matrices over a seminormed group. Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible]
protected def seminormedAddCommGroup : SeminormedAddCommGroup (Matrix m n α) :=
  fast_instance% Pi.seminormedAddCommGroup

attribute [local instance] Matrix.seminormedAddCommGroup

theorem norm_def (A : Matrix m n α) : ‖A‖ = ‖fun i j => A i j‖ := rfl

/-- The norm of a matrix is the sup of the sup of the nnNorm of the entries -/
lemma norm_eq_sup_sup_nnNorm (A : Matrix m n α) :
    ‖A‖ = Finset.sup Finset.univ fun i ↦ Finset.sup Finset.univ fun j ↦ ‖A i j‖₊ := by
  simp_rw [Matrix.norm_def, Pi.norm_def, Pi.nnNorm_def]

@[deprecated (since := "2026-10-31")] alias norm_eq_sup_sup_nnnorm := norm_eq_sup_sup_nnNorm

theorem nnNorm_def (A : Matrix m n α) : ‖A‖₊ = ‖fun i j => A i j‖₊ := rfl

@[deprecated (since := "2026-10-31")] alias nnnorm_def := nnNorm_def

theorem norm_le_iff {r : ℝ} (hr : 0 ≤ r) {A : Matrix m n α} : ‖A‖ ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r := by
  simp_rw [norm_def, pi_norm_le_iff_of_nonneg hr]

theorem nnNorm_le_iff {r : ℝ≥0} {A : Matrix m n α} : ‖A‖₊ ≤ r ↔ ∀ i j, ‖A i j‖₊ ≤ r := by
  simp_rw [nnNorm_def, pi_nnNorm_le_iff]

@[deprecated (since := "2026-10-31")] alias nnnorm_le_iff := nnNorm_le_iff

theorem norm_lt_iff {r : ℝ} (hr : 0 < r) {A : Matrix m n α} : ‖A‖ < r ↔ ∀ i j, ‖A i j‖ < r := by
  simp_rw [norm_def, pi_norm_lt_iff hr]

theorem nnNorm_lt_iff {r : ℝ≥0} (hr : 0 < r) {A : Matrix m n α} :
    ‖A‖₊ < r ↔ ∀ i j, ‖A i j‖₊ < r := by
  simp_rw [nnNorm_def, pi_nnNorm_lt_iff hr]

@[deprecated (since := "2026-10-31")] alias nnnorm_lt_iff := nnNorm_lt_iff

theorem norm_apply_le_norm (A : Matrix m n α) {i : m} {j : n} : ‖A i j‖ ≤ ‖A‖ :=
  (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)

@[deprecated (since := "2026-10-19")] alias norm_entry_le_entrywise_sup_norm := norm_apply_le_norm

theorem nnNorm_apply_le_nnNorm (A : Matrix m n α) {i : m} {j : n} : ‖A i j‖₊ ≤ ‖A‖₊ :=
  (nnNorm_le_pi_nnNorm (A i) j).trans (nnNorm_le_pi_nnNorm A i)

@[deprecated (since := "2026-10-31")] alias nnnorm_apply_le_nnnorm := nnNorm_apply_le_nnNorm

@[deprecated (since := "2026-10-19")]
alias nnnorm_entry_le_entrywise_sup_nnnorm := nnNorm_apply_le_nnNorm

@[simp]
theorem nnNorm_map_eq (A : Matrix m n α) (f : α → β) (hf : ∀ a, ‖f a‖₊ = ‖a‖₊) :
    ‖A.map f‖₊ = ‖A‖₊ := by
  simp only [nnNorm_def, Pi.nnNorm_def, Matrix.map_apply, hf]

@[deprecated (since := "2026-10-31")] alias nnnorm_map_eq := nnNorm_map_eq

@[simp]
theorem norm_map_eq (A : Matrix m n α) (f : α → β) (hf : ∀ a, ‖f a‖ = ‖a‖) : ‖A.map f‖ = ‖A‖ :=
  congr($(nnNorm_map_eq A f fun a => Nonneg.ext <| hf a))

@[simp]
theorem nnNorm_transpose (A : Matrix m n α) : ‖Aᵀ‖₊ = ‖A‖₊ :=
  Finset.sup_comm _ _ _

@[deprecated (since := "2026-10-31")] alias nnnorm_transpose := nnNorm_transpose

@[simp]
theorem norm_transpose (A : Matrix m n α) : ‖Aᵀ‖ = ‖A‖ :=
  congr($(nnNorm_transpose A))

@[simp]
theorem nnNorm_conjTranspose [Star α] [StarAddMonoid α] [NormedStarGroup α] (A : Matrix m n α) :
    ‖Aᴴ‖₊ = ‖A‖₊ :=
  (nnNorm_map_eq _ _ nnNorm_star).trans A.nnNorm_transpose

@[deprecated (since := "2026-10-31")] alias nnnorm_conjTranspose := nnNorm_conjTranspose

@[simp]
theorem norm_conjTranspose [Star α] [StarAddMonoid α] [NormedStarGroup α] (A : Matrix m n α) :
    ‖Aᴴ‖ = ‖A‖ :=
  congr($(nnNorm_conjTranspose A))

instance [Star α] [StarAddMonoid α] [NormedStarGroup α] : NormedStarGroup (Matrix m m α) :=
  ⟨(le_of_eq <| norm_conjTranspose ·)⟩

@[simp]
theorem nnNorm_replicateCol (v : m → α) : ‖replicateCol ι v‖₊ = ‖v‖₊ := by
  simp [nnNorm_def, Pi.nnNorm_def]

@[deprecated (since := "2026-10-31")] alias nnnorm_replicateCol := nnNorm_replicateCol

@[simp]
theorem norm_replicateCol (v : m → α) : ‖replicateCol ι v‖ = ‖v‖ :=
  congr($(nnNorm_replicateCol v))

@[simp]
theorem nnNorm_replicateRow (v : n → α) : ‖replicateRow ι v‖₊ = ‖v‖₊ := by
  simp [nnNorm_def, Pi.nnNorm_def]

@[deprecated (since := "2026-10-31")] alias nnnorm_replicateRow := nnNorm_replicateRow

@[simp]
theorem norm_replicateRow (v : n → α) : ‖replicateRow ι v‖ = ‖v‖ :=
  congr($(nnNorm_replicateRow v))

@[simp]
theorem nnNorm_diagonal [DecidableEq n] (v : n → α) : ‖diagonal v‖₊ = ‖v‖₊ := by
  simp_rw [nnNorm_def, Pi.nnNorm_def]
  congr 1 with i : 1
  refine le_antisymm (Finset.sup_le fun j hj => ?_) ?_
  · obtain rfl | hij := eq_or_ne i j
    · rw [diagonal_apply_eq]
    · simp [hij]
  · refine Eq.trans_le ?_ (Finset.le_sup (Finset.mem_univ i))
    rw [diagonal_apply_eq]

@[deprecated (since := "2026-10-31")] alias nnnorm_diagonal := nnNorm_diagonal

@[simp]
theorem norm_diagonal [DecidableEq n] (v : n → α) : ‖diagonal v‖ = ‖v‖ :=
  congr($(nnNorm_diagonal v))

/-- Note this is safe as an instance as it carries no data. -/
instance [Nonempty n] [DecidableEq n] [One α] [NormOneClass α] : NormOneClass (Matrix n n α) :=
  ⟨(norm_diagonal _).trans norm_one⟩

instance [IsUltrametricDist α] : IsUltrametricDist (Matrix m n α) := by
  refine .isUltrametricDist_of_forall_norm_add_le_max_norm fun M N ↦ ?_
  simp only [norm_eq_sup_sup_nnNorm, Matrix.add_apply]
  grw [IsUltrametricDist.nnNorm_add_le_max]
  simp [← Pi.sup_def, Finset.sup_sup]

end SeminormedAddCommGroup

/-- Normed group instance (using sup norm of sup norm) for matrices over a normed group.  Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible]
protected def normedAddCommGroup [NormedAddCommGroup α] : NormedAddCommGroup (Matrix m n α) :=
  fast_instance% Pi.normedAddCommGroup

section NormedSpace

attribute [local instance] Matrix.seminormedAddCommGroup

/-- This applies to the sup norm of sup norm. -/
protected theorem isBoundedSMul [SeminormedRing R] [SeminormedAddCommGroup α] [Module R α]
    [IsBoundedSMul R α] : IsBoundedSMul R (Matrix m n α) :=
  Pi.instIsBoundedSMul

/-- This applies to the sup norm of sup norm. -/
protected theorem normSMulClass [SeminormedRing R] [SeminormedAddCommGroup α] [Module R α]
    [NormSMulClass R α] : NormSMulClass R (Matrix m n α) :=
  Pi.instNormSMulClass

/-- This applies to the sup norm of sup norm. -/
protected theorem properSpace [SeminormedAddCommGroup α] [ProperSpace α] :
    ProperSpace (Matrix m n α) :=
  inferInstanceAs <| ProperSpace (m → n → α)

variable [NormedField R] [SeminormedAddCommGroup α] [NormedSpace R α]

/-- Normed space instance (using sup norm of sup norm) for matrices over a normed space.  Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible]
protected def normedSpace : NormedSpace R (Matrix m n α) :=
  fast_instance% Pi.normedSpace

namespace Norms.Elementwise

attribute [scoped instance]
  Matrix.seminormedAddCommGroup
  Matrix.normedAddCommGroup
  Matrix.normedSpace
  Matrix.isBoundedSMul
  Matrix.normSMulClass
  Matrix.properSpace

end Norms.Elementwise

end NormedSpace

end LinfLinf

/-! ## The $`L_\infty` operator norm

This section defines the matrix norm $`\|A\|_\infty = \operatorname{sup}_i (\sum_j \|A_{ij}\|)`.

Note that this is equivalent to the operator norm, considering `A` as a linear map between two
$`L^\infty` spaces.
-/

section LinftyOp

/-- Seminormed group instance (using sup norm of L1 norm) for matrices over a seminormed group. Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
protected def linftyOpSeminormedAddCommGroup [SeminormedAddCommGroup α] :
    SeminormedAddCommGroup (Matrix m n α) :=
  fast_instance%
  @Pi.seminormedAddCommGroup m _ _ (fun _ ↦ PiLp.seminormedAddCommGroupToPi 1 (fun _ : n ↦ α))

/-- Normed group instance (using sup norm of L1 norm) for matrices over a normed ring.  Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
protected def linftyOpNormedAddCommGroup [NormedAddCommGroup α] :
    NormedAddCommGroup (Matrix m n α) :=
  fast_instance%
  @Pi.normedAddCommGroup m _ _ (fun _ ↦ PiLp.normedAddCommGroupToPi 1 (fun _ : n ↦ α))

/-- This applies to the sup norm of L1 norm. -/
@[local instance]
protected theorem linftyOpIsBoundedSMul
    [SeminormedRing R] [SeminormedAddCommGroup α] [Module R α] [IsBoundedSMul R α] :
    IsBoundedSMul R (Matrix m n α) :=
  letI := PiLp.pseudoMetricSpaceToPi 1 (fun _ : n ↦ α)
  letI := PiLp.isBoundedSMulSeminormedAddCommGroupToPi (R := R) 1 (fun _ : n ↦ α)
  inferInstanceAs (IsBoundedSMul R (m → n → α))

/-- This applies to the sup norm of L1 norm. -/
@[local instance]
protected theorem linftyOpNormSMulClass
    [SeminormedRing R] [SeminormedAddCommGroup α] [Module R α] [NormSMulClass R α] :
    NormSMulClass R (Matrix m n α) :=
  letI := PiLp.seminormedAddCommGroupToPi 1 (fun _ : n ↦ α)
  letI := PiLp.normSMulClassSeminormedAddCommGroupToPi (R := R) 1 (fun _ : n ↦ α)
  inferInstanceAs (NormSMulClass R (m → n → α))

/-- Normed space instance (using sup norm of L1 norm) for matrices over a normed space.  Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
protected def linftyOpNormedSpace [NormedField R] [SeminormedAddCommGroup α] [NormedSpace R α] :
    NormedSpace R (Matrix m n α) :=
  letI := PiLp.seminormedAddCommGroupToPi 1 (fun _ : n ↦ α)
  letI := PiLp.normedSpaceSeminormedAddCommGroupToPi (R := R) 1 (fun _ : n ↦ α)
  inferInstanceAs (NormedSpace R (m → n → α))

section SeminormedAddCommGroup

variable [SeminormedAddCommGroup α]

theorem linfty_opNorm_def (A : Matrix m n α) :
    ‖A‖ = ((Finset.univ : Finset m).sup fun i : m => ∑ j : n, ‖A i j‖₊ : ℝ≥0) := by
  change ‖fun i => toLp 1 (A i)‖ = _
  simp [Pi.norm_def, PiLp.nnNorm_eq_of_L1]

theorem linfty_opNNNorm_def (A : Matrix m n α) :
    ‖A‖₊ = (Finset.univ : Finset m).sup fun i : m => ∑ j : n, ‖A i j‖₊ :=
  Nonneg.ext <| linfty_opNorm_def A

theorem nnNorm_apply_le_linfty_opNNNorm (A : Matrix m n α) (i : m) (j : n) : ‖A i j‖₊ ≤ ‖A‖₊ :=
  (PiLp.nnNorm_apply_le (toLp 1 (A i)) j).trans (nnNorm_le_pi_nnNorm (fun i ↦ toLp 1 (A i)) i)

@[deprecated (since := "2026-10-31")]
alias nnnorm_apply_le_linfty_opNNNorm := nnNorm_apply_le_linfty_opNNNorm

theorem norm_apply_le_linfty_opNorm (A : Matrix m n α) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  nnNorm_apply_le_linfty_opNNNorm A i j

@[simp]
theorem linfty_opNNNorm_replicateCol (v : m → α) : ‖replicateCol ι v‖₊ = ‖v‖₊ := by
  rw [linfty_opNNNorm_def, Pi.nnNorm_def]
  simp

@[simp]
theorem linfty_opNorm_replicateCol (v : m → α) : ‖replicateCol ι v‖ = ‖v‖ :=
  congr($(linfty_opNNNorm_replicateCol v))

@[simp]
theorem linfty_opNNNorm_replicateRow (v : n → α) : ‖replicateRow ι v‖₊ = ∑ i, ‖v i‖₊ := by
  simp [linfty_opNNNorm_def]

@[simp]
theorem linfty_opNorm_replicateRow (v : n → α) : ‖replicateRow ι v‖ = ∑ i, ‖v i‖ :=
  congr(($(linfty_opNNNorm_replicateRow v) : ℝ)).trans <| by simp [NNReal.coe_sum]

@[simp]
theorem linfty_opNNNorm_diagonal [DecidableEq m] (v : m → α) : ‖diagonal v‖₊ = ‖v‖₊ := by
  rw [linfty_opNNNorm_def, Pi.nnNorm_def]
  congr 1 with i : 1
  refine (Finset.sum_eq_single_of_mem _ (Finset.mem_univ i) fun j _hj hij => ?_).trans ?_
  · rw [diagonal_apply_ne' _ hij, nnNorm_zero]
  · rw [diagonal_apply_eq]

@[simp]
theorem linfty_opNorm_diagonal [DecidableEq m] (v : m → α) : ‖diagonal v‖ = ‖v‖ :=
  congr($(linfty_opNNNorm_diagonal v))

@[simp]
theorem linfty_opNNNorm_blockDiagonal [DecidableEq l] (M : l → Matrix m n α) :
    ‖blockDiagonal M‖₊ = ‖M‖₊ := by
  simp [Pi.nnNorm_def, linfty_opNNNorm_def, ← Finset.univ_product_univ,
    Finset.sup_product_right, Finset.sum_product, blockDiagonal_apply, apply_ite]

@[simp]
theorem linfty_opNorm_blockDiagonal [DecidableEq l] (M : l → Matrix m n α) :
    ‖blockDiagonal M‖ = ‖M‖ :=
  congr($(linfty_opNNNorm_blockDiagonal M))

theorem linfty_opNorm_isometry_blockDiagonal [DecidableEq l] :
    Isometry (blockDiagonal : (l → Matrix m n α) → Matrix (m × l) (n × l) α) :=
  AddMonoidHomClass.isometry_of_norm (blockDiagonalAddMonoidHom m n l α) linfty_opNorm_blockDiagonal

omit [Unique ι] in
theorem linfty_opNNNorm_sum_le_card_mul_of_forall_le [IsUltrametricDist α]
    {M : ι → Matrix m n α} {s : Finset ι} (B : ℝ≥0) (hM : ∀ k ∈ s, ‖M k‖₊ ≤ B) :
    ‖∑ k ∈ s, M k‖₊ ≤ Fintype.card n * B := by
  have h i j : ‖(∑ k ∈ s, M k) i j‖₊ ≤ B := by
    grw [Matrix.sum_apply, s.nnNorm_sum_le_sup_nnNorm, nnNorm_apply_le_linfty_opNNNorm,
      hM _ (by simpa), s.sup_const_le]
  grw [linfty_opNNNorm_def, h]
  simp

omit [Unique ι] in
theorem linfty_opNorm_sum_le_card_mul_of_forall_le [IsUltrametricDist α]
    {M : ι → Matrix m n α} {s : Finset ι} (B : ℝ) (hB : 0 ≤ B) (hM : ∀ k ∈ s, ‖M k‖ ≤ B) :
    ‖∑ k ∈ s, M k‖ ≤ Fintype.card n * B :=
  linfty_opNNNorm_sum_le_card_mul_of_forall_le (NNReal.mk B hB) hM

end SeminormedAddCommGroup

section NonUnitalSeminormedRing

variable [NonUnitalSeminormedRing α]

theorem linfty_opNNNorm_mul (A : Matrix l m α) (B : Matrix m n α) : ‖A * B‖₊ ≤ ‖A‖₊ * ‖B‖₊ := by
  simp_rw [linfty_opNNNorm_def, Matrix.mul_apply]
  calc
    (Finset.univ.sup fun i => ∑ k, ‖∑ j, A i j * B j k‖₊) ≤
        Finset.univ.sup fun i => ∑ k, ∑ j, ‖A i j‖₊ * ‖B j k‖₊ :=
      Finset.sup_mono_fun fun i _hi =>
        Finset.sum_le_sum fun k _hk => nnNorm_sum_le_of_le _ fun j _hj => nnNorm_mul_le _ _
    _ = Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ * ∑ k, ‖B j k‖₊ := by
      simp_rw [@Finset.sum_comm m, Finset.mul_sum]
    _ ≤ Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ * Finset.univ.sup fun i => ∑ j, ‖B i j‖₊ := by
      refine Finset.sup_mono_fun fun i _hi => ?_
      gcongr with j hj
      exact Finset.le_sup (f := fun i ↦ ∑ k : n, ‖B i k‖₊) hj
    _ ≤ (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) * Finset.univ.sup fun i => ∑ j, ‖B i j‖₊ := by
      simp_rw [← Finset.sum_mul, ← NNReal.finset_sup_mul]
      rfl

theorem linfty_opNorm_mul (A : Matrix l m α) (B : Matrix m n α) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  linfty_opNNNorm_mul _ _

theorem linfty_opNNNorm_mulVec (A : Matrix l m α) (v : m → α) : ‖A *ᵥ v‖₊ ≤ ‖A‖₊ * ‖v‖₊ := by
  rw [← linfty_opNNNorm_replicateCol (ι := Fin 1) (A *ᵥ v),
    ← linfty_opNNNorm_replicateCol v (ι := Fin 1)]
  exact linfty_opNNNorm_mul A (replicateCol (Fin 1) v)

theorem linfty_opNorm_mulVec (A : Matrix l m α) (v : m → α) : ‖A *ᵥ v‖ ≤ ‖A‖ * ‖v‖ :=
  linfty_opNNNorm_mulVec _ _

end NonUnitalSeminormedRing

/-- Seminormed non-unital ring instance (using sup norm of L1 norm) for matrices over a seminormed
non-unital ring. Not declared as an instance because there are several natural choices for defining
the norm of a matrix. -/
@[instance_reducible, local instance]
protected def linftyOpNonUnitalSemiNormedRing [NonUnitalSeminormedRing α] :
    NonUnitalSeminormedRing (Matrix n n α) :=
  { Matrix.linftyOpSeminormedAddCommGroup, Matrix.instNonUnitalRing with
    norm_mul_le := linfty_opNorm_mul }

/-- The `L₁-L∞` norm preserves one on non-empty matrices. Note this is safe as an instance, as it
carries no data. -/
instance linfty_opNormOneClass [SeminormedRing α] [NormOneClass α] [DecidableEq n] [Nonempty n] :
    NormOneClass (Matrix n n α) where norm_one := (linfty_opNorm_diagonal _).trans norm_one

/-- Seminormed ring instance (using sup norm of L1 norm) for matrices over a seminormed ring. Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
protected def linftyOpSemiNormedRing [SeminormedRing α] [DecidableEq n] :
    SeminormedRing (Matrix n n α) :=
  { Matrix.linftyOpNonUnitalSemiNormedRing, Matrix.instRing with }

/-- Normed non-unital ring instance (using sup norm of L1 norm) for matrices over a normed
non-unital ring. Not declared as an instance because there are several natural choices for defining
the norm of a matrix. -/
@[instance_reducible, local instance]
protected def linftyOpNonUnitalNormedRing [NonUnitalNormedRing α] :
    NonUnitalNormedRing (Matrix n n α) :=
  { Matrix.linftyOpNonUnitalSemiNormedRing with
    eq_of_dist_eq_zero := eq_of_dist_eq_zero }

/-- Normed ring instance (using sup norm of L1 norm) for matrices over a normed ring.  Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
protected def linftyOpNormedRing [NormedRing α] [DecidableEq n] : NormedRing (Matrix n n α) :=
  { Matrix.linftyOpSemiNormedRing with
    eq_of_dist_eq_zero := eq_of_dist_eq_zero }

/-- Normed algebra instance (using sup norm of L1 norm) for matrices over a normed algebra. Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
protected def linftyOpNormedAlgebra [NormedField R] [SeminormedRing α] [NormedAlgebra R α]
    [DecidableEq n] : NormedAlgebra R (Matrix n n α) :=
  { Matrix.linftyOpNormedSpace, Matrix.instAlgebra with }

section
variable [NormedDivisionRing α] [NormedAlgebra ℝ α]

/-- Auxiliary construction; an element of norm 1 such that `a * unitOf a = ‖a‖`. -/
private def unitOf (a : α) : α := by classical exact if a = 0 then 1 else ‖a‖ • a⁻¹

private theorem norm_unitOf (a : α) : ‖unitOf a‖₊ = 1 := by
  rw [unitOf]
  split_ifs with h
  · simp
  · rw [← nnNorm_eq_zero] at h
    rw [nnNorm_smul, nnNorm_inv, nnNorm_norm, mul_inv_cancel₀ h]

private theorem mul_unitOf (a : α) : a * unitOf a = algebraMap _ _ (‖a‖₊ : ℝ) := by
  simp only [unitOf, coe_nnNorm]
  split_ifs with h
  · simp [h]
  · rw [mul_smul_comm, mul_inv_cancel₀ h, Algebra.algebraMap_eq_smul_one]

end

/-!
For a matrix over a field, the norm defined in this section agrees with the operator norm on
`ContinuousLinearMap`s between function types (which have the infinity norm).
-/
section
variable [NontriviallyNormedField α] [NormedAlgebra ℝ α]

set_option backward.isDefEq.respectTransparency.types false in
lemma linfty_opNNNorm_eq_opNNNorm (A : Matrix m n α) :
    ‖A‖₊ = ‖ContinuousLinearMap.mk (Matrix.mulVecLin A)‖₊ := by
  rw [ContinuousLinearMap.opNNNorm_eq_of_bounds _ (linfty_opNNNorm_mulVec _) fun N hN => ?_]
  rw [linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ => ?_
  cases isEmpty_or_nonempty n
  · simp
  let x : n → α := fun j => unitOf (A i j)
  have hxn : ‖x‖₊ = 1 := by
    simp_rw [x, Pi.nnNorm_def, norm_unitOf, Finset.sup_const Finset.univ_nonempty]
  specialize hN x
  rw [hxn, mul_one, Pi.nnNorm_def, Finset.sup_le_iff] at hN
  replace hN := hN i (Finset.mem_univ _)
  dsimp [mulVec, dotProduct] at hN
  simp_rw [x, mul_unitOf, ← map_sum, nnNorm_algebraMap, ← NNReal.coe_sum, NNReal.nnNorm_eq,
    nnNorm_one, mul_one] at hN
  exact hN

set_option backward.isDefEq.respectTransparency.types false in
lemma linfty_opNorm_eq_opNorm (A : Matrix m n α) :
    ‖A‖ = ‖ContinuousLinearMap.mk (Matrix.mulVecLin A)‖ :=
  congr($(linfty_opNNNorm_eq_opNNNorm A).toReal)

variable [DecidableEq n]

@[simp] lemma linfty_opNNNorm_toMatrix (f : (n → α) →L[α] (m → α)) :
    ‖LinearMap.toMatrix' (↑f : (n → α) →ₗ[α] (m → α))‖₊ = ‖f‖₊ := by
  simp [linfty_opNNNorm_eq_opNNNorm]

@[simp] lemma linfty_opNorm_toMatrix (f : (n → α) →L[α] (m → α)) :
    ‖LinearMap.toMatrix' (↑f : (n → α) →ₗ[α] (m → α))‖ = ‖f‖ :=
  congr($(linfty_opNNNorm_toMatrix f).toReal)

end

namespace Norms.Operator
attribute [scoped instance]
  Matrix.linftyOpSeminormedAddCommGroup
  Matrix.linftyOpNormedAddCommGroup
  Matrix.linftyOpNormedSpace
  Matrix.linftyOpIsBoundedSMul
  Matrix.linftyOpNormSMulClass
  Matrix.linftyOpNonUnitalSemiNormedRing
  Matrix.linftyOpSemiNormedRing
  Matrix.linftyOpNonUnitalNormedRing
  Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra
end Norms.Operator

end LinftyOp

/-- The elementwise norm never exceeds the $`L_\infty` operator norm. -/
lemma nnNorm_le_linfty_opNNNorm [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (open scoped Norms.Elementwise in ‖A‖₊) ≤ (open scoped Norms.Operator in ‖A‖₊) :=
  nnNorm_le_iff.2 <| nnNorm_apply_le_linfty_opNNNorm A

/-- The elementwise norm never exceeds the $`L_\infty` operator norm. -/
lemma norm_le_linfty_opNorm [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (open scoped Norms.Elementwise in ‖A‖) ≤ (open scoped Norms.Operator in ‖A‖) :=
  nnNorm_le_linfty_opNNNorm _

open scoped Norms.Operator in
lemma lipschitzWith_row_linftyOp [SeminormedAddCommGroup R] :
    LipschitzWith 1 (Matrix.row : Matrix m n R → m → n → R) :=
  (lipschitzWith_iff_norm_sub_le (C := 1)).2 fun A B ↦ by
    simp only [NNReal.coe_one, one_mul]
    exact norm_le_linfty_opNorm (A - B)

open scoped Norms.Operator in
lemma lipschitzWith_col_linftyOp [SeminormedAddCommGroup R] :
    LipschitzWith 1 (Matrix.col : Matrix m n R → n → m → R) := by
  have hcol : (Matrix.col : Matrix m n R → n → m → R) = Function.swap ∘ Matrix.row := by
    ext; rfl
  simpa only [hcol, one_mul] using isometry_swap.lipschitzWith.comp lipschitzWith_row_linftyOp

open scoped Norms.Operator in
lemma antilipschitzWith_of_linftyOp [SeminormedAddCommGroup R] :
    AntilipschitzWith 1 (Matrix.of : (m → n → R) → Matrix m n R) :=
  fun A B ↦ lipschitzWith_row_linftyOp (of A) (of B)

open scoped Norms.Operator in
/-- This applies to the $`L_\infty` operator norm. -/
protected theorem linftyOpProperSpace [SeminormedAddCommGroup R] [ProperSpace R] :
    ProperSpace (Matrix m n R) :=
  lipschitzWith_row_linftyOp.properSpace Matrix.ofHomeomorph.symm.isProperMap

scoped[Matrix.Norms.Operator] attribute [instance] Matrix.linftyOpProperSpace

/-- The $`L_\infty` operator norm is bounded by a multiple of the elementwise norm. -/
lemma linfty_opNNNorm_le_card_nsmul_nnNorm [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (open scoped Norms.Operator in ‖A‖₊) ≤
      Fintype.card n • (open scoped Norms.Elementwise in ‖A‖₊) := by
  rw [linfty_opNNNorm_def]
  exact Finset.sup_le fun i _ => Finset.sum_le_card_nsmul _ _ _ fun j _ => nnNorm_apply_le_nnNorm A

/-- The $`L_\infty` operator norm is bounded by a multiple of the elementwise norm. -/
lemma linfty_opNorm_le_card_nsmul_norm [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (open scoped Norms.Operator in ‖A‖) ≤
      Fintype.card n • (open scoped Norms.Elementwise in ‖A‖) :=
  linfty_opNNNorm_le_card_nsmul_nnNorm _

/-! ## The Frobenius norm

This is defined as $`\|A\| = \sqrt{\sum_{i,j} \|A_{ij}\|^2}`.
When the matrix is over the real or complex numbers, this norm is submultiplicative.
-/

section frobenius

/-- Seminormed group instance (using the Frobenius norm) for matrices over a seminormed group. Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
def frobeniusSeminormedAddCommGroup [SeminormedAddCommGroup α] :
    SeminormedAddCommGroup (Matrix m n α) :=
  fast_instance%
  @PiLp.seminormedAddCommGroupToPi 2 _ _ _ _ (fun _ ↦ PiLp.seminormedAddCommGroupToPi 2 _)

/-- Normed group instance (using the Frobenius norm) for matrices over a normed group.  Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
def frobeniusNormedAddCommGroup [NormedAddCommGroup α] : NormedAddCommGroup (Matrix m n α) :=
  fast_instance% @PiLp.normedAddCommGroupToPi 2 _ _ _ _ (fun _ ↦ PiLp.normedAddCommGroupToPi 2 _)

/-- This applies to the Frobenius norm. -/
@[local instance]
theorem frobeniusIsBoundedSMul [SeminormedRing R] [SeminormedAddCommGroup α] [Module R α]
    [IsBoundedSMul R α] :
    IsBoundedSMul R (Matrix m n α) :=
  letI := PiLp.seminormedAddCommGroupToPi 2 (fun _ : n ↦ α)
  letI := PiLp.isBoundedSMulSeminormedAddCommGroupToPi (R := R) 2 (fun _ : n ↦ α)
  PiLp.isBoundedSMulSeminormedAddCommGroupToPi 2 _

/-- This applies to the Frobenius norm. -/
@[local instance]
theorem frobeniusNormSMulClass [SeminormedRing R] [SeminormedAddCommGroup α] [Module R α]
    [NormSMulClass R α] :
    NormSMulClass R (Matrix m n α) :=
  letI := PiLp.seminormedAddCommGroupToPi 2 (fun _ : n ↦ α)
  letI := PiLp.normSMulClassSeminormedAddCommGroupToPi (R := R) 2 (fun _ : n ↦ α)
  PiLp.normSMulClassSeminormedAddCommGroupToPi 2 _

/-- Normed space instance (using the Frobenius norm) for matrices over a normed space.  Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
def frobeniusNormedSpace [NormedField R] [SeminormedAddCommGroup α] [NormedSpace R α] :
    NormedSpace R (Matrix m n α) :=
  fast_instance%
  letI := PiLp.seminormedAddCommGroupToPi 2 (fun _ : n ↦ α)
  letI := PiLp.normedSpaceSeminormedAddCommGroupToPi (R := R) 2 (fun _ : n ↦ α)
  PiLp.normedSpaceSeminormedAddCommGroupToPi 2 _

section SeminormedAddCommGroup

variable [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]

lemma frobenius_nnNorm_eq_nnNorm_toLp (A : Matrix m n α) :
    ‖A‖₊ = ‖toLp 2 fun i ↦ toLp 2 (A i)‖₊ := rfl

lemma frobenius_norm_eq_norm_toLp (A : Matrix m n α) :
    ‖A‖ = ‖toLp 2 fun i ↦ toLp 2 (A i)‖ := rfl

theorem frobenius_nnNorm_def (A : Matrix m n α) :
    ‖A‖₊ = (∑ i, ∑ j, ‖A i j‖₊ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [frobenius_nnNorm_eq_nnNorm_toLp]
  simp_rw [PiLp.nnNorm_eq_of_L2, NNReal.sq_sqrt, NNReal.sqrt_eq_rpow, NNReal.rpow_two]

@[deprecated (since := "2026-10-31")] alias frobenius_nnnorm_def := frobenius_nnNorm_def

theorem frobenius_norm_def (A : Matrix m n α) :
    ‖A‖ = (∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
  congr(($(frobenius_nnNorm_def A) : ℝ)).trans <| by simp [NNReal.coe_sum]

theorem frobenius_nnNorm_le_iff {A : Matrix m n α} {r : ℝ≥0} :
    ‖A‖₊ ≤ r ↔ ∑ i, ∑ j, ‖A i j‖₊ ^ 2 ≤ r ^ 2 := by
  rw [frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.sqrt_le_iff_le_sq]
  simp

theorem le_frobenius_nnNorm_iff {A : Matrix m n α} {r : ℝ≥0} :
    r ≤ ‖A‖₊ ↔ r ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖₊ ^ 2 := by
  rw [frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.le_sqrt_iff_sq_le]
  simp

theorem nnNorm_apply_le_frobenius_nnNorm (A : Matrix m n α) (i : m) (j : n) : ‖A i j‖₊ ≤ ‖A‖₊ := by
  grw [le_frobenius_nnNorm_iff, ← Finset.single_le_sum, ← Finset.single_le_sum] <;> simp

@[deprecated (since := "2026-10-31")]
alias nnnorm_apply_le_frobenius_nnnorm := nnNorm_apply_le_frobenius_nnNorm

theorem norm_apply_le_frobenius_norm (A : Matrix m n α) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  nnNorm_apply_le_frobenius_nnNorm A i j

@[simp]
theorem frobenius_nnNorm_map_eq (A : Matrix m n α) (f : α → β) (hf : ∀ a, ‖f a‖₊ = ‖a‖₊) :
    ‖A.map f‖₊ = ‖A‖₊ := by simp_rw [frobenius_nnNorm_def, Matrix.map_apply, hf]

@[deprecated (since := "2026-10-31")] alias frobenius_nnnorm_map_eq := frobenius_nnNorm_map_eq

@[simp]
theorem frobenius_norm_map_eq (A : Matrix m n α) (f : α → β) (hf : ∀ a, ‖f a‖ = ‖a‖) :
    ‖A.map f‖ = ‖A‖ :=
  congr($(frobenius_nnNorm_map_eq A f fun a => Nonneg.ext <| hf a))

@[simp]
theorem frobenius_nnNorm_transpose (A : Matrix m n α) : ‖Aᵀ‖₊ = ‖A‖₊ := by
  rw [frobenius_nnNorm_def, frobenius_nnNorm_def, Finset.sum_comm]
  simp_rw [Matrix.transpose_apply]

@[deprecated (since := "2026-10-31")] alias frobenius_nnnorm_transpose := frobenius_nnNorm_transpose

@[simp]
theorem frobenius_norm_transpose (A : Matrix m n α) : ‖Aᵀ‖ = ‖A‖ :=
  congr($(frobenius_nnNorm_transpose A))

@[simp]
theorem frobenius_nnNorm_conjTranspose [Star α] [StarAddMonoid α] [NormedStarGroup α]
    (A : Matrix m n α) : ‖Aᴴ‖₊ = ‖A‖₊ :=
  (frobenius_nnNorm_map_eq _ _ nnNorm_star).trans A.frobenius_nnNorm_transpose

@[deprecated (since := "2026-10-31")]
alias frobenius_nnnorm_conjTranspose := frobenius_nnNorm_conjTranspose

@[simp]
theorem frobenius_norm_conjTranspose [Star α] [StarAddMonoid α] [NormedStarGroup α]
    (A : Matrix m n α) : ‖Aᴴ‖ = ‖A‖ :=
  congr($(frobenius_nnNorm_conjTranspose A))

instance frobenius_normedStarGroup [Star α] [StarAddMonoid α] [NormedStarGroup α] :
    NormedStarGroup (Matrix m m α) :=
  ⟨(le_of_eq <| frobenius_norm_conjTranspose ·)⟩

@[simp]
lemma frobenius_norm_replicateRow (v : m → α) : ‖replicateRow ι v‖ = ‖toLp 2 v‖ := by
  rw [frobenius_norm_def, Fintype.sum_unique, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
  simp only [replicateRow_apply, Real.rpow_two]

@[simp]
lemma frobenius_nnNorm_replicateRow (v : m → α) : ‖replicateRow ι v‖₊ = ‖toLp 2 v‖₊ :=
  Nonneg.ext <| frobenius_norm_replicateRow v

@[deprecated (since := "2026-10-31")]
alias frobenius_nnnorm_replicateRow := frobenius_nnNorm_replicateRow

@[simp]
lemma frobenius_norm_replicateCol (v : n → α) : ‖replicateCol ι v‖ = ‖toLp 2 v‖ := by
  simp [frobenius_norm_def, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]

@[simp]
lemma frobenius_nnNorm_replicateCol (v : n → α) : ‖replicateCol ι v‖₊ = ‖toLp 2 v‖₊ :=
  Nonneg.ext <| frobenius_norm_replicateCol v

@[deprecated (since := "2026-10-31")]
alias frobenius_nnnorm_replicateCol := frobenius_nnNorm_replicateCol

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma frobenius_nnNorm_diagonal [DecidableEq n] (v : n → α) : ‖diagonal v‖₊ = ‖toLp 2 v‖₊ := by
  simp_rw [frobenius_nnNorm_def, ← Finset.sum_product', Finset.univ_product_univ,
    PiLp.nnNorm_eq_of_L2]
  let s := (Finset.univ : Finset n).map ⟨fun i : n => (i, i), fun i j h => congr($(h).fst)⟩
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _hi his => ?_]
  · rw [Finset.sum_map, NNReal.sqrt_eq_rpow]
    dsimp
    simp_rw [diagonal_apply_eq, NNReal.rpow_two]
  · suffices i.1 ≠ i.2 by rw [diagonal_apply_ne _ this, nnNorm_zero, NNReal.zero_rpow two_ne_zero]
    intro h
    exact Finset.mem_map.not.mp his ⟨i.1, Finset.mem_univ _, Prod.ext rfl h⟩

@[deprecated (since := "2026-10-31")] alias frobenius_nnnorm_diagonal := frobenius_nnNorm_diagonal

@[simp]
lemma frobenius_norm_diagonal [DecidableEq n] (v : n → α) : ‖diagonal v‖ = ‖toLp 2 v‖ :=
  congr(($(frobenius_nnNorm_diagonal v) : ℝ)).trans rfl

end SeminormedAddCommGroup

theorem frobenius_nnNorm_one [DecidableEq n] [SeminormedAddCommGroup α] [One α] :
    ‖(1 : Matrix n n α)‖₊ = .sqrt (Fintype.card n) * ‖(1 : α)‖₊ :=
  calc
    ‖(diagonal 1 : Matrix n n α)‖₊
    _ = ‖toLp 2 (Function.const _ 1)‖₊ := frobenius_nnNorm_diagonal _
    _ = .sqrt (Fintype.card n) * ‖(1 : α)‖₊ := by
      rw [PiLp.nnNorm_toLp_const (ENNReal.ofNat_ne_top (n := 2))]
      simp [NNReal.sqrt_eq_rpow]

@[deprecated (since := "2026-10-31")] alias frobenius_nnnorm_one := frobenius_nnNorm_one

section RCLike

variable [RCLike α]

theorem frobenius_nnNorm_mul (A : Matrix l m α) (B : Matrix m n α) : ‖A * B‖₊ ≤ ‖A‖₊ * ‖B‖₊ := by
  simp_rw [frobenius_nnNorm_def, Matrix.mul_apply]
  rw [← NNReal.mul_rpow, @Finset.sum_comm _ _ m, Finset.sum_mul_sum]
  gcongr with i _ j
  rw [← NNReal.rpow_le_rpow_iff one_half_pos, ← NNReal.rpow_mul,
    mul_div_cancel₀ (1 : ℝ) two_ne_zero, NNReal.rpow_one, NNReal.mul_rpow]
  simpa only [PiLp.toLp_apply, PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply,
    Pi.nnNorm_def, PiLp.nnNorm_eq_of_L2, star_star, nnNorm_star, NNReal.sqrt_eq_rpow,
    NNReal.rpow_two] using nnNorm_inner_le_nnNorm (𝕜 := α) (toLp 2 (star <| A i ·)) (toLp 2 (B · j))

@[deprecated (since := "2026-10-31")] alias frobenius_nnnorm_mul := frobenius_nnNorm_mul

theorem frobenius_norm_mul (A : Matrix l m α) (B : Matrix m n α) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  frobenius_nnNorm_mul A B

lemma frobenius_norm_sq_eq_trace (A : Matrix m n α) : (‖A‖ ^ 2 : α) = (A * Aᴴ).trace := by
  rw [← RCLike.ofReal_pow, frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [trace, Matrix.mul_apply, ← RCLike.mul_conj]

theorem norm_trace_mul_le_frobenius_norm (A : Matrix m n α) (B : Matrix n m α) :
    ‖(A * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  rw [trace_mul_comm, ← frobenius_norm_conjTranspose A]
  simp_rw [frobenius_norm_eq_norm_toLp]
  grw [← norm_inner_le_norm (𝕜 := α)]
  simp [trace, Matrix.mul_apply, PiLp.inner_apply]

theorem nnNorm_trace_mul_le_frobenius_nnNorm (A : Matrix m n α) (B : Matrix n m α) :
    ‖(A * B).trace‖₊ ≤ ‖A‖₊ * ‖B‖₊ :=
  norm_trace_mul_le_frobenius_norm A B

/-- Normed ring instance (using the Frobenius norm) for matrices over `ℝ` or `ℂ`.  Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
def frobeniusNormedRing [DecidableEq m] : NormedRing (Matrix m m α) :=
  { Matrix.frobeniusSeminormedAddCommGroup, Matrix.instRing with
    norm_mul_le := frobenius_norm_mul
    eq_of_dist_eq_zero := eq_of_dist_eq_zero }

/-- Normed algebra instance (using the Frobenius norm) for matrices over `ℝ` or `ℂ`.  Not
declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
@[instance_reducible, local instance]
def frobeniusNormedAlgebra [DecidableEq m] [NormedField R] [NormedAlgebra R α] :
    NormedAlgebra R (Matrix m m α) :=
  { Matrix.frobeniusNormedSpace, Matrix.instAlgebra with }

end RCLike

end frobenius

namespace Norms.Frobenius
attribute [scoped instance]
  Matrix.frobeniusSeminormedAddCommGroup
  Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace
  Matrix.frobeniusNormedRing
  Matrix.frobeniusNormedAlgebra
  Matrix.frobeniusIsBoundedSMul
  Matrix.frobeniusNormSMulClass
end Norms.Frobenius

/-- The elementwise norm never exceeds the Frobenius norm. -/
lemma nnNorm_le_frobenius_nnNorm [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (open scoped Norms.Elementwise in ‖A‖₊) ≤ (open scoped Norms.Frobenius in ‖A‖₊) :=
  nnNorm_le_iff.2 <| nnNorm_apply_le_frobenius_nnNorm A

/-- The elementwise norm never exceeds the Frobenius norm. -/
lemma norm_le_frobenius_norm [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (open scoped Norms.Elementwise in ‖A‖) ≤ (open scoped Norms.Frobenius in ‖A‖) :=
  nnNorm_le_frobenius_nnNorm _

open scoped Norms.Frobenius in
lemma lipschitzWith_row_frobenius [SeminormedAddCommGroup R] :
    LipschitzWith 1 (Matrix.row : Matrix m n R → m → n → R) :=
  (lipschitzWith_iff_norm_sub_le (C := 1)).2 fun A B ↦ by
    simp only [NNReal.coe_one, one_mul]
    exact norm_le_frobenius_norm (A - B)

open scoped Norms.Frobenius in
lemma lipschitzWith_col_frobenius [SeminormedAddCommGroup R] :
    LipschitzWith 1 (Matrix.col : Matrix m n R → n → m → R) := by
  have hcol : (Matrix.col : Matrix m n R → n → m → R) = Function.swap ∘ Matrix.row := by
    ext; rfl
  simpa only [hcol, one_mul] using isometry_swap.lipschitzWith.comp lipschitzWith_row_frobenius

open scoped Norms.Frobenius in
lemma antilipschitzWith_of_frobenius [SeminormedAddCommGroup R] :
    AntilipschitzWith 1 (Matrix.of : (m → n → R) → Matrix m n R) :=
  fun A B ↦ lipschitzWith_row_frobenius (of A) (of B)

open scoped Norms.Frobenius in
/-- This applies to the Frobenius norm. -/
protected theorem frobeniusProperSpace [SeminormedAddCommGroup R] [ProperSpace R] :
    ProperSpace (Matrix m n R) :=
  lipschitzWith_row_frobenius.properSpace Matrix.ofHomeomorph.symm.isProperMap

scoped[Matrix.Norms.Frobenius] attribute [instance] Matrix.frobeniusProperSpace

/-- The Frobenius norm is bounded by a multiple of the elementwise norm. -/
lemma frobenius_nnNorm_le_sqrt_card_mul_nnNorm [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (open scoped Norms.Frobenius in ‖A‖₊) ≤
      .sqrt (Fintype.card m * Fintype.card n) * (open scoped Norms.Elementwise in ‖A‖₊) := by
  rw [frobenius_nnNorm_le_iff, mul_pow, NNReal.sq_sqrt]
  grw [nnNorm_apply_le_nnNorm A]
  simp [mul_assoc]

/-- The Frobenius norm is bounded by a multiple of the elementwise norm. -/
lemma frobenius_norm_le_sqrt_card_mul_norm [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (open scoped Norms.Frobenius in ‖A‖) ≤
      √(Fintype.card m * Fintype.card n) * (open scoped Norms.Elementwise in ‖A‖) := by
  simpa using NNReal.coe_le_coe.mpr (frobenius_nnNorm_le_sqrt_card_mul_nnNorm A)

/-- The $`L_\infty` operator norm is bounded by a multiple of the Frobenius norm. -/
lemma linfty_opNNNorm_le_sqrt_card_mul_frobenius_nnNorm [SeminormedAddCommGroup R]
    (A : Matrix m n R) :
    (open scoped Norms.Operator in ‖A‖₊) ≤
      .sqrt (Fintype.card n) * (open scoped Norms.Frobenius in ‖A‖₊) := by
  rw [linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ => ?_
  trans .sqrt (Fintype.card n) * ‖toLp 2 (A i)‖₊
  · simpa [PiLp.nnNorm_eq_of_L2] using NNReal.sum_mul_le_sqrt_mul_sqrt Finset.univ 1 (‖A i ·‖₊)
  · gcongr
    exact PiLp.nnNorm_apply_le (toLp 2 fun i ↦ toLp 2 (A i)) i

/-- The $`L_\infty` operator norm is bounded by a multiple of the Frobenius norm. -/
lemma linfty_opNorm_le_sqrt_card_mul_frobenius_norm [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (open scoped Norms.Operator in ‖A‖) ≤
      √(Fintype.card n) * (open scoped Norms.Frobenius in ‖A‖) := by
  simpa using NNReal.coe_le_coe.mpr (linfty_opNNNorm_le_sqrt_card_mul_frobenius_nnNorm A)

/-- The Frobenius norm is bounded by a multiple of the $`L_\infty` operator norm. -/
lemma frobenius_nnNorm_le_sqrt_card_mul_linfty_opNNNorm [SeminormedAddCommGroup R]
    (A : Matrix m n R) :
    (open scoped Norms.Frobenius in ‖A‖₊) ≤
      .sqrt (Fintype.card m) * (open scoped Norms.Operator in ‖A‖₊) := by
  rw [frobenius_nnNorm_le_iff, mul_pow, NNReal.sq_sqrt, linfty_opNNNorm_def, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
  grw [Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le, pow_le_pow_left₀ zero_le]
  exact Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) hi

/-- The Frobenius norm is bounded by a multiple of the $`L_\infty` operator norm. -/
lemma frobenius_norm_le_sqrt_card_mul_linfty_opNorm [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (open scoped Norms.Frobenius in ‖A‖) ≤
      √(Fintype.card m) * (open scoped Norms.Operator in ‖A‖) := by
  simpa using NNReal.coe_le_coe.mpr (frobenius_nnNorm_le_sqrt_card_mul_linfty_opNNNorm A)

end Matrix
