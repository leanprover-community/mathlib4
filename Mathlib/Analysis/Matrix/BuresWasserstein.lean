/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Bures–Wasserstein squared distance on real positive semidefinite matrices

This file defines the Bures–Wasserstein squared distance on real square matrices and establishes
the fundamental trace inequality for positive semidefinite `2 × 2` block matrices (Dowson–Landau
1982; Gelbrich 1990): whenever `Matrix.fromBlocks A C Cᵀ B` is positive semidefinite,
`C.trace ≤ (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace`. From this trace inequality we derive
nonnegativity, vanishing on the diagonal, and symmetry of the Bures–Wasserstein squared distance
`buresSq A B = A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace`
for arbitrary (possibly singular and non-commuting) positive semidefinite real matrices.

## Proof overview

In the positive definite case `A.PosDef`, `B.PosDef`, let `S = B^{1/2}`, `M = (S A S)^{1/2}`,
`P = S⁻¹ M S⁻¹`, and `Q = P^{1/2}`. Testing the positive semidefinite block matrix against
`X = fromBlocks Q⁻¹ 0 (-Q) 0` yields `0 ≤ tr(Xᴴ · Block · X) = 2 tr(M) - 2 tr(C)` directly from
cyclicity of the trace, without invoking a singular value or polar decomposition. Regularizing
`A + ε I`, `B + ε I` and taking `ε → 0⁺` via continuity of `CFC.sqrt` extends every result to
general positive semidefinite matrices.

## Main definitions

* `Matrix.buresSq A B`: The Bures–Wasserstein squared distance
  `A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace`.

## Main results

* `Matrix.PosSemidef.trace_le_trace_sqrt_mul_sqrt`: For any real block-PSD matrix
  `Matrix.fromBlocks A C Cᵀ B`, `C.trace ≤ (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace`.
* `Matrix.PosSemidef.buresSq_le_trace_sub_two_mul_trace`: Corollary
  `buresSq A B ≤ A.trace + B.trace - 2 * C.trace`.
* `Matrix.buresSq_nonneg`, `Matrix.buresSq_self`, `Matrix.buresSq_comm`:
  Nonnegativity, vanishing on the diagonal, and symmetry of `buresSq` on positive semidefinite
  matrices.
* `Matrix.trace_sqrt_mul_sqrt_comm`: Symmetry of the Bures fidelity trace
  `(CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace = (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace`.

## References

* {cite "dowson1982"}[D. C. Dowson and B. V. Landau, _The Fréchet distance between multivariate
  normal distributions_]
* {cite "gelbrich1990"}[M. Gelbrich, _On a formula for the L² Wasserstein metric between measures
  on Euclidean and Hilbert spaces_]
-/

@[expose] public section

namespace Matrix

open scoped Matrix MatrixOrder Topology

section BuresWasserstein

/-- The trace of a `2 × 2` block matrix equals the sum of the traces of its diagonal blocks. -/
private lemma trace_fromBlocks_aux {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp only [trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

/-- Embedding a positive semidefinite matrix `B` in the top-left corner of a zero-padded `2 × 2`
block matrix yields a positive semidefinite matrix. -/
private lemma posSemidef_fromBlocks_zero {n : Type*} [Finite n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    (fromBlocks B (0 : Matrix n n ℝ) 0 0).PosSemidef := by
  let _ : Fintype n := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (IsHermitian.fromBlocks hB.isHermitian conjTranspose_zero isHermitian_zero) fun x ↦ ?_
  have hq : star x ⬝ᵥ (fromBlocks B (0 : Matrix n n ℝ) 0 0 *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (B *ᵥ (x ∘ Sum.inl)) := by
    rw [fromBlocks_mulVec, dotProduct_block]
    simp only [zero_mulVec, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_zero]
    rfl
  rw [hq]
  exact hB.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

variable {n : Type*} [Fintype n]

/-- The Bures–Wasserstein squared distance between two real square matrices `A` and `B`, defined
via the continuous functional calculus square root `CFC.sqrt` as
`A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace`.

This definition is intended for positive semidefinite matrices `A` and `B`; for non-positive-
semidefinite inputs it returns a junk value (as `CFC.sqrt` defaults to `0` outside the positive
semidefinite cone). -/
noncomputable def buresSq (A B : Matrix n n ℝ) : ℝ :=
  open scoped Classical in
  A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace

/-- The continuous functional calculus square root of a positive definite real matrix is positive
definite. -/
private lemma posDef_sqrt {A : Matrix n n ℝ} (hA : A.PosDef) :
    (open scoped Classical in CFC.sqrt A).PosDef := by
  classical
  have hunit : IsUnit (CFC.sqrt A) :=
    (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit
  exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr hunit

/-- Positive definite core of the Bures–Wasserstein trace bound: if `A` and `B` are positive
definite and `fromBlocks A C Cᵀ B` is positive semidefinite, then
`C.trace ≤ (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace`. -/
private lemma trace_le_trace_sqrt_mul_sqrt_posDef {A B C : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBlock : (fromBlocks A C Cᵀ B).PosSemidef) :
    C.trace ≤ (open scoped Classical in CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace := by
  classical
  set S : Matrix n n ℝ := CFC.sqrt B
  have hS : S.PosDef := posDef_sqrt hB
  have hS_sq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hS_inv_mul : S⁻¹ * S = 1 := nonsing_inv_mul S hS_det
  have hS_mul_inv : S * S⁻¹ = 1 := mul_nonsing_inv S hS_det
  have hBAB : (S * A * S).PosDef := by
    have h1 : (Sᴴ * A * S).PosDef :=
      hA.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hS.isUnit)
    rwa [hS.isHermitian.eq] at h1
  set M : Matrix n n ℝ := CFC.sqrt (S * A * S)
  have hM : M.PosDef := posDef_sqrt hBAB
  have hM_sq : M * M = S * A * S := CFC.sqrt_mul_sqrt_self (S * A * S) hBAB.posSemidef.nonneg
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
  have hM_inv_mul : M⁻¹ * M = 1 := nonsing_inv_mul M hM_det
  set P : Matrix n n ℝ := S⁻¹ * M * S⁻¹
  have hP : P.PosDef := by
    have h1 : ((S⁻¹)ᴴ * M * S⁻¹).PosDef :=
      hM.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hS.inv.isUnit)
    rwa [hS.inv.isHermitian.eq] at h1
  have hP_inv : P⁻¹ = S * M⁻¹ * S := by
    apply inv_eq_left_inv
    calc (S * M⁻¹ * S) * (S⁻¹ * M * S⁻¹)
        = S * M⁻¹ * ((S * S⁻¹) * M) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S * (M⁻¹ * M) * S⁻¹ := by rw [hS_mul_inv, Matrix.one_mul, Matrix.mul_assoc S]
      _ = S * S⁻¹ := by rw [hM_inv_mul, Matrix.mul_one]
      _ = 1 := hS_mul_inv
  set Q : Matrix n n ℝ := CFC.sqrt P
  have hQ : Q.PosDef := posDef_sqrt hP
  have hQ_sq : Q * Q = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hQ_inv_mul : Q⁻¹ * Q = 1 := nonsing_inv_mul Q hQ_det
  have hQ_mul_inv : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hQ_det
  have hQ_inv_sq : Q⁻¹ * Q⁻¹ = P⁻¹ := by
    symm
    apply inv_eq_left_inv
    rw [← hQ_sq, Matrix.mul_assoc, ← Matrix.mul_assoc Q⁻¹ Q Q, hQ_inv_mul, Matrix.one_mul,
      hQ_inv_mul]
  set X : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks Q⁻¹ 0 (-Q) 0
  have htr_nonneg : 0 ≤ (Xᴴ * fromBlocks A C Cᵀ B * X).trace :=
    (hBlock.conjTranspose_mul_mul_same X).trace_nonneg
  have hX_mul : Xᴴ * fromBlocks A C Cᵀ B * X =
      fromBlocks (Q⁻¹ * A * Q⁻¹ - Q * Cᵀ * Q⁻¹ - Q⁻¹ * C * Q + Q * B * Q) 0 0 0 := by
    have hX_ct : Xᴴ = fromBlocks Q⁻¹ (-Q) 0 0 := by
      dsimp only [X]
      rw [fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_zero,
        hQ.inv.isHermitian.eq, hQ.isHermitian.eq]
    rw [hX_ct]
    dsimp only [X]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [mul_zero, zero_mul, add_zero, add_mul, neg_mul, mul_neg, neg_zero]
    congr 1
    abel
  rw [hX_mul, trace_fromBlocks_aux, trace_zero n ℝ, add_zero] at htr_nonneg
  have htr₁ : (Q⁻¹ * A * Q⁻¹).trace = M.trace := by
    calc (Q⁻¹ * A * Q⁻¹).trace
        = (Q⁻¹ * Q⁻¹ * A).trace := trace_mul_cycle Q⁻¹ A Q⁻¹
      _ = (S * M⁻¹ * S * A).trace := by rw [hQ_inv_sq, hP_inv]
      _ = (M⁻¹ * (S * A * S)).trace := by
          rw [Matrix.mul_assoc S M⁻¹ S, Matrix.mul_assoc S (M⁻¹ * S) A,
            trace_mul_comm S ((M⁻¹ * S) * A)]
          simp only [Matrix.mul_assoc]
      _ = (M⁻¹ * (M * M)).trace := by rw [← hM_sq]
      _ = M.trace := by rw [← Matrix.mul_assoc, hM_inv_mul, Matrix.one_mul]
  have htr₂ : (Q * B * Q).trace = M.trace := by
    calc (Q * B * Q).trace
        = (Q * Q * B).trace := trace_mul_cycle Q B Q
      _ = (S⁻¹ * M * S⁻¹ * (S * S)).trace := by rw [hQ_sq, ← hS_sq]
      _ = (S⁻¹ * M * (S⁻¹ * S) * S).trace := by simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * M * S).trace := by rw [hS_inv_mul, Matrix.mul_one]
      _ = (S * S⁻¹ * M).trace := trace_mul_cycle S⁻¹ M S
      _ = M.trace := by rw [hS_mul_inv, Matrix.one_mul]
  have htr₃ : (Q * Cᵀ * Q⁻¹).trace = C.trace := by
    rw [trace_mul_cycle Q Cᵀ Q⁻¹, hQ_inv_mul, Matrix.one_mul, trace_transpose]
  have htr₄ : (Q⁻¹ * C * Q).trace = C.trace := by
    rw [trace_mul_cycle Q⁻¹ C Q, hQ_mul_inv, Matrix.one_mul]
  simp only [trace_add, trace_sub, htr₁, htr₂, htr₃, htr₄] at htr_nonneg
  linarith

/-- For positive definite `A` and `B`, there exists a cross-block `C` such that
`fromBlocks A C Cᵀ B` is positive semidefinite and
`C.trace = (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace`. -/
private lemma exists_optimal_cross_posDef {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ∃ C : Matrix n n ℝ,
      (fromBlocks A C Cᵀ B).PosSemidef ∧
      C.trace = (open scoped Classical in CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace := by
  classical
  set S : Matrix n n ℝ := CFC.sqrt B
  have hS : S.PosDef := posDef_sqrt hB
  have hS_sq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hS_inv_mul : S⁻¹ * S = 1 := nonsing_inv_mul S hS_det
  have hS_mul_inv : S * S⁻¹ = 1 := mul_nonsing_inv S hS_det
  have hBAB : (S * A * S).PosDef := by
    have h1 : (Sᴴ * A * S).PosDef :=
      hA.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hS.isUnit)
    rwa [hS.isHermitian.eq] at h1
  set M : Matrix n n ℝ := CFC.sqrt (S * A * S)
  have hM : M.PosDef := posDef_sqrt hBAB
  have hM_sq : M * M = S * A * S := CFC.sqrt_mul_sqrt_self (S * A * S) hBAB.posSemidef.nonneg
  set P : Matrix n n ℝ := S⁻¹ * M * S⁻¹
  have hP : P.PosDef := by
    have h1 : ((S⁻¹)ᴴ * M * S⁻¹).PosDef :=
      hM.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hS.inv.isUnit)
    rwa [hS.inv.isHermitian.eq] at h1
  have hPBP : P * B * P = A := by
    calc (S⁻¹ * M * S⁻¹) * B * (S⁻¹ * M * S⁻¹)
        = S⁻¹ * M * (S⁻¹ * S) * (S * S⁻¹) * M * S⁻¹ := by
            rw [← hS_sq]
            simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (M * M) * S⁻¹ := by
            rw [hS_inv_mul, Matrix.mul_one, hS_mul_inv, Matrix.mul_one, Matrix.mul_assoc S⁻¹]
      _ = (S⁻¹ * S) * A * (S * S⁻¹) := by
            rw [hM_sq]
            simp only [Matrix.mul_assoc]
      _ = A := by rw [hS_inv_mul, hS_mul_inv, Matrix.one_mul, Matrix.mul_one]
  have hCt : (P * B)ᵀ = B * P := by
    rw [transpose_mul, hB.isHermitian.isSymm.eq, hP.isHermitian.isSymm.eq]
  set Y : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks P 0 1 0
  have hY_mul : Y * fromBlocks B 0 0 0 * Yᴴ = fromBlocks A (P * B) (P * B)ᵀ B := by
    have hY_ct : Yᴴ = fromBlocks P 1 0 0 := by
      dsimp only [Y]
      rw [fromBlocks_conjTranspose, hP.isHermitian.eq, conjTranspose_one, conjTranspose_zero]
    rw [hY_ct]
    dsimp only [Y]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [mul_zero, add_zero, one_mul, mul_one]
    rw [hPBP, ← hCt]
  have hBlock : (fromBlocks A (P * B) (P * B)ᵀ B).PosSemidef := by
    rw [← hY_mul]
    exact (posSemidef_fromBlocks_zero hB.posSemidef).mul_mul_conjTranspose_same Y
  have htr : (P * B).trace = M.trace := by
    calc (S⁻¹ * M * S⁻¹ * B).trace
        = (S⁻¹ * M * (S⁻¹ * S) * S).trace := by
            rw [← hS_sq]
            simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * M * S).trace := by rw [hS_inv_mul, Matrix.mul_one]
      _ = (S * S⁻¹ * M).trace := trace_mul_cycle S⁻¹ M S
      _ = M.trace := by rw [hS_mul_inv, Matrix.one_mul]
  exact ⟨P * B, hBlock, htr⟩

open scoped Matrix.Norms.L2Operator in
/-- Continuity on `[0, ∞)` of the regularized Bures trace functional
`ε ↦ tr(((B + ε I)^{1/2} (A + ε I) (B + ε I)^{1/2})^{1/2})` for positive semidefinite `A, B`. -/
private lemma continuousOn_buresTrace [DecidableEq n] (A B : Matrix n n ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ContinuousOn
      (fun ε : ℝ ↦
        (CFC.sqrt (CFC.sqrt (B + ε • (1 : Matrix n n ℝ)) * (A + ε • 1) *
          CFC.sqrt (B + ε • 1))).trace)
      (Set.Ici 0) := by
  have hB_cont : Continuous (fun ε : ℝ ↦ B + ε • (1 : Matrix n n ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hA_cont : Continuous (fun ε : ℝ ↦ A + ε • (1 : Matrix n n ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hB_maps : Set.MapsTo (fun ε : ℝ ↦ B + ε • (1 : Matrix n n ℝ)) (Set.Ici 0)
      {M : Matrix n n ℝ | 0 ≤ M} := fun ε hε ↦
    (hB.add (PosSemidef.one.smul hε)).nonneg
  have hS_cont : ContinuousOn (fun ε : ℝ ↦ CFC.sqrt (B + ε • (1 : Matrix n n ℝ))) (Set.Ici 0) :=
    (CFC.continuousOn_sqrt (A := Matrix n n ℝ)).comp hB_cont.continuousOn hB_maps
  have hBAB_cont : ContinuousOn
      (fun ε : ℝ ↦ CFC.sqrt (B + ε • (1 : Matrix n n ℝ)) * (A + ε • 1) *
        CFC.sqrt (B + ε • 1))
      (Set.Ici 0) :=
    (hS_cont.mul hA_cont.continuousOn).mul hS_cont
  have hBAB_maps : Set.MapsTo
      (fun ε : ℝ ↦ CFC.sqrt (B + ε • (1 : Matrix n n ℝ)) * (A + ε • 1) *
        CFC.sqrt (B + ε • 1))
      (Set.Ici 0) {M : Matrix n n ℝ | 0 ≤ M} := by
    intro ε hε
    set S := CFC.sqrt (B + ε • (1 : Matrix n n ℝ))
    have hS_herm : Sᴴ = S :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B + ε • (1 : Matrix n n ℝ)))).isHermitian.eq
    have hAε : (A + ε • (1 : Matrix n n ℝ)).PosSemidef := hA.add (PosSemidef.one.smul hε)
    have hpsd : (Sᴴ * (A + ε • (1 : Matrix n n ℝ)) * S).PosSemidef :=
      hAε.conjTranspose_mul_mul_same S
    rw [hS_herm] at hpsd
    exact hpsd.nonneg
  have hM_cont : ContinuousOn
      (fun ε : ℝ ↦ CFC.sqrt (CFC.sqrt (B + ε • (1 : Matrix n n ℝ)) * (A + ε • 1) *
        CFC.sqrt (B + ε • 1)))
      (Set.Ici 0) :=
    (CFC.continuousOn_sqrt (A := Matrix n n ℝ)).comp hBAB_cont hBAB_maps
  exact (continuous_id : Continuous fun M : Matrix n n ℝ ↦ M).matrix_trace.comp_continuousOn'
    hM_cont

/-- Right-hand limit as `ε → 0⁺` of the regularized Bures trace functional for positive
semidefinite matrices `A` and `B`. -/
private lemma tendsto_buresTrace [DecidableEq n] (A B : Matrix n n ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        (CFC.sqrt (CFC.sqrt (B + ε • (1 : Matrix n n ℝ)) * (A + ε • 1) *
          CFC.sqrt (B + ε • 1))).trace)
      (𝓝[>] 0) (𝓝 ((CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace)) := by
  have h0 : Filter.Tendsto
      (fun ε : ℝ ↦
        (CFC.sqrt (CFC.sqrt (B + ε • (1 : Matrix n n ℝ)) * (A + ε • 1) *
          CFC.sqrt (B + ε • 1))).trace)
      (𝓝[≥] 0)
      (𝓝 ((CFC.sqrt (CFC.sqrt (B + (0 : ℝ) • (1 : Matrix n n ℝ)) *
        (A + (0 : ℝ) • 1) * CFC.sqrt (B + (0 : ℝ) • 1))).trace)) :=
    (continuousOn_buresTrace A B hA hB).continuousWithinAt Set.self_mem_Ici
  simpa only [zero_smul, add_zero] using h0.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- **Bures–Wasserstein trace inequality** (Dowson–Landau 1982; Gelbrich 1990): for any real
matrices `A, B, C : Matrix n n ℝ` whose `2 × 2` block matrix `fromBlocks A C Cᵀ B` is
positive semidefinite (including singular or rank-deficient `A, B`),
`C.trace ≤ (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace`. -/
theorem PosSemidef.trace_le_trace_sqrt_mul_sqrt {A B C : Matrix n n ℝ}
    (hBlock : (fromBlocks A C Cᵀ B).PosSemidef) :
    C.trace ≤ (open scoped Classical in CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace := by
  classical
  have hA : A.PosSemidef := by
    have h1 := hBlock.submatrix (Sum.inl : n → n ⊕ n)
    have heq : (fromBlocks A C Cᵀ B).submatrix Sum.inl Sum.inl = A := by
      ext i j
      rfl
    rwa [heq] at h1
  have hB : B.PosSemidef := by
    have h1 := hBlock.submatrix (Sum.inr : n → n ⊕ n)
    have heq : (fromBlocks A C Cᵀ B).submatrix Sum.inr Sum.inr = B := by
      ext i j
      rfl
    rwa [heq] at h1
  refine ge_of_tendsto (tendsto_buresTrace A B hA hB) ?_
  refine Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
  have hAε : (A + ε • (1 : Matrix n n ℝ)).PosDef :=
    PosDef.posSemidef_add hA (PosDef.one.smul hε)
  have hBε : (B + ε • (1 : Matrix n n ℝ)).PosDef :=
    PosDef.posSemidef_add hB (PosDef.one.smul hε)
  have hBlock_eq : fromBlocks (A + ε • (1 : Matrix n n ℝ)) C Cᵀ (B + ε • 1) =
      fromBlocks A C Cᵀ B + ε • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
    rw [← fromBlocks_one (l := n) (m := n), fromBlocks_smul, fromBlocks_add]
    simp only [smul_zero, add_zero]
  have hBlock_ε : (fromBlocks (A + ε • (1 : Matrix n n ℝ)) C Cᵀ (B + ε • 1)).PosSemidef := by
    rw [hBlock_eq]
    exact hBlock.add (PosSemidef.one.smul hε.le)
  exact trace_le_trace_sqrt_mul_sqrt_posDef hAε hBε hBlock_ε

/-- Immediate corollary of `PosSemidef.trace_le_trace_sqrt_mul_sqrt`: whenever
`fromBlocks A C Cᵀ B` is positive semidefinite,
`buresSq A B ≤ A.trace + B.trace - 2 * C.trace`. -/
lemma PosSemidef.buresSq_le_trace_sub_two_mul_trace {A B C : Matrix n n ℝ}
    (hBlock : (fromBlocks A C Cᵀ B).PosSemidef) :
    buresSq A B ≤ A.trace + B.trace - 2 * C.trace := by
  unfold buresSq
  have hle := hBlock.trace_le_trace_sqrt_mul_sqrt
  linarith

/-- Nonnegativity of `buresSq A B` for positive definite matrices `A` and `B`. -/
private lemma buresSq_nonneg_posDef {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ buresSq A B := by
  classical
  obtain ⟨C, hBlock, htr⟩ := exists_optimal_cross_posDef hA hB
  set Z : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 0 (-1) 0
  have hZ_nonneg : 0 ≤ (Zᴴ * fromBlocks A C Cᵀ B * Z).trace :=
    (hBlock.conjTranspose_mul_mul_same Z).trace_nonneg
  have hZ_mul : Zᴴ * fromBlocks A C Cᵀ B * Z = fromBlocks (A - Cᵀ - C + B) 0 0 0 := by
    have hZ_ct : Zᴴ = fromBlocks 1 (-1) 0 0 := by
      dsimp only [Z]
      rw [fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_one, conjTranspose_zero]
    rw [hZ_ct]
    dsimp only [Z]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [mul_zero, zero_mul, add_zero, neg_mul, mul_neg, one_mul, mul_one, neg_zero]
    congr 1
    abel
  rw [hZ_mul, trace_fromBlocks_aux, trace_zero n ℝ, add_zero, trace_add, trace_sub, trace_sub,
    trace_transpose] at hZ_nonneg
  unfold buresSq
  linarith

/-- The Bures–Wasserstein squared distance between positive semidefinite matrices is nonnegative. -/
lemma buresSq_nonneg {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ buresSq A B := by
  classical
  have htend_A : Filter.Tendsto (fun ε : ℝ ↦ (A + ε • (1 : Matrix n n ℝ)).trace)
      (𝓝[>] 0) (𝓝 A.trace) := by
    have hcont : Continuous (fun ε : ℝ ↦ (A + ε • (1 : Matrix n n ℝ)).trace) :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_trace
    simpa only [zero_smul, add_zero] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have htend_B : Filter.Tendsto (fun ε : ℝ ↦ (B + ε • (1 : Matrix n n ℝ)).trace)
      (𝓝[>] 0) (𝓝 B.trace) := by
    have hcont : Continuous (fun ε : ℝ ↦ (B + ε • (1 : Matrix n n ℝ)).trace) :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_trace
    simpa only [zero_smul, add_zero] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have htend_bw : Filter.Tendsto
      (fun ε : ℝ ↦ buresSq (A + ε • (1 : Matrix n n ℝ)) (B + ε • 1))
      (𝓝[>] 0) (𝓝 (buresSq A B)) :=
    (htend_A.add htend_B).sub ((tendsto_buresTrace A B hA hB).const_mul 2)
  refine ge_of_tendsto htend_bw ?_
  refine Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
  exact buresSq_nonneg_posDef
    (PosDef.posSemidef_add hA (PosDef.one.smul hε))
    (PosDef.posSemidef_add hB (PosDef.one.smul hε))

/-- The Bures–Wasserstein squared distance from a positive semidefinite matrix to itself is `0`. -/
lemma buresSq_self {A : Matrix n n ℝ} (hA : A.PosSemidef) : buresSq A A = 0 := by
  classical
  unfold buresSq
  have hS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hprod : CFC.sqrt A * A * CFC.sqrt A = A * A := by
    calc CFC.sqrt A * A * CFC.sqrt A
        = CFC.sqrt A * (CFC.sqrt A * CFC.sqrt A) * CFC.sqrt A := by rw [hS]
      _ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A * CFC.sqrt A) := by
            simp only [Matrix.mul_assoc]
      _ = A * A := by rw [hS]
  rw [hprod, CFC.sqrt_mul_self A hA.nonneg]
  ring

/-- Symmetry of the Bures fidelity trace on positive semidefinite matrices:
`(CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace` equals
`(CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace`. -/
lemma trace_sqrt_mul_sqrt_comm {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (open scoped Classical in CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace =
      (open scoped Classical in CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace := by
  classical
  have hle : ∀ {X Y : Matrix n n ℝ}, X.PosSemidef → Y.PosSemidef →
      (CFC.sqrt (CFC.sqrt Y * X * CFC.sqrt Y)).trace ≤
        (CFC.sqrt (CFC.sqrt X * Y * CFC.sqrt X)).trace := by
    intro X Y hX hY
    refine le_of_tendsto_of_tendsto (tendsto_buresTrace X Y hX hY)
      (tendsto_buresTrace Y X hY hX) ?_
    refine Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
    have hXε : (X + ε • (1 : Matrix n n ℝ)).PosDef :=
      PosDef.posSemidef_add hX (PosDef.one.smul hε)
    have hYε : (Y + ε • (1 : Matrix n n ℝ)).PosDef :=
      PosDef.posSemidef_add hY (PosDef.one.smul hε)
    obtain ⟨C, hBlock, htr⟩ := exists_optimal_cross_posDef hXε hYε
    have hSwap : (fromBlocks (Y + ε • (1 : Matrix n n ℝ)) Cᵀ C (X + ε • 1)).PosSemidef := by
      have h1 := hBlock.submatrix (Sum.swap : n ⊕ n → n ⊕ n)
      rwa [fromBlocks_submatrix_sum_swap_sum_swap] at h1
    have hSwap' :
        (fromBlocks (Y + ε • (1 : Matrix n n ℝ)) Cᵀ Cᵀᵀ (X + ε • 1)).PosSemidef := by
      rwa [transpose_transpose]
    have hbound := trace_le_trace_sqrt_mul_sqrt_posDef hYε hXε hSwap'
    rwa [trace_transpose, htr] at hbound
  exact le_antisymm (hle hA hB) (hle hB hA)

/-- The Bures–Wasserstein squared distance is symmetric on positive semidefinite matrices. -/
lemma buresSq_comm {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresSq A B = buresSq B A := by
  unfold buresSq
  rw [add_comm A.trace B.trace, trace_sqrt_mul_sqrt_comm hA hB]

end BuresWasserstein

end Matrix
