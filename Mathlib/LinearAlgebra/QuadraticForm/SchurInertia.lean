/-
Copyright (c) 2027 Rodrigo Roy Gómez-Mendoza. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Roy Gómez-Mendoza
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.QuadraticForm.Dual
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Hyperbolic-plane signature and Haynsworth inertia additivity

This file proves two foundational signature theorems:

1. **Hyperbolic-plane signature** (`QuadraticForm.sigPos_dualProd`,
   `QuadraticForm.sigNeg_dualProd`): on a finite-dimensional space `M` over an ordered field `𝕜`,
   the hyperbolic form `QuadraticForm.dualProd 𝕜 M` has balanced signature
   `(Module.finrank 𝕜 M, Module.finrank 𝕜 M)`.
2. **Haynsworth inertia additivity (1968)** via block-matrix Schur-complement congruence
   (`Matrix.toQuadraticForm'_fromBlocks₁₁_isometryEquiv`,
   `Matrix.sigPos_toQuadraticForm'_fromBlocks₁₁`, `Matrix.sigNeg_toQuadraticForm'_fromBlocks₁₁`,
   and the `22` block duals): for any symmetric block matrix `fromBlocks A B Bᵀ D` with symmetric
   invertible leading block `A`, its positive and negative signatures split additively as the
   signature of `A` plus the signature of its Schur complement `D - Bᵀ * A⁻¹ * B`.
-/

@[expose] public section

open QuadraticMap Matrix

namespace QuadraticForm

section HyperbolicSignature

variable {𝕜 M : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable [AddCommGroup M] [Module 𝕜 M] [FiniteDimensional 𝕜 M]

/-- The hyperbolic quadratic form `QuadraticForm.dualProd 𝕜 M` on `Module.Dual 𝕜 M × M` is
equivalent to the balanced split-signature weighted sum of squares with `finrank 𝕜 M` weights `+1`
and `finrank 𝕜 M` weights `-1`. -/
theorem dualProd_equivalent_weightedSumSquares :
    (QuadraticForm.dualProd 𝕜 M).Equivalent
      (weightedSumSquares 𝕜
        (Sum.elim (fun _ : Fin (Module.finrank 𝕜 M) ↦ (1 : 𝕜))
          (fun _ : Fin (Module.finrank 𝕜 M) ↦ (-1 : 𝕜)))) := by
  let d := Module.finrank 𝕜 M
  let b : Module.Basis (Fin d) 𝕜 M := Module.finBasis 𝕜 M
  let e : (Module.Dual 𝕜 M × M) ≃ₗ[𝕜] (Fin d ⊕ Fin d → 𝕜) :=
    (b.dualBasis.equivFun.prodCongr b.equivFun).trans
      { toFun := fun p ↦ Sum.elim
          (fun i ↦ (2 : 𝕜)⁻¹ * (p.fst i + p.snd i))
          (fun i ↦ (2 : 𝕜)⁻¹ * (p.fst i - p.snd i))
        invFun := fun v ↦
          (fun i ↦ v (Sum.inl i) + v (Sum.inr i), fun i ↦ v (Sum.inl i) - v (Sum.inr i))
        map_add' := fun p q ↦ by
          ext (i | i) <;> simp <;> ring
        map_smul' := fun r p ↦ by
          ext (i | i) <;> simp <;> ring
        left_inv := fun ⟨f, x⟩ ↦ by
          ext i <;> simp <;> ring
        right_inv := fun v ↦ by
          ext (i | i) <;> simp <;> ring }
  refine ⟨{ toLinearEquiv := e, map_app' := fun ⟨f, x⟩ ↦ ?_ }⟩
  have hfx : f x = ∑ i : Fin d, b.dualBasis.equivFun f i * b.equivFun x i := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.equivFun_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.Basis.dualBasis_repr, mul_comm]
  change weightedSumSquares 𝕜 (Sum.elim (fun _ : Fin d ↦ (1 : 𝕜)) (fun _ : Fin d ↦ (-1 : 𝕜)))
      (e (f, x)) = QuadraticForm.dualProd 𝕜 M (f, x)
  rw [QuadraticForm.dualProd_apply, hfx, weightedSumSquares_apply, Fintype.sum_sum_type]
  dsimp only [e, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul, one_mul, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The positive signature of the hyperbolic quadratic form `QuadraticForm.dualProd 𝕜 M` equals
`Module.finrank 𝕜 M`. -/
theorem sigPos_dualProd :
    sigPos (QuadraticForm.dualProd 𝕜 M) = Module.finrank 𝕜 M := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares
    (dualProd_equivalent_weightedSumSquares (𝕜 := 𝕜) (M := M))]
  have hset : {i : Fin (Module.finrank 𝕜 M) ⊕ Fin (Module.finrank 𝕜 M) |
      0 < Sum.elim (fun _ ↦ (1 : 𝕜)) (fun _ ↦ (-1 : 𝕜)) i} =
      Set.range Sum.inl := by
    ext (i | j)
    · simp
    · simp [not_lt_of_ge (show (-1 : 𝕜) ≤ 0 by linarith)]
  rw [hset, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- The negative signature of the hyperbolic quadratic form `QuadraticForm.dualProd 𝕜 M` equals
`Module.finrank 𝕜 M`. -/
theorem sigNeg_dualProd :
    sigNeg (QuadraticForm.dualProd 𝕜 M) = Module.finrank 𝕜 M := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    (dualProd_equivalent_weightedSumSquares (𝕜 := 𝕜) (M := M))]
  have hset : {i : Fin (Module.finrank 𝕜 M) ⊕ Fin (Module.finrank 𝕜 M) |
      Sum.elim (fun _ ↦ (1 : 𝕜)) (fun _ ↦ (-1 : 𝕜)) i < 0} =
      Set.range Sum.inr := by
    ext (i | j)
    · simp [not_lt_of_ge (show (0 : 𝕜) ≤ 1 by linarith)]
    · simp
  rw [hset, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]

end HyperbolicSignature

end QuadraticForm

namespace Matrix

section SchurCongruence

variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]

private lemma dotProduct_mulVec_fromBlocks₁₁ [DecidableEq m]
    {A : Matrix m m R} (B : Matrix m n R) (D : Matrix n n R)
    (hA : A.IsSymm) [Invertible A] (u : m → R) (v : n → R) :
    Sum.elim u v ⬝ᵥ fromBlocks A B Bᵀ D *ᵥ Sum.elim u v =
      (u + (A⁻¹ * B) *ᵥ v) ⬝ᵥ A *ᵥ (u + (A⁻¹ * B) *ᵥ v) +
        v ⬝ᵥ (D - Bᵀ * A⁻¹ * B) *ᵥ v := by
  have hAAinv : A * A⁻¹ = 1 := by
    rw [← invOf_eq_nonsing_inv A, mul_invOf_self]
  have hAinvA : A⁻¹ * A = 1 := by
    rw [← invOf_eq_nonsing_inv A, invOf_mul_self]
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
    rw [transpose_nonsing_inv, hA.eq]
  have hAu : A *ᵥ (u + (A⁻¹ * B) *ᵥ v) = A *ᵥ u + B *ᵥ v := by
    rw [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
  have hcross (w : m → R) : ((A⁻¹ * B) *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Bᵀ * A⁻¹) *ᵥ w := by
    rw [← vecMul_transpose, transpose_mul, hAinv_symm, dotProduct_mulVec]
  rw [hAu, add_dotProduct, hcross, mulVec_add, dotProduct_add, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc Bᵀ A⁻¹ A, hAinvA, Matrix.mul_one, sub_mulVec, dotProduct_sub]
  have hlhs : Sum.elim u v ⬝ᵥ fromBlocks A B Bᵀ D *ᵥ Sum.elim u v =
      u ⬝ᵥ (A *ᵥ u + B *ᵥ v) + v ⬝ᵥ (Bᵀ *ᵥ u + D *ᵥ v) := by
    rw [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    rfl
  rw [hlhs, dotProduct_add, dotProduct_add, dotProduct_add]
  abel

private lemma dotProduct_mulVec_fromBlocks₂₂ [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) {D : Matrix n n R}
    (hD : D.IsSymm) [Invertible D] (u : m → R) (v : n → R) :
    Sum.elim u v ⬝ᵥ fromBlocks A B Bᵀ D *ᵥ Sum.elim u v =
      u ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ u +
        (v + (D⁻¹ * Bᵀ) *ᵥ u) ⬝ᵥ D *ᵥ (v + (D⁻¹ * Bᵀ) *ᵥ u) := by
  have h := dotProduct_mulVec_fromBlocks₁₁ (A := D) Bᵀ A hD v u
  rw [transpose_transpose] at h
  have hswap : Sum.elim u v ⬝ᵥ fromBlocks A B Bᵀ D *ᵥ Sum.elim u v =
      Sum.elim v u ⬝ᵥ fromBlocks D Bᵀ B A *ᵥ Sum.elim v u := by
    rw [fromBlocks_mulVec, fromBlocks_mulVec, dotProduct, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
    simp [add_comm]
  rw [hswap, h, add_comm]

/-- Block-matrix Schur-complement congruence over any commutative ring `R` as an explicit
`QuadraticMap.IsometryEquiv` between `(fromBlocks A B Bᵀ D).toQuadraticForm'` and
`A.toQuadraticForm'.prod (D - Bᵀ * A⁻¹ * B).toQuadraticForm'`. -/
noncomputable def toQuadraticForm'_fromBlocks₁₁_isometryEquiv [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} (B : Matrix m n R) (D : Matrix n n R)
    (hA : A.IsSymm) [Invertible A] :
    (fromBlocks A B Bᵀ D).toQuadraticForm'.IsometryEquiv
      (A.toQuadraticForm'.prod (D - Bᵀ * A⁻¹ * B).toQuadraticForm') where
  toLinearEquiv :=
    { toFun := fun x ↦ (x ∘ Sum.inl + (A⁻¹ * B) *ᵥ (x ∘ Sum.inr), x ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim (p.fst - (A⁻¹ * B) *ᵥ p.snd) p.snd
      map_add' := fun x y ↦ by
        apply Prod.ext
        · change (x ∘ Sum.inl + y ∘ Sum.inl) + (A⁻¹ * B) *ᵥ (x ∘ Sum.inr + y ∘ Sum.inr) =
            (x ∘ Sum.inl + (A⁻¹ * B) *ᵥ (x ∘ Sum.inr)) +
              (y ∘ Sum.inl + (A⁻¹ * B) *ᵥ (y ∘ Sum.inr))
          rw [mulVec_add]; abel
        · rfl
      map_smul' := fun r x ↦ by
        apply Prod.ext
        · change r • (x ∘ Sum.inl) + (A⁻¹ * B) *ᵥ (r • (x ∘ Sum.inr)) =
            r • (x ∘ Sum.inl + (A⁻¹ * B) *ᵥ (x ∘ Sum.inr))
          rw [mulVec_smul, smul_add]
        · rfl
      left_inv := fun x ↦ by
        ext (i | j) <;> simp
      right_inv := fun ⟨u, v⟩ ↦ by
        ext i <;> simp }
  map_app' := fun x ↦ by
    simp only [QuadraticMap.prod_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
    have h := dotProduct_mulVec_fromBlocks₁₁ B D hA (x ∘ Sum.inl) (x ∘ Sum.inr)
    rw [Sum.elim_comp_inl_inr] at h
    exact h.symm

/-- Symmetric `22` block-matrix Schur-complement congruence over any commutative ring `R` as an
explicit `QuadraticMap.IsometryEquiv`. -/
noncomputable def toQuadraticForm'_fromBlocks₂₂_isometryEquiv [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) {D : Matrix n n R}
    (hD : D.IsSymm) [Invertible D] :
    (fromBlocks A B Bᵀ D).toQuadraticForm'.IsometryEquiv
      ((A - B * D⁻¹ * Bᵀ).toQuadraticForm'.prod D.toQuadraticForm') where
  toLinearEquiv :=
    { toFun := fun x ↦ (x ∘ Sum.inl, x ∘ Sum.inr + (D⁻¹ * Bᵀ) *ᵥ (x ∘ Sum.inl))
      invFun := fun p ↦ Sum.elim p.fst (p.snd - (D⁻¹ * Bᵀ) *ᵥ p.fst)
      map_add' := fun x y ↦ by
        apply Prod.ext
        · rfl
        · change (x ∘ Sum.inr + y ∘ Sum.inr) + (D⁻¹ * Bᵀ) *ᵥ (x ∘ Sum.inl + y ∘ Sum.inl) =
            (x ∘ Sum.inr + (D⁻¹ * Bᵀ) *ᵥ (x ∘ Sum.inl)) +
              (y ∘ Sum.inr + (D⁻¹ * Bᵀ) *ᵥ (y ∘ Sum.inl))
          rw [mulVec_add]; abel
      map_smul' := fun r x ↦ by
        apply Prod.ext
        · rfl
        · change r • (x ∘ Sum.inr) + (D⁻¹ * Bᵀ) *ᵥ (r • (x ∘ Sum.inl)) =
            r • (x ∘ Sum.inr + (D⁻¹ * Bᵀ) *ᵥ (x ∘ Sum.inl))
          rw [mulVec_smul, smul_add]
      left_inv := fun x ↦ by
        ext (i | j) <;> simp
      right_inv := fun ⟨u, v⟩ ↦ by
        ext i <;> simp }
  map_app' := fun x ↦ by
    simp only [QuadraticMap.prod_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
    have h := dotProduct_mulVec_fromBlocks₂₂ A B hD (x ∘ Sum.inl) (x ∘ Sum.inr)
    rw [Sum.elim_comp_inl_inr] at h
    exact h.symm

end SchurCongruence

section HaynsworthInertia

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

private lemma sigPos_prod_aux {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module 𝕜 M₁] [Module 𝕜 M₂] [FiniteDimensional 𝕜 M₁] [FiniteDimensional 𝕜 M₂]
    (Q₁ : QuadraticForm 𝕜 M₁) (Q₂ : QuadraticForm 𝕜 M₂) :
    sigPos (Q₁.prod Q₂) = sigPos Q₁ + sigPos Q₂ := by
  have : Invertible (2 : 𝕜) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨w₁, ⟨e₁⟩⟩ := Q₁.equivalent_weightedSumSquares
  obtain ⟨w₂, ⟨e₂⟩⟩ := Q₂.equivalent_weightedSumSquares
  have he : (Q₁.prod Q₂).Equivalent (weightedSumSquares 𝕜 (Sum.elim w₁ w₂)) := by
    refine ⟨(e₁.prod e₂).trans
      { toLinearEquiv := (LinearEquiv.sumArrowLequivProdArrow _ _ 𝕜 𝕜).symm
        map_app' := fun p ↦ by
          rw [QuadraticMap.prod_apply, weightedSumSquares_apply, weightedSumSquares_apply,
            weightedSumSquares_apply, Fintype.sum_sum_type]
          rfl }⟩
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares he,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e₁⟩,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e₂⟩]
  have hset : {i : Fin (Module.finrank 𝕜 M₁) ⊕ Fin (Module.finrank 𝕜 M₂) |
      0 < Sum.elim w₁ w₂ i} =
      (Sum.inl '' {i | 0 < w₁ i}) ∪ (Sum.inr '' {j | 0 < w₂ j}) := by
    ext (i | j) <;> simp
  rw [hset,
    Set.ncard_union_eq (Set.disjoint_left.mpr (by rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩; cases h)),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma sigNeg_prod_aux {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module 𝕜 M₁] [Module 𝕜 M₂] [FiniteDimensional 𝕜 M₁] [FiniteDimensional 𝕜 M₂]
    (Q₁ : QuadraticForm 𝕜 M₁) (Q₂ : QuadraticForm 𝕜 M₂) :
    sigNeg (Q₁.prod Q₂) = sigNeg Q₁ + sigNeg Q₂ := by
  have hneg : -(Q₁.prod Q₂) = (-Q₁).prod (-Q₂) := by
    ext ⟨x, y⟩; simp [QuadraticMap.prod_apply, add_comm]
  rw [← sigPos_neg, hneg, sigPos_prod_aux, sigPos_neg, sigPos_neg]

/-- **Haynsworth inertia additivity** (positive index, `11` Schur complement):
for a symmetric invertible leading block `A`,
`sigPos (fromBlocks A B Bᵀ D).toQuadraticForm' =
  sigPos A.toQuadraticForm' + sigPos (D - Bᵀ * A⁻¹ * B).toQuadraticForm'`. -/
theorem sigPos_toQuadraticForm'_fromBlocks₁₁ [DecidableEq m] [DecidableEq n]
    {A : Matrix m m 𝕜} (B : Matrix m n 𝕜) (D : Matrix n n 𝕜)
    (hA : A.IsSymm) [Invertible A] :
    sigPos (fromBlocks A B Bᵀ D).toQuadraticForm' =
      sigPos A.toQuadraticForm' + sigPos (D - Bᵀ * A⁻¹ * B).toQuadraticForm' := by
  rw [QuadraticMap.Equivalent.sigPos_eq ⟨toQuadraticForm'_fromBlocks₁₁_isometryEquiv B D hA⟩,
    sigPos_prod_aux]

/-- **Haynsworth inertia additivity** (negative index, `11` Schur complement). -/
theorem sigNeg_toQuadraticForm'_fromBlocks₁₁ [DecidableEq m] [DecidableEq n]
    {A : Matrix m m 𝕜} (B : Matrix m n 𝕜) (D : Matrix n n 𝕜)
    (hA : A.IsSymm) [Invertible A] :
    sigNeg (fromBlocks A B Bᵀ D).toQuadraticForm' =
      sigNeg A.toQuadraticForm' + sigNeg (D - Bᵀ * A⁻¹ * B).toQuadraticForm' := by
  rw [QuadraticMap.Equivalent.sigNeg_eq ⟨toQuadraticForm'_fromBlocks₁₁_isometryEquiv B D hA⟩,
    sigNeg_prod_aux]

/-- **Haynsworth inertia additivity** (positive index, `22` Schur complement). -/
theorem sigPos_toQuadraticForm'_fromBlocks₂₂ [DecidableEq m] [DecidableEq n]
    (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) {D : Matrix n n 𝕜}
    (hD : D.IsSymm) [Invertible D] :
    sigPos (fromBlocks A B Bᵀ D).toQuadraticForm' =
      sigPos (A - B * D⁻¹ * Bᵀ).toQuadraticForm' + sigPos D.toQuadraticForm' := by
  rw [QuadraticMap.Equivalent.sigPos_eq ⟨toQuadraticForm'_fromBlocks₂₂_isometryEquiv A B hD⟩,
    sigPos_prod_aux]

/-- **Haynsworth inertia additivity** (negative index, `22` Schur complement). -/
theorem sigNeg_toQuadraticForm'_fromBlocks₂₂ [DecidableEq m] [DecidableEq n]
    (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) {D : Matrix n n 𝕜}
    (hD : D.IsSymm) [Invertible D] :
    sigNeg (fromBlocks A B Bᵀ D).toQuadraticForm' =
      sigNeg (A - B * D⁻¹ * Bᵀ).toQuadraticForm' + sigNeg D.toQuadraticForm' := by
  rw [QuadraticMap.Equivalent.sigNeg_eq ⟨toQuadraticForm'_fromBlocks₂₂_isometryEquiv A B hD⟩,
    sigNeg_prod_aux]

end HaynsworthInertia

end Matrix
