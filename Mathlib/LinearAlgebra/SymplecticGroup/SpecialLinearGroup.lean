/-
Copyright (c) 2026 Shirin Shafaie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shirin Shafaie
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The symplectic group on 2 × 2 matrices and the special linear group

For `n = 1`, the symplectic group is isomorphic to the special linear group:
$`\operatorname{Sp}_2(R) \cong \operatorname{SL}_2(R)`.

More precisely, for any commutative ring, a matrix indexed by `Fin 1 ⊕ Fin 1`
is symplectic if and only if its determinant is one.

## Main results

* `SymplecticGroup.mem_iff_det_eq_one`: a matrix indexed by `ι ⊕ ι`,
  where `ι` is a subsingleton type, is symplectic if and only if its determinant is one.
* `SymplecticGroup.subsingletonEquivSpecialLinearGroup`: for a subsingleton `ι`, the symplectic
  group is equivalent to the special linear group on `ι ⊕ ι`.
* `SymplecticGroup.finOneEquivSL2`: a group equivalence with $`\operatorname{SL}_2(R)`,
  indexed by `Fin 2`.
-/

public section

namespace SymplecticGroup

open Matrix

variable {R ι : Type*} [Subsingleton ι] [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A matrix indexed by `ι ⊕ ι`, where `ι` is a subsingleton type, is symplectic
if and only if its determinant is one. -/
theorem mem_iff_det_eq_one {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R} :
    M ∈ symplecticGroup ι R ↔ M.det = 1 := by
  refine ⟨det_eq_one, fun hdet ↦ ?_⟩
  rw [← fromBlocks_toBlocks M, fromBlocks_mem_iff]
  simp_rw [← Matrix.ext_iff, ← forall_and, Subsingleton.forall₂_iff]
  intro i
  have : Fintype.card (ι ⊕ ι) = 2 := by
    simp [Fintype.card_eq_one_of_forall_eq (fun _ ↦ Subsingleton.elim i _ |>.symm)]
  simpa [Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
    Fintype.sum_subsingleton _ i, det_of_card_eq_two M (i := Sum.inr i) (j := Sum.inl i) this,
    mul_comm] using hdet

variable (R) (ι)

/-- If `ι` is a subsingleton, the symplectic group is equivalent to the special linear group
on `ι ⊕ ι`. The underlying matrix is unchanged. -/
@[expose]
def subsingletonEquivSpecialLinearGroup :
    symplecticGroup ι R ≃* SpecialLinearGroup (ι ⊕ ι) R where
  __ := Equiv.subtypeEquivRight fun A ↦ mem_iff_det_eq_one (M := A)
  map_mul' _ _ := rfl

@[simp] lemma subsingletonEquivSpecialLinearGroup_apply (A : symplecticGroup ι R) :
    subsingletonEquivSpecialLinearGroup R ι A = .mk A (mem_iff_det_eq_one.mp (Subtype.mem A)) :=
  rfl

@[simp] lemma symm_subsingletonEquivSpecialLinearGroup_apply (A : SpecialLinearGroup (ι ⊕ ι) R) :
    (subsingletonEquivSpecialLinearGroup R ι).symm A = .mk A (mem_iff_det_eq_one.mpr A.det_coe) :=
  rfl

/-- The symplectic group on 2 × 2 matrices is equivalent to $`\operatorname{SL}_2(R)`.
The source matrices are indexed by `Fin 1 ⊕ Fin 1`, and the target matrices by `Fin 2`. -/
@[expose]
def finOneEquivSL2 :
    symplecticGroup (Fin 1) R ≃* SpecialLinearGroup (Fin 2) R :=
  (subsingletonEquivSpecialLinearGroup R (Fin 1)).trans
    (SpecialLinearGroup.reindex R finSumFinEquiv)

@[simp]
theorem finOneEquivSL2_apply_coe (A : symplecticGroup (Fin 1) R) :
    (finOneEquivSL2 R A : Matrix (Fin 2) (Fin 2) R) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :=
  rfl

@[simp]
theorem finOneEquivSL2_symm_apply_coe (A : SpecialLinearGroup (Fin 2) R) :
    ((finOneEquivSL2 R).symm A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) =
      Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (A : Matrix (Fin 2) (Fin 2) R) :=
  rfl

end SymplecticGroup
