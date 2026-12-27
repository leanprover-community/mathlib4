/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Standard

/-!
# Dynkin types

This file defines the types for working with finite-type Cartan matrices up to equivalence.

## Main definitions

* `DynkinType`: the types `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`.
* `Matrix.IsOfDynkinType`: `M` is, after relabelling, the Cartan matrix of the Dynkin type `t`.
* `Matrix.HasDynkinType`: `M` is of some Dynkin type.
-/

public section

open CartanMatrix

/-- The types `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂` of the Cartan matrices of finite type.

The lower bounds on `n` exclude the small cases that are empty, decomposable, or isomorphic to
another type, such as `C₂ ≅ B₂` and `D₃ ≅ A₃`. -/
inductive DynkinType
  | protected A (n : ℕ) (hn : 1 ≤ n := by lia)
  | protected B (n : ℕ) (hn : 2 ≤ n := by lia)
  | protected C (n : ℕ) (hn : 3 ≤ n := by lia)
  | protected D (n : ℕ) (hn : 4 ≤ n := by lia)
  | protected E₆
  | protected E₇
  | protected E₈
  | protected F₄
  | protected G₂

@[deprecated (since := "2026-12-24")]
protected alias CartanMatrix.DynkinType := DynkinType

namespace DynkinType

/-- The rank of a Dynkin type: the size of its Cartan matrix. -/
@[expose] def rank : DynkinType → ℕ
  | .A n _ | .B n _ | .C n _ | .D n _ => n
  | .E₆ => 6
  | .E₇ => 7
  | .E₈ => 8
  | .F₄ => 4
  | .G₂ => 2

instance (t : DynkinType) : NeZero t.rank := ⟨by cases t <;> simp [rank] <;> lia⟩

/-- The Cartan matrix of a Dynkin type. -/
@[expose] def cartanMatrix : (t : DynkinType) → Matrix (Fin t.rank) (Fin t.rank) ℤ
  | .A n _ => A n
  | .B n _ => B n
  | .C n _ => C n
  | .D n _ => D n
  | .E₆ => E 6
  | .E₇ => E 7
  | .E₈ => E 8
  | .F₄ => F₄
  | .G₂ => G₂

theorem isFiniteCartan_cartanMatrix : (t : DynkinType) → t.cartanMatrix.IsFiniteCartan
  | .A n _ => isFiniteCartan_A n
  | .B n _ => isFiniteCartan_B n
  | .C n _ => isFiniteCartan_C n
  | .D n _ => isFiniteCartan_D n
  | .E₆ => isFiniteCartan_E_six
  | .E₇ => isFiniteCartan_E_seven
  | .E₈ => isFiniteCartan_E_eight
  | .F₄ => isFiniteCartan_F₄
  | .G₂ => isFiniteCartan_G₂

theorem isIndecomposable_cartanMatrix : (t : DynkinType) → t.cartanMatrix.IsIndecomposable
  | .A n _ => isIndecomposable_A n
  | .B n _ => isIndecomposable_B n
  | .C n _ => isIndecomposable_C n
  | .D n _ => isIndecomposable_D n <| by lia
  | .E₆ => isIndecomposable_E_six
  | .E₇ => isIndecomposable_E_seven
  | .E₈ => isIndecomposable_E_eight
  | .F₄ => isIndecomposable_F₄
  | .G₂ => isIndecomposable_G₂

/-- The dual of a Dynkin type. It swaps `Bₙ` and `Cₙ` for `n ≥ 3`, and fixes everything else. -/
protected def dual : DynkinType → DynkinType
  | .B (n + 3) _ => .C (n + 3)
  | .C n hn => .B n
  | t => t

@[simp] lemma dual_dual : (t : DynkinType) → t.dual.dual = t
  | .B (_ + 3) _ | .B 2 _ | .C (_ + 3) _ => rfl
  | .B 0 h | .B 1 h | .C 0 h | .C 1 h | .C 2 h => by lia
  | .A .. | .D .. | .E₆ | .E₇ | .E₈ | .F₄ | .G₂ => rfl

@[simp] lemma dual_A (n : ℕ) (hn : 1 ≤ n) : (DynkinType.A n hn).dual = .A n := by
  simp [DynkinType.dual]

@[simp] lemma dual_B_two : (DynkinType.B 2).dual = .B 2 := by
  simp [DynkinType.dual]

@[simp] lemma dual_B (n : ℕ) (hn : 3 ≤ n) : (DynkinType.B n (by lia)).dual = .C n := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by lia⟩
  rfl

@[simp] lemma dual_C (n : ℕ) (hn : 3 ≤ n) : (DynkinType.C n hn).dual = .B n := by
  simp [DynkinType.dual]

@[simp] lemma dual_D (n : ℕ) (hn : 4 ≤ n) : (DynkinType.D n hn).dual = .D n := by
  simp [DynkinType.dual]

@[simp] lemma dual_E₆ : DynkinType.E₆.dual = .E₆ := by simp [DynkinType.dual]

@[simp] lemma dual_E₇ : DynkinType.E₇.dual = .E₇ := by simp [DynkinType.dual]

@[simp] lemma dual_E₈ : DynkinType.E₈.dual = .E₈ := by simp [DynkinType.dual]

@[simp] lemma dual_F₄ : DynkinType.F₄.dual = .F₄ := by simp [DynkinType.dual]

@[simp] lemma dual_G₂ : DynkinType.G₂.dual = .G₂ := by simp [DynkinType.dual]

@[simp] lemma rank_dual (t : DynkinType) : t.dual.rank = t.rank := by
  unfold DynkinType.dual
  split <;> rfl

end DynkinType

namespace Matrix

variable {ι κ : Type*} {M : Matrix ι ι ℤ} {t : DynkinType}

/-- `M` is, after relabelling, the Cartan matrix of the Dynkin type `t`. -/
@[expose] def IsOfDynkinType (M : Matrix ι ι ℤ) (t : DynkinType) : Prop :=
  ∃ e : ι ≃ Fin t.rank, M = t.cartanMatrix.submatrix e e

/-- `M` is, after relabelling, one of the Cartan matrices `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`. -/
abbrev HasDynkinType (M : Matrix ι ι ℤ) : Prop :=
  ∃ t : DynkinType, M.IsOfDynkinType t

lemma isOfDynkinType_cartanMatrix (t : DynkinType) : t.cartanMatrix.IsOfDynkinType t :=
  ⟨.refl _, rfl⟩

lemma isOfDynkinType_transpose_cartanMatrix :
    (t : DynkinType) → t.cartanMatrixᵀ.IsOfDynkinType t.dual
  | .A n _ => ⟨.refl _, A_transpose n⟩
  | .B 2 _ =>
    ⟨Fin.revPerm (n := 2), show (B 2)ᵀ = (B 2).submatrix Fin.revPerm Fin.revPerm by decide⟩
  | .B (n + 3) _ => ⟨.refl _, B_transpose _⟩
  | .B 0 h | .B 1 h => by lia
  | .C n _ => ⟨.refl _, C_transpose n⟩
  | .D n _ => ⟨.refl _, D_transpose n⟩
  | .E₆ | .E₇ | .E₈ => ⟨.refl _, E_transpose _⟩
  | .F₄ | .G₂ => ⟨Fin.revPerm, by decide⟩

namespace IsOfDynkinType

lemma hasDynkinType (h : M.IsOfDynkinType t) : M.HasDynkinType := ⟨t, h⟩

@[simp] lemma submatrix_iff (σ : κ ≃ ι) : (M.submatrix σ σ).IsOfDynkinType t ↔ M.IsOfDynkinType t :=
  ⟨fun ⟨e, he⟩ ↦ ⟨σ.symm.trans e, by simpa using congr(submatrix $he σ.symm σ.symm)⟩,
    fun ⟨e, he⟩ ↦ ⟨σ.trans e, by simp [he]⟩⟩

lemma transpose (h : M.IsOfDynkinType t) : Mᵀ.IsOfDynkinType t.dual := by
  obtain ⟨e, rfl⟩ := h
  simpa using isOfDynkinType_transpose_cartanMatrix t

@[simp] lemma transpose_iff : Mᵀ.IsOfDynkinType t ↔ M.IsOfDynkinType t.dual :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ by simpa using h.transpose⟩

end IsOfDynkinType

namespace HasDynkinType

@[simp] lemma submatrix_iff (σ : κ ≃ ι) : (M.submatrix σ σ).HasDynkinType ↔ M.HasDynkinType := by
  simp [HasDynkinType]

lemma transpose (h : M.HasDynkinType) : Mᵀ.HasDynkinType :=
  h.elim fun _ h ↦ h.transpose.hasDynkinType

@[simp] lemma transpose_iff : Mᵀ.HasDynkinType ↔ M.HasDynkinType :=
  ⟨fun h ↦ by simpa using h.transpose, transpose⟩

end HasDynkinType

end Matrix
