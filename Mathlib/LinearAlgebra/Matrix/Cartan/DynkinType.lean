/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Dynkin types

This file defines the types `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂` of the Cartan matrices of finite
type, and the predicate that a matrix is one of their Cartan matrices after relabelling.

## Main definitions

* `CartanMatrix.DynkinType`: the types `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`.
* `CartanMatrix.DynkinType.cartanMatrix`: the Cartan matrix of a Dynkin type.
* `CartanMatrix.DynkinType.dual`: the dual of a Dynkin type, which swaps `Bₙ` and `Cₙ`.
* `Matrix.IsOfType`: `M` is, after relabelling, the Cartan matrix of the Dynkin type `t`.
* `Matrix.HasDynkinType`: `M` is of some Dynkin type.

## Main results

* `Matrix.IsOfType.submatrix_iff`: being of type `t` is invariant under relabelling.
* `Matrix.IsOfType.transpose`: the transpose of a matrix of type `t` is of type `t.dual`.
-/

public section

namespace CartanMatrix

/-- The types `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂` of the Cartan matrices of finite type. -/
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

namespace DynkinType

/-- The rank of a Dynkin type: the size of its Cartan matrix. -/
def rank : DynkinType → ℕ
  | .A n | .B n | .C n | .D n => n
  | .E₆ => 6
  | .E₇ => 7
  | .E₈ => 8
  | .F₄ => 4
  | .G₂ => 2

/-- The Cartan matrix of a Dynkin type. -/
def cartanMatrix : (t : DynkinType) → Matrix (Fin t.rank) (Fin t.rank) ℤ
  | .A n => A n
  | .B n => B n
  | .C n => C n
  | .D n => D n
  | .E₆ => E 6
  | .E₇ => E 7
  | .E₈ => E 8
  | .F₄ => F₄
  | .G₂ => G₂

/-- The dual of a Dynkin type. -/
protected def dual : DynkinType → DynkinType
  | .B n => .C n
  | .C n => .B n
  | t => t

@[simp] lemma dual_dual (t : DynkinType) : t.dual.dual = t := by cases t <;> rfl

end DynkinType

end CartanMatrix

namespace Matrix

open CartanMatrix

variable {ι κ : Type*} {M : Matrix ι ι ℤ} {t : DynkinType}

/-- `M` is, after relabelling, the Cartan matrix of the Dynkin type `t`. -/
def IsOfType (M : Matrix ι ι ℤ) (t : DynkinType) : Prop :=
  ∃ e : ι ≃ Fin t.rank, M = t.cartanMatrix.submatrix e e

/-- `M` is, after relabelling, one of the Cartan matrices `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`. -/
abbrev HasDynkinType (M : Matrix ι ι ℤ) : Prop :=
  ∃ t : DynkinType, M.IsOfType t

lemma isOfType_cartanMatrix (t : DynkinType) : t.cartanMatrix.IsOfType t :=
  ⟨.refl _, rfl⟩

lemma isOfType_transpose_cartanMatrix (t : DynkinType) : t.cartanMatrixᵀ.IsOfType t.dual := by
  cases t
  case F₄ => exact ⟨Fin.revPerm, by decide⟩
  case G₂ => exact ⟨Fin.revPerm, by decide⟩
  case A n => exact ⟨.refl _, A_transpose n⟩
  case B n => exact ⟨.refl _, B_transpose n⟩
  case C n => exact ⟨.refl _, C_transpose n⟩
  case D n => exact ⟨.refl _, D_transpose n⟩
  all_goals exact ⟨.refl _, E_transpose _⟩

namespace IsOfType

lemma of_eq_submatrix {K : Matrix κ κ ℤ} (σ : ι ≃ κ) (h : M = K.submatrix σ σ)
    (hK : K.IsOfType t) : M.IsOfType t := by
  obtain ⟨e, rfl⟩ := hK
  exact ⟨σ.trans e, by simp [h]⟩

@[simp] lemma submatrix_iff (σ : κ ≃ ι) : (M.submatrix σ σ).IsOfType t ↔ M.IsOfType t :=
  ⟨.of_eq_submatrix σ.symm (by simp), .of_eq_submatrix σ rfl⟩

lemma transpose (h : M.IsOfType t) : Mᵀ.IsOfType t.dual := by
  obtain ⟨e, rfl⟩ := h
  exact .of_eq_submatrix e (transpose_submatrix _ _ _) (isOfType_transpose_cartanMatrix t)

lemma hasDynkinType (h : M.IsOfType t) : M.HasDynkinType := ⟨t, h⟩

end IsOfType

namespace HasDynkinType

lemma of_eq_submatrix {K : Matrix κ κ ℤ} (σ : ι ≃ κ) (h : M = K.submatrix σ σ)
    (hK : K.HasDynkinType) : M.HasDynkinType :=
  hK.imp fun _ ↦ .of_eq_submatrix σ h

@[simp] lemma submatrix_iff (σ : κ ≃ ι) : (M.submatrix σ σ).HasDynkinType ↔ M.HasDynkinType := by
  simp [HasDynkinType]

lemma transpose (h : M.HasDynkinType) : Mᵀ.HasDynkinType :=
  h.elim fun _ h ↦ h.transpose.hasDynkinType

end HasDynkinType

end Matrix
