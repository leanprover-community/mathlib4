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
* `Matrix.IsOfDynkinType`: `M` is, after relabelling, the Cartan matrix of the Dynkin type `t`.
* `Matrix.HasDynkinType`: `M` is of some Dynkin type.

## Main results

* `Matrix.IsOfDynkinType.submatrix_iff`: being of type `t` is invariant under relabelling.
* `Matrix.IsOfDynkinType.transpose`: the transpose of a matrix of type `t` is of type `t.dual`.
-/

public section

namespace CartanMatrix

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

namespace DynkinType

/-- The rank of a Dynkin type: the size of its Cartan matrix. -/
@[expose] def rank : DynkinType → ℕ
  | .A n _ | .B n _ | .C n _ | .D n _ => n
  | .E₆ => 6
  | .E₇ => 7
  | .E₈ => 8
  | .F₄ => 4
  | .G₂ => 2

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

/-- The dual of a Dynkin type. It swaps `Bₙ` and `Cₙ` for `n ≥ 3`, and fixes everything else. -/
protected def dual : DynkinType → DynkinType
  | .B (n + 3) _ => .C (n + 3)
  | .C n hn => .B n
  | t => t

@[simp] lemma dual_dual : (t : DynkinType) → t.dual.dual = t
  | .B (_ + 3) _ | .B 2 _ | .C (_ + 3) _ => rfl
  | .B 0 h | .B 1 h | .C 0 h | .C 1 h | .C 2 h => by lia
  | .A .. | .D .. | .E₆ | .E₇ | .E₈ | .F₄ | .G₂ => rfl

end DynkinType

end CartanMatrix

namespace Matrix

open CartanMatrix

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

lemma of_eq_submatrix {K : Matrix κ κ ℤ} (σ : ι ≃ κ) (h : M = K.submatrix σ σ)
    (hK : K.IsOfDynkinType t) : M.IsOfDynkinType t := by
  obtain ⟨e, rfl⟩ := hK
  exact ⟨σ.trans e, by simp [h]⟩

@[simp] lemma submatrix_iff (σ : κ ≃ ι) : (M.submatrix σ σ).IsOfDynkinType t ↔ M.IsOfDynkinType t :=
  ⟨.of_eq_submatrix σ.symm (by simp), .of_eq_submatrix σ rfl⟩

lemma transpose (h : M.IsOfDynkinType t) : Mᵀ.IsOfDynkinType t.dual := by
  obtain ⟨e, rfl⟩ := h
  exact .of_eq_submatrix e (transpose_submatrix _ _ _) (isOfDynkinType_transpose_cartanMatrix t)

@[simp] lemma transpose_iff : Mᵀ.IsOfDynkinType t ↔ M.IsOfDynkinType t.dual :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ by simpa using h.transpose⟩

lemma hasDynkinType (h : M.IsOfDynkinType t) : M.HasDynkinType := ⟨t, h⟩

end IsOfDynkinType

namespace HasDynkinType

lemma of_eq_submatrix {K : Matrix κ κ ℤ} (σ : ι ≃ κ) (h : M = K.submatrix σ σ)
    (hK : K.HasDynkinType) : M.HasDynkinType :=
  hK.imp fun _ ↦ .of_eq_submatrix σ h

@[simp] lemma submatrix_iff (σ : κ ≃ ι) : (M.submatrix σ σ).HasDynkinType ↔ M.HasDynkinType := by
  simp [HasDynkinType]

lemma transpose (h : M.HasDynkinType) : Mᵀ.HasDynkinType :=
  h.elim fun _ h ↦ h.transpose.hasDynkinType

@[simp] lemma transpose_iff : Mᵀ.HasDynkinType ↔ M.HasDynkinType :=
  ⟨fun h ↦ by simpa using h.transpose, transpose⟩

end HasDynkinType

end Matrix
