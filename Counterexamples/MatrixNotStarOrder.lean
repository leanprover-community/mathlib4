/-
Copyright (c) 2026 Monica Omar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar
-/
module

public import Mathlib.Algebra.Order.Star.Unitization
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # The Loewner order on matrices is not a star order on integers -/

public section

open Matrix

protected lemma Matrix.mem_starOrder_iff.{u} {n : Type u} {R : Type*} [Fintype n] [Semiring R]
    [StarRing R] {A : Matrix n n R} :
    A ∈ AddSubmonoid.starOrder (Matrix n n R) ↔
      ∃ (m : Type u) (_ : Fintype m) (B : Matrix m n R), A = Bᴴ * B := by
  rw [AddSubmonoid.mem_starOrder_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨m, _, B, hA⟩ ↦ ?_⟩
  · induction hA using AddSubmonoid.closure_induction with
    | mem _ h => obtain ⟨B, rfl⟩ := h; exact ⟨n, inferInstance, B, rfl⟩
    | zero => exact ⟨PEmpty, inferInstance, 0, by simp⟩
    | add _ _ _ _ h1 h2 =>
      obtain ⟨m1, _, B1, rfl⟩ := h1
      obtain ⟨m2, _, B2, rfl⟩ := h2
      exact ⟨m1 ⊕ m2, inferInstance, fromRows B1 B2, by ext; simp [Matrix.mul_apply]⟩
  · classical
    rw [hA]
    by_cases! IsEmpty n
    · simp [Subsingleton.elim B 0]
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have : Bᴴ * B = ∑ k, star (of (Pi.single i₀ (B k))) * of (Pi.single i₀ (B k)) := by
      ext; simp [Matrix.mul_apply, Pi.single_apply, ite_apply]
    rw [this]
    exact sum_mem fun _ _ ↦ AddSubmonoid.subset_closure <| by simp

lemma Matrix.PosSemidef.of_mem_starOrder {n R : Type*} [Fintype n] [Ring R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] {A : Matrix n n R}
    (hA : A ∈ AddSubmonoid.starOrder (Matrix n n R)) : A.PosSemidef := by
  obtain ⟨m, _, B, rfl⟩ := A.mem_starOrder_iff.mp hA
  exact posSemidef_conjTranspose_mul_self B

lemma CartanMatrix.E_six_ne_transpose_mul_self_ne {m : Type*} [Fintype m]
    (V : Matrix m (Fin 6) ℤ) : E 6 ≠ Vᵀ * V := sorry

/- Note: when we change the partial order instance on matrices, change the following to
something like:
`∃ A : Matrix (Fin 6) (Fin 6) ℤ, A.PosSemidef ∧ A ∉ AddSubmonoid.starOrder _` -/
open scoped MatrixOrder in
lemma Matrix.not_starOrderedRing_fin_six_int_of_loewnerOrder :
    ¬ StarOrderedRing (Matrix (Fin 6) (Fin 6) ℤ) := by
  intro
  apply StarOrderedRing.nonneg_iff (x := CartanMatrix.E 6).not.mpr
  · rw [← AddSubmonoid.mem_starOrder_iff, Matrix.mem_starOrder_iff]
    simp [CartanMatrix.E_six_ne_transpose_mul_self_ne]
  · exact CartanMatrix.posDef_E_six.posSemidef.nonneg
