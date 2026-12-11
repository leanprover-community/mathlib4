/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ZMatrix

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Bonds in finite Cartan matrices

Humphreys classifies Dynkin diagrams using the unit vectors along the simple roots, whose Gram
matrix has entries `-√(Mᵢⱼ Mⱼᵢ) / 2`. This file proves the inequality that his argument relies on
without leaving `ℤ`: instead of unit vectors it uses the positive definite integer form
`xᵀ (D M) x`, where `D` is a positive diagonal symmetriser of `M`.

If `s` is a path joined by simple bonds and `t` is disjoint from `s`, then the numbers of bonds
`Mᵢⱼ Mⱼᵢ` between `s` and `t` add up to less than `4`.

Taking `s` to be a single node gives Humphreys' step (4); taking `s` to be a path gives his steps
(6) and (7) without having to contract the path.

## Main results

* `Matrix.IsFiniteCartan.sum_mul_lt_four`: the inequality for a set on which the symmetriser is
  constant.
* `Matrix.IsFiniteCartan.sum_mul_lt_four_of_path`: the inequality for a path of simple bonds.
* `Matrix.IsFiniteCartan.sum_mul_lt_four_of_notMem`: a node has fewer than four bonds.

## References

* {cite "humphreys1972"}[J. Humphreys, _Introduction to Lie Algebras and Representation Theory_]
  §11.4
-/

public section

open Finset Function

namespace Matrix

variable {ι : Type*} {M : Matrix ι ι ℤ}

namespace IsGeneralizedCartan

variable (hM : M.IsGeneralizedCartan)
include hM

/-- Given a submatrix of a (generalized) Cartan matrix, the sum over entries does not increase if we
add a node connected to it. -/
lemma sum_insert_le [DecidableEq ι] {s : Finset ι} {k : ι} (hk : ∃ l ∈ s, M l k ≠ 0) :
    ∑ i ∈ insert k s, ∑ j ∈ insert k s, M i j ≤ ∑ i ∈ s, ∑ j ∈ s, M i j := by
  obtain ⟨l, hl, h⟩ := hk
  by_cases hk : k ∈ s; · simp [insert_eq_of_mem hk]
  have hlk : M l k < 0 := (hM.offDiag_nonpos l k (ne_of_mem_of_not_mem hl hk)).lt_of_ne h
  have : ∑ j ∈ s, M k j ≤ M k l := sum_le_apply_of_mem hM.offDiag_nonpos hk hl
  have : ∑ i ∈ s, M i k ≤ M l k := sum_le_apply_of_mem hM.transpose.offDiag_nonpos hk hl
  simp only [sum_insert hk, hM.diag, sum_add_distrib]
  linarith [hM.lt_zero_comm.mp hlk]

lemma sum_path_le {n : ℕ} (f : Fin (n + 1) → ι) (hf : Injective f)
    (hadj : ∀ i : Fin n, M (f i.castSucc) (f i.succ) ≠ 0) :
    ∑ i, ∑ j, M (f i) (f j) ≤ 2 := by
  classical
  suffices ∑ i ∈ univ.image f, ∑ j ∈ univ.image f, M i j ≤ 2 by simpa [sum_image hf.injOn]
  clear hf
  induction n with
  | zero => simp [hM.diag]
  | succ k ih =>
    rw [Fin.univ_castSuccEmb, cons_eq_insert, image_insert, map_eq_image, image_image]
    exact (hM.sum_insert_le ⟨_, mem_image_of_mem _ (mem_univ (Fin.last k)), hadj _⟩).trans
      (ih _ fun i ↦ hadj i.castSucc)

end IsGeneralizedCartan

namespace IsFiniteCartan

variable [Fintype ι] [DecidableEq ι] (hM : M.IsFiniteCartan)
include hM

/-- This is the inequality behind steps (4), (6) and (7) of {cite "humphreys1972"}[Humphreys,
_Introduction to Lie Algebras and Representation Theory_], §11.4. -/
theorem sum_mul_lt_four {d : ι → ℤ} (hd : (diagonal d * M).PosDef) {s t : Finset ι}
    (hst : Disjoint s t) (hc : d.IsConstOn s) (hq : ∑ i ∈ s, ∑ j ∈ s, M i j ≤ 2) :
    ∑ i ∈ t, ∑ j ∈ s, M j i * M i j < 4 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩; · simp
  have hsym := isSymm_diagonal_mul_iff.mp hd.isHermitian.isSymm
  have hd₀ (i : ι) : 0 < d i := by simpa [diagonal_mul, hM.diag] using hd.diag_pos (i := i)
  have hne {i j : ι} (hi : i ∈ s) (hj : j ∈ t) : i ≠ j := disjoint_iff_ne.mp hst i hi j hj
  set γ : ι → ℤ := fun j ↦ ∑ i ∈ s, M j i
  set e : ι → ℤ := fun k ↦ if k ∈ s then 1 else 0
  set w : ι → ℤ := fun k ↦ if k ∈ t then γ k else 0
  set X := ∑ j ∈ t, d j * γ j ^ 2
  set B := diagonal d * M
  have hBe : B *ᵥ e = d * γ := by ext; simp [B, e, γ, mulVec, dotProduct, mul_sum]
  have hee : e ⬝ᵥ B *ᵥ e = d i₀ * ∑ i ∈ s, ∑ j ∈ s, M i j := by
    simp only [hBe, dotProduct, e, Pi.mul_apply, boole_mul, sum_ite_mem, univ_inter, mul_sum]
    exact sum_congr rfl fun i hi ↦ by rw [hc.eq hi hi₀, ← mul_sum]
  have hwe : w ⬝ᵥ B *ᵥ e = X := by simp [hBe, dotProduct, w, X, sq, mul_left_comm]
  have hw (i : ι) : w i ≤ 0 := by
    by_cases hi : i ∈ t
    · simpa [w, hi, γ] using sum_nonpos fun s hs ↦ hM.offDiag_nonpos i s (hne hs hi).symm
    · simp [w, hi]
  have hww : w ⬝ᵥ B *ᵥ w ≤ 2 * X := by
    refine (dotProduct_mulVec_le (fun i j hij ↦ ?_) hw).trans_eq ?_
    · simpa [B] using mul_nonpos_of_nonneg_of_nonpos (hd₀ i).le (hM.offDiag_nonpos i j hij)
    · simp [B, hM.diag, w, X, mul_sum, ite_pow, mul_left_comm, mul_assoc]
  have hpos := hd.dotProduct_mulVec_pos (x := (2 : ℤ) • e - w) fun h ↦ by
    simpa [e, w, hi₀, disjoint_left.mp hst hi₀] using congrFun h i₀
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hd.isHermitian.isSymm.dotProduct_mulVec_comm (x := e) (y := w), hee, hwe] at hpos
  have hbond : d i₀ * ∑ j ∈ t, ∑ i ∈ s, M i j * M j i ≤ X := by
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have := sum_sq_le_sq_sum_of_nonneg (s := s) (f := (-M j ·)) fun i hi ↦
      neg_nonneg.mpr (hM.offDiag_nonpos j i (hne hi hj).symm)
    calc d i₀ * ∑ i ∈ s, M i j * M j i = d j * ∑ i ∈ s, M j i ^ 2 := by
          simp only [mul_sum]
          exact sum_congr rfl fun i hi ↦ by rw [← hc.eq hi hi₀, ← mul_assoc, hsym]; ring
      _ ≤ d j * γ j ^ 2 := mul_le_mul_of_nonneg_left (by simpa [γ] using this) (hd₀ j).le
  exact lt_of_mul_lt_mul_left (by linarith [mul_le_mul_of_nonneg_left hq (hd₀ i₀).le]) (hd₀ i₀).le

theorem sum_mul_lt_four_of_path {n : ℕ} (f : Fin (n + 1) → ι) (hf : Injective f)
    (h : ∀ i : Fin n, M (f i.castSucc) (f i.succ) * M (f i.succ) (f i.castSucc) = 1)
    {s : Finset ι} (hs : ∀ i, f i ∉ s) :
    ∑ j ∈ s, ∑ i, M (f i) j * M j (f i) < 4 := by
  obtain ⟨d, -, hd⟩ := hM.exists_posDef
  have hsym := isSymm_diagonal_mul_iff.mp hd.isHermitian.isSymm
  have hc : IsConst (d ∘ f) := Fin.isConst_iff_eq_succ.mpr fun i ↦ by
    grind [hsym (f i.castSucc) (f i.succ), hM.mul_eq_one_iff.mp (h i)]
  simpa only [sum_image hf.injOn] using hM.sum_mul_lt_four hd (s := univ.image f) (t := s)
    (by simpa [disjoint_left]) (.of_forall_eq _ (by simpa using (hc.eq · 0)))
    (by simpa only [sum_image hf.injOn] using
      hM.sum_path_le f hf fun i ↦ left_ne_zero_of_mul_eq_one (h i))

/-- This is step (4) of {cite "humphreys1972"}[Humphreys,
_Introduction to Lie Algebras and Representation Theory_], §11.4. -/
theorem sum_mul_lt_four_of_notMem {i : ι} {s : Finset ι} (hi : i ∉ s) :
    ∑ j ∈ s, M i j * M j i < 4 := by
  obtain ⟨d, -, hd⟩ := hM.exists_posDef
  simpa using hM.sum_mul_lt_four hd (s := {i}) (disjoint_singleton_left.mpr hi) (by simp)
    (by simp [hM.diag])

end IsFiniteCartan

end Matrix
