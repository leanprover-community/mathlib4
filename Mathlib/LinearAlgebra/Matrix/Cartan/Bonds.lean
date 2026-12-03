/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bonds in finite Cartan matrices

Humphreys classifies Dynkin diagrams using the unit vectors along the simple roots, whose Gram
matrix has entries `-√(Mᵢⱼ Mⱼᵢ) / 2`. This file proves the inequality that his argument rests on
without leaving `ℤ`: instead of unit vectors it uses the positive definite integer form
`xᵀ (D M) x`, where `D` is a positive diagonal symmetriser of `M`.

If `S` is a path joined by simple bonds and `N` is disjoint from `S`, then the numbers of bonds
`Mₛⱼ Mⱼₛ` between `S` and `N` add up to less than `4`.

Taking `S` to be a single node gives Humphreys' step (4); taking `S` to be a path gives his steps
(6) and (7) without having to contract the path.

## Main results

* `Matrix.IsGeneralizedCartan.sum_mul_lt_four`: the inequality for a set on which the symmetriser is
  constant.
* `Matrix.IsFiniteCartan.path_sum_mul_lt_four`: the inequality for a path of simple bonds.
* `Matrix.IsFiniteCartan.sum_mul_lt_four_of_notMem`: a node carries fewer than four bonds.

## References

* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972] §11.4
-/

public section

open Finset Function

namespace Matrix

variable {ι : Type*} {M : Matrix ι ι ℤ}

namespace IsGeneralizedCartan

variable (hM : M.IsGeneralizedCartan)
include hM

lemma mul_mulVec_le [Fintype ι] {w : ι → ℤ} (hw : ∀ i, w i ≤ 0) (i : ι) :
    w i * (M *ᵥ w) i ≤ 2 * w i ^ 2 := by
  classical
  rw [mulVec, dotProduct, mul_sum, ← add_sum_erase _ _ (mem_univ i), hM.diag]
  have : ∑ k ∈ univ.erase i, w i * (M i k * w k) ≤ 0 :=
    sum_nonpos fun k hk ↦ by
      nlinarith [hM.offDiag_nonpos i k (ne_of_mem_erase hk).symm,
        mul_nonneg_of_nonpos_of_nonpos (hw i) (hw k)]
  nlinarith

/-- A simple bond: `Mᵢⱼ Mⱼᵢ = 1` exactly when `Mᵢⱼ = Mⱼᵢ = -1`. -/
lemma mul_eq_one_iff {i j : ι} :
    M i j * M j i = 1 ↔ M i j = -1 ∧ M j i = -1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by simp [h₁, h₂]⟩
  have hij : i ≠ j := by rintro rfl; simp [hM.diag] at h
  have := hM.offDiag_nonpos i j hij
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with h' | h' <;> lia

variable [DecidableEq ι]

/-- Adding a node joined to `S` by a bond does not increase the sum of the entries on `S`: the new
cross terms contribute at most `-2`, which cancels the new diagonal entry `2`. -/
lemma sum_insert_le {S : Finset ι} {x s : ι} (hx : x ∉ S) (hs : s ∈ S) (h : M s x ≠ 0) :
    ∑ i ∈ insert x S, ∑ j ∈ insert x S, M i j ≤ ∑ i ∈ S, ∑ j ∈ S, M i j := by
  have hxs (t : ι) (ht : t ∈ S) : t ≠ x := ne_of_mem_of_not_mem ht hx
  have h₁ : M s x ≤ -1 := by
    have := hM.offDiag_nonpos s x (hxs s hs)
    lia
  have h₂ : M x s ≤ -1 := by
    have := hM.offDiag_nonpos x s (hxs s hs).symm
    have := (hM.zero_comm s x).not.mp h
    lia
  have hc₁ : ∑ t ∈ S, M t x ≤ M s x := by
    simpa using sum_le_sum_of_subset_of_nonpos (singleton_subset_iff.mpr hs)
      fun t ht _ ↦ hM.offDiag_nonpos t x (hxs t ht)
  have hc₂ : ∑ t ∈ S, M x t ≤ M x s := by
    simpa using sum_le_sum_of_subset_of_nonpos (singleton_subset_iff.mpr hs)
      fun t ht _ ↦ hM.offDiag_nonpos x t (hxs t ht).symm
  simp only [sum_insert hx, hM.diag, sum_add_distrib]
  linarith

/-- The entries of `M` on a path `f 0, …, f k` sum to at most `2`: add the nodes one at a time,
each joined to the previous one. -/
lemma sum_path_le {k : ℕ} (f : Fin (k + 1) → ι) (hf : Injective f)
    (hadj : ∀ i : Fin k, M (f i.castSucc) (f i.succ) ≠ 0) :
    ∑ i ∈ univ.image f, ∑ j ∈ univ.image f, M i j ≤ 2 := by
  induction k with
  | zero => simp [hM.diag]
  | succ k ih =>
    have himg : univ.image f = insert (f (Fin.last (k + 1))) (univ.image (f ∘ Fin.castSucc)) := by
      ext x; simp [Fin.exists_fin_succ', or_comm, eq_comm]
    have hnot : f (Fin.last (k + 1)) ∉ univ.image (f ∘ Fin.castSucc) := by
      simp [hf.eq_iff, Fin.castSucc_ne_last]
    rw [himg]
    refine (hM.sum_insert_le hnot (s := f (Fin.last k).castSucc) (by simp)
      (by simpa using hadj (Fin.last k))).trans ?_
    exact ih _ (hf.comp (Fin.castSucc_injective _)) fun i ↦ by simpa using hadj i.castSucc

/-- **Master inequality.** Let `d` be a positive symmetriser of `M`, so that `xᵀ (D M) x > 0` for
`x ≠ 0`. If `d` is constant on the set `S`, the entries of `M` on `S` sum to at most `2`
and `N` is disjoint from `S`, then the bonds between `S` and `N` number fewer than four.

With `γⱼ = ∑_{s ∈ S} Mⱼₛ`, expanding the positivity of the form at `2 · 1_S - ∑_{j ∈ N} γⱼ eⱼ` gives
`∑_{j ∈ N} dⱼ γⱼ² < 4 d_S`, and `dⱼ γⱼ² ≥ d_S ∑_{s ∈ S} Mₛⱼ Mⱼₛ`. -/
theorem sum_mul_lt_four [Fintype ι] {d : ι → ℤ} (hd : (diagonal d * M).PosDef) {S N : Finset ι}
    {c : ℤ} (hSN : Disjoint S N) (hc : ∀ s ∈ S, d s = c) (hq : ∑ s ∈ S, ∑ t ∈ S, M s t ≤ 2) :
    ∑ j ∈ N, ∑ s ∈ S, M s j * M j s < 4 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩; · simp
  have hsym (i j : ι) : d i * M i j = d j * M j i := by simpa using hd.isHermitian.apply j i
  have hne {s j : ι} (hs : s ∈ S) (hj : j ∈ N) : s ≠ j := disjoint_iff_ne.mp hSN s hs j hj
  have hdpos (i : ι) : 0 < d i := by
    have := hd.diag_pos (i := i)
    simp only [diagonal_mul, hM.diag] at this
    lia
  set e : ι → ℤ := fun k ↦ if k ∈ S then 1 else 0
  set γ := M *ᵥ e
  have hγ (j : ι) : γ j = ∑ s ∈ S, M j s := by simp [γ, e, mulVec, dotProduct]
  set w : ι → ℤ := fun k ↦ if k ∈ N then γ k else 0
  have hw (i : ι) : w i ≤ 0 := by
    by_cases hi : i ∈ N
    · simpa [w, hi, hγ] using sum_nonpos fun s hs ↦ hM.offDiag_nonpos i s (hne hs hi).symm
    · simp [w, hi]
  set B := diagonal d * M
  have hBe : B *ᵥ e = fun i ↦ d i * γ i := by
    ext i; simp [B, γ, ← mulVec_mulVec, mulVec_diagonal]
  set X := ∑ j ∈ N, d j * γ j ^ 2
  have hee : e ⬝ᵥ B *ᵥ e = c * ∑ s ∈ S, ∑ t ∈ S, M s t := by
    simp only [hBe, dotProduct, e, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    rw [mul_sum]
    exact sum_congr rfl fun s hs ↦ by rw [hc s hs, hγ]
  have hwe : w ⬝ᵥ B *ᵥ e = X := by
    simp only [hBe, dotProduct, w, ite_mul, zero_mul, sum_ite_mem, univ_inter, X]
    exact sum_congr rfl fun j _ ↦ by ring
  have hww : w ⬝ᵥ B *ᵥ w ≤ 2 * X := by
    rw [dotProduct_diagonal_mul_mulVec]
    calc ∑ i, d i * (w i * (M *ᵥ w) i) ≤ ∑ i, d i * (2 * w i ^ 2) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hM.mul_mulVec_le hw i) (hdpos i).le
      _ = 2 * X := by simp [w, X, mul_sum, ite_pow, sum_ite_mem, mul_left_comm]
  have hpos := hd.dotProduct_mulVec_pos (x := (2 : ℤ) • e - w) fun h ↦ by
    simpa [e, w, hs₀, disjoint_left.mp hSN hs₀] using congrFun h s₀
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at hpos
  rw [hd.isHermitian.isSymm.dotProduct_mulVec_comm (x := e) (y := w), hee, hwe] at hpos
  have hc0 : 0 < c := hc s₀ hs₀ ▸ hdpos s₀
  have hbond : c * ∑ j ∈ N, ∑ s ∈ S, M s j * M j s ≤ X := by
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hsq := sum_sq_le_sq_sum_of_nonneg (s := S) (f := fun s ↦ -M j s)
      fun s hs ↦ neg_nonneg.mpr (hM.offDiag_nonpos j s (hne hs hj).symm)
    simp only [neg_sq, sum_neg_distrib, ← hγ] at hsq
    calc c * ∑ s ∈ S, M s j * M j s = d j * ∑ s ∈ S, M j s ^ 2 := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun s hs ↦ ?_
          rw [← hc s hs, ← mul_assoc, hsym]; ring
      _ ≤ d j * γ j ^ 2 := mul_le_mul_of_nonneg_left hsq (hdpos j).le
  nlinarith

end IsGeneralizedCartan

namespace IsFiniteCartan

variable [Fintype ι] [DecidableEq ι] (hM : M.IsFiniteCartan)
include hM

/-- Fewer than four bonds leave a path `f 0, …, f k` of simple bonds. A simple bond forces equal
symmetriser entries at its ends, so the symmetriser is constant on the path. -/
theorem path_sum_mul_lt_four {k : ℕ} (f : Fin (k + 1) → ι) (hf : Injective f)
    (hadj : ∀ i : Fin k, M (f i.castSucc) (f i.succ) * M (f i.succ) (f i.castSucc) = 1)
    {N : Finset ι} (hN : Disjoint (univ.image f) N) :
    ∑ j ∈ N, ∑ s ∈ univ.image f, M s j * M j s < 4 := by
  obtain ⟨d, -, hd⟩ := hM.exists_posDef
  have hsym (i j : ι) : d i * M i j = d j * M j i := by simpa using hd.isHermitian.apply j i
  have hc (i : Fin (k + 1)) : d (f i) = d (f 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      obtain ⟨h₁, h₂⟩ := hM.mul_eq_one_iff.mp (hadj i)
      have := hsym (f i.castSucc) (f i.succ)
      rw [h₁, h₂] at this
      lia
  exact hM.sum_mul_lt_four hd hN (by simpa using hc)
    (hM.sum_path_le f hf fun i ↦ left_ne_zero_of_mul_eq_one (hadj i))

/-- **Step (4) of Humphreys.** A node carries fewer than four bonds in total. -/
theorem sum_mul_lt_four_of_notMem {i : ι} {N : Finset ι} (hi : i ∉ N) :
    ∑ j ∈ N, M i j * M j i < 4 := by
  obtain ⟨d, -, hd⟩ := hM.exists_posDef
  simpa using hM.sum_mul_lt_four hd (S := {i}) (disjoint_singleton_left.mpr hi) (c := d i)
    (by simp) (by simp [hM.diag])

end IsFiniteCartan

end Matrix
