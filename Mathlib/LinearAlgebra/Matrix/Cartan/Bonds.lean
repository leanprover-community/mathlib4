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

> If `S` is a path joined by simple bonds and `N` is disjoint from `S`, then the numbers of bonds
> `Mₛⱼ Mⱼₛ` between `S` and `N` add up to less than `4`.

Taking `S` to be a single node gives Humphreys' step (4); taking `S` to be a path gives his steps
(6) and (7) without having to contract the path.

## Main results

* `Matrix.IsFiniteCartan.sum_mul_lt_four`: the inequality for a set on which the symmetriser is
  constant.
* `Matrix.IsFiniteCartan.path_sum_mul_lt_four`: the inequality for a path of simple bonds.
* `Matrix.IsFiniteCartan.sum_mul_lt_four_of_notMem`: a node carries fewer than four bonds.

## References

* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972]
  §11.4
-/

@[expose] public section

open Finset

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma dotProduct_mulVec_self_eq_sum (A : Matrix ι ι ℤ) (x : ι → ℤ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, x i * A i j * x j := by
  simp [dotProduct, mulVec, mul_sum, mul_assoc]

namespace IsFiniteCartan

variable {M : Matrix ι ι ℤ} (hM : M.IsFiniteCartan)
include hM

/-- **Master inequality.** Let `d` be a positive symmetriser of `M`, so that `xᵀ (D M) x > 0` for
`x ≠ 0`. If `d` is constant on the non-empty set `S`, the entries of `M` on `S` sum to at most `2`
and `N` is disjoint from `S`, then the bonds between `S` and `N` number fewer than four.

With `γⱼ = ∑_{s ∈ S} Mⱼₛ`, expanding the positivity of the form at `2 · 1_S - ∑_{j ∈ N} γⱼ eⱼ` gives
`∑_{j ∈ N} dⱼ γⱼ² < 4 d_S`, and `dⱼ γⱼ² ≥ d_S ∑_{s ∈ S} Mₛⱼ Mⱼₛ`. -/
theorem sum_mul_lt_four {d : ι → ℤ} (hd : (diagonal d * M).PosDef) {S N : Finset ι} {c : ℤ}
    (hS : S.Nonempty) (hSN : Disjoint S N) (hc : ∀ s ∈ S, d s = c)
    (hq : ∑ s ∈ S, ∑ t ∈ S, M s t ≤ 2) :
    ∑ j ∈ N, ∑ s ∈ S, M s j * M j s < 4 := by
  have hsym (i j : ι) : d i * M i j = d j * M j i := by simpa using hd.isHermitian.apply j i
  have hne {s j : ι} (hs : s ∈ S) (hj : j ∈ N) : s ≠ j := disjoint_iff_ne.mp hSN s hs j hj
  have hdpos (i : ι) : 0 < d i := by
    have := hd.diag_pos (i := i)
    simp only [diagonal_mul, hM.diag] at this
    lia
  let γ : ι → ℤ := fun j ↦ ∑ s ∈ S, M j s
  have hγ (j : ι) (hj : j ∈ N) : γ j ≤ 0 :=
    sum_nonpos fun s hs ↦ hM.offDiag_nonpos j s (hne hs hj).symm
  set B := diagonal d * M
  have hB (i j : ι) : B i j = d i * M i j := by simp [B, diagonal_mul]
  set u : ι → ℤ := fun k ↦ if k ∈ S then 2 else 0
  set w : ι → ℤ := fun k ↦ if k ∈ N then γ k else 0
  have hx : u - w ≠ 0 := by
    obtain ⟨s, hs⟩ := hS
    refine fun h ↦ absurd (congrFun h s) ?_
    simp [u, w, hs, disjoint_left.mp hSN hs]
  have hpos := hd.dotProduct_mulVec_pos hx
  rw [star_trivial, dotProduct_mulVec_self_eq_sum] at hpos
  have huu : ∑ i, ∑ j, u i * B i j * u j = 4 * c * ∑ s ∈ S, ∑ t ∈ S, M s t := by
    simp only [u, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_mem, univ_inter, sum_ite_irrel,
      sum_const_zero, hB, mul_sum]
    exact sum_congr rfl fun s hs ↦ sum_congr rfl fun t _ ↦ by rw [hc s hs]; ring
  have hcol (j : ι) : ∑ s ∈ S, B s j = d j * γ j := by
    simp only [hB, γ, mul_sum, hsym]
  have huw : ∑ i, ∑ j, u i * B i j * w j = 2 * ∑ j ∈ N, d j * γ j ^ 2 := by
    simp only [u, w, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_mem, univ_inter,
      sum_ite_irrel, sum_const_zero]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_mul, ← mul_sum, hcol]; ring
  have hwu : ∑ i, ∑ j, w i * B i j * u j = 2 * ∑ j ∈ N, d j * γ j ^ 2 := by
    rw [← huw, sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [hB, hB, hsym]; ring
  have hww : ∑ i, ∑ j, w i * B i j * w j ≤ 2 * ∑ j ∈ N, d j * γ j ^ 2 := by
    simp only [w, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_mem, univ_inter, sum_ite_irrel,
      sum_const_zero, mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [← add_sum_erase _ _ hi, hB, hM.diag]
    have : ∑ j ∈ N.erase i, γ i * B i j * γ j ≤ 0 := by
      refine sum_nonpos fun j hj ↦ ?_
      have hij : i ≠ j := (ne_of_mem_erase hj).symm
      have := mul_nonneg_of_nonpos_of_nonpos (hγ i hi) (hγ j (mem_of_mem_erase hj))
      rw [hB, show γ i * (d i * M i j) * γ j = γ i * γ j * (d i * M i j) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos this
        (mul_nonpos_of_nonneg_of_nonpos (hdpos i).le (hM.offDiag_nonpos i j hij))
    nlinarith
  have hexp : ∑ i, ∑ j, (u - w) i * B i j * (u - w) j =
      ∑ i, ∑ j, u i * B i j * u j - ∑ i, ∑ j, u i * B i j * w j -
        ∑ i, ∑ j, w i * B i j * u j + ∑ i, ∑ j, w i * B i j * w j := by
    simp only [Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
    ring
  obtain ⟨s₀, hs₀⟩ := hS
  have hc0 : 0 < c := hc s₀ hs₀ ▸ hdpos s₀
  have hX : ∑ j ∈ N, d j * γ j ^ 2 < 4 * c := by nlinarith
  have hbond : c * ∑ j ∈ N, ∑ s ∈ S, M s j * M j s ≤ ∑ j ∈ N, d j * γ j ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hsq := sum_sq_le_sq_sum_of_nonneg (s := S) (f := fun s ↦ -M j s)
      fun s hs ↦ neg_nonneg.mpr (hM.offDiag_nonpos j s (hne hs hj).symm)
    simp only [neg_sq, sum_neg_distrib] at hsq
    calc c * ∑ s ∈ S, M s j * M j s = d j * ∑ s ∈ S, M j s ^ 2 := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun s hs ↦ ?_
          rw [← hc s hs, ← mul_assoc, hsym]; ring
      _ ≤ d j * γ j ^ 2 := mul_le_mul_of_nonneg_left hsq (hdpos j).le
  nlinarith

/-- A simple bond: the only way for `Mᵢⱼ Mⱼᵢ = 1` is `Mᵢⱼ = Mⱼᵢ = -1`. -/
lemma eq_neg_one_of_mul_eq_one {i j : ι} (h : M i j * M j i = 1) :
    M i j = -1 ∧ M j i = -1 := by
  have hij : i ≠ j := by rintro rfl; simp [hM.diag] at h
  have := hM.offDiag_nonpos i j hij
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with h' | h' <;> lia

/-- Adding a node joined to `S` by a simple bond does not increase the sum of the entries on `S`:
the new cross terms contribute at most `-2`, which cancels the new diagonal entry `2`. -/
lemma sum_insert_le {S : Finset ι} {x s : ι} (hx : x ∉ S) (hs : s ∈ S)
    (h : M s x * M x s = 1) :
    ∑ i ∈ insert x S, ∑ j ∈ insert x S, M i j ≤ ∑ i ∈ S, ∑ j ∈ S, M i j := by
  obtain ⟨h₁, h₂⟩ := hM.eq_neg_one_of_mul_eq_one h
  have hxs (t : ι) (ht : t ∈ S) : t ≠ x := ne_of_mem_of_not_mem ht hx
  have hc₁ : ∑ t ∈ S, M t x ≤ -1 := by
    rw [← add_sum_erase _ _ hs, h₁]
    linarith [sum_nonpos (s := S.erase s) fun t ht ↦
      hM.offDiag_nonpos t x (hxs t (mem_of_mem_erase ht))]
  have hc₂ : ∑ t ∈ S, M x t ≤ -1 := by
    rw [← add_sum_erase _ _ hs, h₂]
    linarith [sum_nonpos (s := S.erase s) fun t ht ↦
      hM.offDiag_nonpos x t (hxs t (mem_of_mem_erase ht)).symm]
  simp only [sum_insert hx, hM.diag, sum_add_distrib]
  linarith

/-- The entries of `M` on a path `f 0, …, f k` of simple bonds sum to at most `2`: add the nodes one
at a time, each joined to the previous one. -/
lemma sum_path_le {k : ℕ} (f : Fin (k + 1) → ι) (hf : Function.Injective f)
    (hadj : ∀ i : Fin k, M (f i.castSucc) (f i.succ) * M (f i.succ) (f i.castSucc) = 1) :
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

/-- Fewer than four bonds leave a path `f 0, …, f k` of simple bonds. A simple bond forces equal
symmetriser entries at its ends, so the symmetriser is constant on the path. -/
theorem path_sum_mul_lt_four {k : ℕ} (f : Fin (k + 1) → ι) (hf : Function.Injective f)
    (hadj : ∀ i : Fin k, M (f i.castSucc) (f i.succ) * M (f i.succ) (f i.castSucc) = 1)
    {N : Finset ι} (hN : Disjoint (univ.image f) N) :
    ∑ j ∈ N, ∑ s ∈ univ.image f, M s j * M j s < 4 := by
  obtain ⟨d, -, hd⟩ := hM.exists_posDef
  have hsym (i j : ι) : d i * M i j = d j * M j i := by simpa using hd.isHermitian.apply j i
  have hc (i : Fin (k + 1)) : d (f i) = d (f 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      obtain ⟨h₁, h₂⟩ := hM.eq_neg_one_of_mul_eq_one (hadj i)
      have := hsym (f i.castSucc) (f i.succ)
      rw [h₁, h₂] at this
      lia
  exact hM.sum_mul_lt_four hd (by simp) hN (by simpa using hc) (hM.sum_path_le f hf hadj)

/-- **Step (4) of Humphreys.** A node carries fewer than four bonds in total. -/
theorem sum_mul_lt_four_of_notMem {i : ι} {N : Finset ι} (hi : i ∉ N) :
    ∑ j ∈ N, M i j * M j i < 4 := by
  simpa using hM.path_sum_mul_lt_four (k := 0) (fun _ ↦ i)
    (fun a b _ ↦ Subsingleton.elim (α := Fin 1) a b) (fun i ↦ i.elim0) (N := N) (by simpa using hi)

end IsFiniteCartan

end Matrix
