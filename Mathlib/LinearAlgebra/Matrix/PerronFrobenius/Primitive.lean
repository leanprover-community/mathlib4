/-
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Michail Karatarakis
-/
module

public import Mathlib.LinearAlgebra.Matrix.PerronFrobenius.CollatzWielandt
public import Mathlib.LinearAlgebra.Matrix.PerronFrobenius.Lemmas

/-!
# Perron–Frobenius for primitive matrices

Existence and positivity of the Perron eigenpair for primitive non-negative matrices, following
Theorem 1.1 of Seneta.

## Main results

* `exists_positive_eigenvector_of_primitive`: existence of a strictly positive Perron eigenvector.
* `maximizer_is_eigenvector`: a Collatz–Wielandt maximizer is an eigenvector.

## Implementation notes

The proof uses upper semicontinuity of the Collatz–Wielandt function on the standard simplex
and a contradiction argument from primitivity.

## References

* {cite "seneta2006"}[E. Seneta, _Non-negative Matrices and Markov Chains_]

## Tags

Perron–Frobenius theorem, primitive matrix, Collatz–Wielandt
-/

@[expose] public section

namespace Matrix

open Finset MetricSpace Quiver Quiver.Path
open LinearMap IsCompact Matrix.CollatzWielandt Convexity

variable {n : Type*} [Fintype n] {A : Matrix n n ℝ}

lemma ratio_le_max_row_sum_simple (hA_nonneg : ∀ i j, 0 ≤ A i j) [Nonempty n]
    {x : n → ℝ} (_ : ∀ i, 0 ≤ x i) (i : n) (hx_i_pos : 0 < x i) :
    (A *ᵥ x) i / x i ≤ (∑ j, A i j) * (univ.sup' univ_nonempty x) / x i := by
  rw [mulVec_apply, div_le_div_iff_of_pos_right hx_i_pos, Finset.sum_mul]
  exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_sup' x (mem_univ j)) (hA_nonneg i j)

variable [Nonempty n]

lemma collatzWielandtFn_of_ones_is_pos (hA_irred : IsIrreducible A)
    (hA_nonneg : ∀ i j, 0 ≤ A i j) :
    0 < collatzWielandtFn A (fun _ ↦ 1) := by
  dsimp [collatzWielandtFn]; rw [dite_eq_left ⟨Classical.arbitrary n, by simp⟩]
  refine (lt_inf'_iff _).2 fun i _ ↦ ?_
  simp only [mulVec, dotProduct, mul_one, div_one]
  refine (sum_nonneg fun j _ ↦ hA_nonneg i j).lt_of_ne' fun h_sum ↦ ?_
  have h_zero : ∀ j, A i j = 0 := fun j ↦
    (sum_eq_zero_iff_of_nonneg fun j _ ↦ hA_nonneg i j).mp h_sum j (mem_univ j)
  rcases subsingleton_or_nontrivial n with _ | _
  · have h1 := (Fintype.card_le_one_iff_subsingleton.2 ‹_›).antisymm Fintype.card_pos
    exact lt_irrefl 0 <| h_zero i ▸ irreducible_one_element_implies_diagonal_pos hA_irred h1 i
  · exact lt_irrefl 0 <| h_zero (hA_irred.exists_pos i).choose ▸ (hA_irred.exists_pos i).choose_spec

lemma collatzWielandt_sup_is_pos (hA_irred : IsIrreducible A) (hA_nonneg : ∀ i j, 0 ≤ A i j) :
    0 < perronRoot A :=
  (collatzWielandtFn_of_ones_is_pos hA_irred hA_nonneg).trans_le <|
    collatzWielandtFn_le_perronRoot hA_nonneg
      ⟨fun _ ↦ zero_le_one, fun h ↦ one_ne_zero (congr_fun h (Classical.arbitrary n))⟩

omit [Nonempty n] in
lemma collatzWielandtFn_le_of_forall_stdSimplex (hA_nonneg : ∀ i j, 0 ≤ A i j)
    {v : StdSimplex ℝ n}
    (hv_max : ∀ w : StdSimplex ℝ n, collatzWielandtFn A w.weights ≤ collatzWielandtFn A v.weights)
    {y : n → ℝ} (hy : y ∈ nonnegNeZero) :
    collatzWielandtFn A y ≤ collatzWielandtFn A v.weights := by
  obtain ⟨i, hi⟩ := Function.exists_pos_of_nonneg_of_ne_zero hy.1 hy.2
  have hs : 0 < ∑ i, y i := sum_pos' (fun i _ ↦ hy.1 i) ⟨i, mem_univ i, hi⟩
  obtain ⟨w, hw⟩ : (∑ i, y i)⁻¹ • y ∈ Set.range (fun w : StdSimplex ℝ n ↦ ⇑w.weights) := by
    rw [StdSimplex.range_toFun_comp_weights]
    exact ⟨Set.mem_iInter.2 fun i ↦ mul_nonneg (inv_pos.2 hs).le (hy.1 i),
      by simp [← mul_sum, hs.ne']⟩
  rw [← smul_invariant (inv_pos.2 hs) hA_nonneg hy.1 hy.2, ← hw]
  exact hv_max w

variable [DecidableEq n]

theorem maximizer_is_eigenvector (hA_prim : IsPrimitive A) (hA_nonneg : ∀ i j, 0 ≤ A i j)
    {v : StdSimplex ℝ n}
    (hv_max : ∀ w : StdSimplex ℝ n, collatzWielandtFn A w.weights ≤ collatzWielandtFn A v.weights)
    (r : ℝ) (hr_def : r = collatzWielandtFn A v.weights) :
    A *ᵥ v.weights = r • ⇑v.weights := by
  obtain ⟨hv_nonneg, hv_ne_zero⟩ := weights_mem_nonnegNeZero v
  have h_le : r • ⇑v.weights ≤ A *ᵥ v.weights := hr_def ▸ le_mulVec hA_nonneg hv_nonneg hv_ne_zero
  by_contra h_ne
  let z := A *ᵥ v.weights - r • ⇑v.weights
  have hz_nonneg : ∀ i, 0 ≤ z i := fun i ↦ sub_nonneg.mpr (h_le i)
  obtain ⟨_, k, _, hk_pos⟩ := hA_prim
  let y := (A ^ k) *ᵥ v.weights
  have hy_pos : ∀ i, 0 < y i := positive_mul_vec_of_nonneg_vec hk_pos hv_nonneg hv_ne_zero
  have h_Ay : ∀ i, r * y i < (A *ᵥ y) i := fun i ↦ calc
    r * y i < r * y i + ((A ^ k) *ᵥ z) i := lt_add_of_pos_right _
      (positive_mul_vec_of_nonneg_vec hk_pos hz_nonneg (sub_ne_zero.2 h_ne) i)
    _ = (A *ᵥ y) i := by
      simp [y, z, mulVec_sub, mulVec_smul, ← pow_succ', pow_succ, mulVec_mulVec]
  have h_r_lt : r < collatzWielandtFn A y := by
    rw [collatzWielandtFn, dite_eq_left ⟨Classical.arbitrary n, by simp [hy_pos]⟩]
    exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ (lt_div_iff₀ (hy_pos i)).mpr (h_Ay i)
  refine (hr_def ▸ h_r_lt).not_ge <| collatzWielandtFn_le_of_forall_stdSimplex hA_nonneg hv_max
    ⟨fun i ↦ (hy_pos i).le, fun h ↦ (hy_pos (Classical.arbitrary n)).ne' (congr_fun h _)⟩

/-- Short alias for `maximizer_is_eigenvector`. -/
theorem max_is_eig (hA_prim : IsPrimitive A) (hA_nonneg : ∀ i j, 0 ≤ A i j)
    {v : StdSimplex ℝ n}
    (hv_max : ∀ w : StdSimplex ℝ n, collatzWielandtFn A w.weights ≤ collatzWielandtFn A v.weights)
    (r : ℝ) (hr_def : r = collatzWielandtFn A v.weights) :
    A *ᵥ v.weights = r • ⇑v.weights :=
  maximizer_is_eigenvector hA_prim hA_nonneg hv_max r hr_def

omit [Nonempty n] in
lemma eigenvector_of_primitive_is_positive {r : ℝ} (hA_prim : IsPrimitive A) (hr_pos : 0 < r)
    {v : n → ℝ} (h_eigen : A *ᵥ v = r • v) (hv_nonneg : ∀ i, 0 ≤ v i)
    (hv_ne_zero : v ≠ 0) :
    ∀ i, 0 < v i := by
  obtain ⟨_, k, _, hk_pos⟩ := hA_prim
  have h_gen : ∀ m, (A ^ m) *ᵥ v = (r ^ m) • v := by
    intro m; induction m with | zero => simp | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h_eigen, smul_smul, pow_succ]
  intro i
  have h_pos := positive_mul_vec_of_nonneg_vec hk_pos hv_nonneg hv_ne_zero i
  exact (mul_pos_iff_of_pos_left (pow_pos hr_pos k)).mp (by aesop)

lemma perron_root_pos_of_primitive (hA_prim : IsPrimitive A) (hA_nonneg : ∀ i j, 0 ≤ A i j)
    {v : StdSimplex ℝ n}
    (hv_max : ∀ w : StdSimplex ℝ n,
      collatzWielandtFn A w.weights ≤ collatzWielandtFn A v.weights) :
    0 < collatzWielandtFn A v.weights :=
  (collatzWielandtFn_of_ones_is_pos hA_prim.isIrreducible hA_nonneg).trans_le <|
    collatzWielandtFn_le_of_forall_stdSimplex hA_nonneg hv_max
      ⟨fun _ ↦ zero_le_one, fun h ↦ one_ne_zero (congr_fun h (Classical.arbitrary n))⟩

/-- **Perron-Frobenius theorem for primitive matrices - Existence part**. -/
theorem exists_positive_eigenvector_of_primitive
    (hA_prim : IsPrimitive A) (hA_nonneg : ∀ i j, 0 ≤ A i j) :
    ∃ (r : ℝ) (v : n → ℝ), r > 0 ∧ (∀ i, v i > 0) ∧ A *ᵥ v = r • v := by
  obtain ⟨v, hv_max⟩ := CollatzWielandt.exists_maximizer (A := A)
  have hr := perron_root_pos_of_primitive hA_prim hA_nonneg hv_max
  have heig := maximizer_is_eigenvector hA_prim hA_nonneg hv_max _ rfl
  obtain ⟨hv_nonneg, hv_ne_zero⟩ := weights_mem_nonnegNeZero v
  exact ⟨_, v.weights, hr,
    eigenvector_of_primitive_is_positive hA_prim hr heig hv_nonneg hv_ne_zero, heig⟩

end Matrix
