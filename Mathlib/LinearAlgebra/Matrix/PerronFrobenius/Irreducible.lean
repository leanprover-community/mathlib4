/-
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Michail Karatarakis
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.LinearAlgebra.Matrix.PerronFrobenius.Lemmas
public import Mathlib.LinearAlgebra.Matrix.PerronFrobenius.Uniqueness

/-!
# Perron–Frobenius for irreducible matrices

Existence, positivity, and uniqueness of the Perron eigenpair for irreducible non-negative
matrices.

## Main results

* `exists_positive_eigenvector_of_irreducible`: existence of a strictly positive Perron eigenvector.
* `pft_irreducible`: the full Perron–Frobenius theorem for irreducible matrices.
* `uniqueness_of_positive_eigenvector_gen`: uniqueness of the positive eigenvector up to scaling.

## References

* {cite "seneta2006"}[E. Seneta, _Non-negative Matrices and Markov Chains_]

## Tags

Perron–Frobenius theorem, irreducible matrix, positive eigenvector
-/

@[expose] public section

namespace Matrix
open Quiver

open CollatzWielandt Convexity
variable {n : Type*} {A : Matrix n n ℝ}

/-- If `A` is irreducible then so is `1 + A`. -/
theorem Irreducible.add_one [DecidableEq n] (h_irred : A.IsIrreducible) :
    (1 + A).IsIrreducible := by
  let B := (1 : Matrix n n ℝ) + A
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases h : i = j
    · subst h
      simpa [B] using by
        have : (0 : ℝ) ≤ A i i := h_irred.nonneg i i
        linarith
    · simpa [B, h] using h_irred.nonneg i j
  · -- Work in the quiver of `A` to extract a positive-length path.
    let : Quiver n := toQuiver A
    obtain ⟨pA, hpA_pos⟩ := h_irred.connected i j
    -- Any arrow in `A.toQuiver` is also an arrow in `(1 + A).toQuiver`.
    have map_edge : ∀ {u v : n}, (0 < A u v) → (0 < B u v) := by
      intro u v huv
      by_cases h_eq : u = v
      · subst h_eq
        have : (0 : ℝ) < 1 + A u u := by linarith
        simpa [B] using this
      · simpa [B, h_eq] using huv
    -- Lift paths from `toQuiver A` to `toQuiver B`, preserving length.
    let pA' : @Quiver.Path n (toQuiver A) i j := pA
    let rec liftPath_len :
      ∀ {u v : n} (p : @Quiver.Path n (toQuiver A) u v),
        Σ p' : @Quiver.Path n (toQuiver B) u v,
          PLift
            ((@Quiver.Path.length n (toQuiver B) u v p') =
              (@Quiver.Path.length n (toQuiver A) u v p))
      | u, _, @Quiver.Path.nil n (toQuiver A) u =>
          ⟨@Quiver.Path.nil n (toQuiver B) u, ⟨by simp⟩⟩
      | u, _, @Quiver.Path.cons n (toQuiver A) u b c p e =>
          let ⟨p', hp'⟩ := liftPath_len p
          have eA : 0 < A b c := e.down
          ⟨@Quiver.Path.cons n (toQuiver B) u b c p' ⟨map_edge eA⟩,
            ⟨by simp [hp'.down]⟩⟩
    obtain ⟨pB, hp_len⟩ := liftPath_len pA'
    have hpA_pos' : 0 < (@Quiver.Path.length n (toQuiver A) i j pA') := by
      simpa using hpA_pos
    have hpB_pos : 0 < (@Quiver.Path.length n (toQuiver B) i j pB) := by
      simpa [hp_len.down] using hpA_pos'
    -- Return a `B.toQuiver`-path witness.
    let : Quiver n := toQuiver B
    have hpB_pos' : 0 < pB.length := by
      simpa using hpB_pos
    exact ⟨pB, hpB_pos'⟩

/-
A non-zero, non-negative eigenvector of an irreducible matrix is
in fact strictly positive.
-/
lemma eigenvector_no_zero_entries_of_irreducible [Fintype n] {r : ℝ} (hA_irred : A.IsIrreducible)
    (_ : 0 < r) {v : n → ℝ} (h_eig : A *ᵥ v = r • v) (hv_nonneg : ∀ i, 0 ≤ v i)
    (hv_ne_zero : v ≠ 0) :
    ∀ i, 0 < v i := by
  by_contra h_has_zero
  push Not at h_has_zero
  obtain ⟨i₀, hi₀_zero⟩ := h_has_zero
  let S : Set n := { i | 0 < v i }
  let T : Set n := { i | v i = 0 }
  have hS_nonempty : S.Nonempty := Function.exists_pos_of_nonneg_of_ne_zero hv_nonneg hv_ne_zero
  have hT_nonempty : T.Nonempty := ⟨i₀, by simp [T, le_antisymm hi₀_zero (hv_nonneg i₀)]⟩
  have hT_ne_univ : (T : Set n) ≠ Set.univ := by
    intro hT
    apply hv_ne_zero
    funext i
    have : i ∈ T := by simp [hT]
    simpa [T] using this
  rcases Irreducible.exists_edge_out (A := A) hA_irred T hT_nonempty hT_ne_univ with
    ⟨j, hj_T, i, hi_not_T, hAji_pos⟩
  have vi_pos : 0 < v i :=
    lt_of_le_of_ne (hv_nonneg i) <| by
      have : v i ≠ 0 := by simpa [T] using hi_not_T
      simpa [eq_comm] using this
  have vj_zero : v j = 0 := by simpa [T] using hj_T
  have hji : A j i * v i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (by
    intro k _
    exact mul_nonneg (hA_irred.nonneg j k) (hv_nonneg k))).1
      (by simpa [mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, vj_zero] using
            congr_fun h_eig j) i (Finset.mem_univ i)
  have hAji_zero : A j i = 0 := by
    exact (mul_eq_zero.mp hji).resolve_right vi_pos.ne'
  exact hAji_pos.ne' hAji_zero

variable [Fintype n]

/-- **Perron–Frobenius, irreducible case (Existence part)**
If `A` is a non-negative irreducible matrix, then there exists a
strictly positive eigenvalue `r > 0` and a strictly positive
eigenvector `v` (`∀ i, 0 < v i`) such that `A *ᵥ v = r • v`.

The proof uses the auxiliary matrix `B = 1 + A`, which is primitive,
to apply the Perron-Frobenius theorem for primitive matrices and translate
the result back to `A`. -/
theorem exists_positive_eigenvector_of_irreducible [Nonempty n] (hA_irred : A.IsIrreducible) :
    ∃ (r : ℝ) (v : n → ℝ), 0 < r ∧ (∀ i, 0 < v i) ∧ A *ᵥ v = r • v := by
  classical
  -- 1.  We add the identity: `B := 1 + A`.
  let B : Matrix n n ℝ := 1 + A
  -- 1a.  Non-negativity of `B`.
  have hB_nonneg : ∀ i j, 0 ≤ B i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simpa [B] using add_nonneg (show (0 : ℝ) ≤ 1 from zero_le_one) (hA_irred.nonneg i i)
    · simpa [B, h] using hA_irred.nonneg i j
  -- 1b.  Positive diagonal entries of `B`.
  have hB_diag_pos : ∀ i, 0 < B i i := by
    intro i
    simpa [B] using
      add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (hA_irred.nonneg i i)
  -- 1c.  `B` is irreducible.
  have hB_irred : (1 + A).IsIrreducible := Irreducible.add_one (A := A) hA_irred
  -- 1d.  `B` is primitive.
  have hB_prim : B.IsPrimitive :=
    IsPrimitive.of_irreducible_pos_diagonal B hB_nonneg hB_irred hB_diag_pos
  -- 2.  Primitive Perron–Frobenius applied to `B`.
  obtain ⟨rB, v, hrB_pos, hv_pos, h_eig_B⟩ :=
    exists_positive_eigenvector_of_primitive (A := B) hB_prim hB_nonneg
  -- 3.  We translate the eigen-relation for `B` to one for `A`.
  have h_eig_A : A *ᵥ v = (rB - 1) • v := by
    have h_exp : v + A *ᵥ v = rB • v := by
      simpa [B, add_mulVec, one_mulVec] using h_eig_B
    have : A *ᵥ v = rB • v - v := eq_sub_of_add_eq' h_exp
    simpa [one_smul, sub_smul] using this
  -- 4.  We show that `rB - 1 > 0`.
  let GA : Quiver n := toQuiver A
  -- 4a.  We find a positive entry of `A`.
  have h_pos_entry : ∃ i j, 0 < A i j := by
    let i₀ : n := Classical.arbitrary n
    obtain ⟨p₀, hp₀_len⟩ := hA_irred.connected i₀ i₀
    obtain ⟨j, e, -, -, -⟩ := Quiver.Path.path_decomposition_first_edge p₀ hp₀_len
    exact ⟨i₀, j, e.down⟩
  rcases h_pos_entry with ⟨i₀, j₀, hA_pos⟩
  -- 4b.  The `i₀`-component of `A * v` is positive.
  have hAv_i₀_pos : 0 < (A *ᵥ v) i₀ := by
    rw [mulVec_apply_eq_sum]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hA_irred.nonneg _ _) (hv_pos k).le)
      ⟨j₀, Finset.mem_univ _, mul_pos hA_pos (hv_pos j₀)⟩
  -- 4c.  We use the `i₀`-component of the eigen-equation for `B`.
  have : 0 < (rB - 1) * v i₀ := by
      simpa [h_eig_A, Pi.smul_apply, smul_eq_mul] using hAv_i₀_pos
  have hrA_pos : 0 < rB - 1 := by
    exact (mul_pos_iff_of_pos_right (hv_pos i₀)).1 this
  exact ⟨rB - 1, v, hrA_pos, hv_pos, h_eig_A⟩

/-! A non-zero, non-negative eigenvector of an irreducible matrix
  is in fact strictly positive. -/
lemma eigenvector_is_positive_of_irreducible {r : ℝ} (hA_irred : A.IsIrreducible)
    {v : n → ℝ} (h_eig : A *ᵥ v = r • v) (hv_nonneg : ∀ i, 0 ≤ v i) (hv_ne_zero : v ≠ 0) :
    ∀ i, 0 < v i := by
  by_contra h_has_nonpos
  push Not at h_has_nonpos
  rcases h_has_nonpos with ⟨i₀, hvi₀_le⟩
  let S : Set n := {i | 0 < v i}
  let T : Set n := {i | v i = 0}
  have h_partition : ∀ i, i ∈ S ↔ v i > 0 := by simp [S]
  have h_complement : ∀ i, i ∈ T ↔ v i = 0 := by simp [T]
  have hS_nonempty : S.Nonempty := Function.exists_pos_of_nonneg_of_ne_zero hv_nonneg hv_ne_zero
  have hT_nonempty : T.Nonempty := ⟨i₀, by simp [T, le_antisymm hvi₀_le (hv_nonneg i₀)]⟩
  have hvi₀0 : v i₀ = 0 := le_antisymm hvi₀_le (hv_nonneg i₀)
  have hS_ne_univ : (S : Set n) ≠ Set.univ := by
    intro hS
    have hi₀ : i₀ ∈ S := by simp [hS]
    have : ¬ i₀ ∈ S := by simp [S, hvi₀0]
    exact this hi₀
  obtain ⟨j, i, hjT, hiS, hAji_pos⟩ := exists_connecting_edge_of_irreducible
      (A := A) hA_irred hv_nonneg S T hS_nonempty hT_nonempty h_partition h_complement
  have vj_zero : v j = 0 := by simpa [T] using hjT
  have h_sum_zero : (∑ k, A j k * v k) = 0 := by
    simpa [mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, vj_zero] using
      (congrArg (fun f : n → ℝ ↦ f j) h_eig)
  have h_all_zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_nonneg (hA_irred.nonneg j k) (hv_nonneg k))).1 h_sum_zero
  have h_Aji_vi_zero : A j i * v i = 0 := by
    simpa using h_all_zero i (by simp)
  have vi_pos : 0 < v i := by simpa [S] using hiS
  have h_Aji_zero : A j i = 0 := (mul_eq_zero.mp h_Aji_vi_zero).resolve_right vi_pos.ne'
  exact (lt_irrefl (0 : ℝ)) (by simp [h_Aji_zero] at hAji_pos)

variable [Nonempty n]

omit [Fintype n] in
lemma Irreducible.exists_pos_entry (hA_irred : A.IsIrreducible) : ∃ i j : n, 0 < A i j := by
  let : Quiver n := toQuiver A
  let i₀ : n := Classical.choice ‹Nonempty n›
  obtain ⟨p, hp⟩ := hA_irred.connected i₀ i₀
  obtain ⟨j, e, -, -, -⟩ := Quiver.Path.path_decomposition_first_edge p hp
  refine ⟨i₀, j, e.down⟩

/--
Given an irreducible non-negative matrix `A` and two strictly positive
eigenvectors for the same positive eigenvalue, they differ by a positive
scalar.
-/
theorem uniqueness_of_positive_eigenvector_gen {r : ℝ} (hA_irred : A.IsIrreducible)
    (hr_pos : 0 < r) {v w : n → ℝ} (hv_pos : ∀ i, 0 < v i) (hw_pos : ∀ i, 0 < w i)
    (hv_eig : A *ᵥ v = r • v) (hw_eig : A *ᵥ w = r • w) :
  ∃ c : ℝ, 0 < c ∧ v = c • w := by
  -- 1.  c := infᵢ (vᵢ / wᵢ)
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : n ↦ v i / w i)
  have hc_pos : 0 < c :=
    (Finset.lt_inf'_iff _).2 fun i _ ↦ div_pos (hv_pos i) (hw_pos i)
  -- 2.  z := v − c•w  (still an eigenvector)
  let z : n → ℝ := v - c • w
  have hz_eig : A *ᵥ z = r • z := by
    calc
      A *ᵥ z
          = A *ᵥ v - A *ᵥ (c • w) := by
              simp only [mulVec_sub, z]
      _   = r • v - c • (r • w) := by
              simp only [hv_eig, mulVec_smul, hw_eig]
      _   = r • (v - c • w) := by
              rw [smul_sub, smul_comm, ← smul_assoc]
      _   = r • z := by
              simp only [z]
  -- 3.  z ≥ 0
  have hz_nonneg : ∀ i, 0 ≤ z i := by
    intro i
    have hmul : c * w i ≤ v i :=
      (le_div_iff₀ (hw_pos i)).1 (Finset.inf'_le _ (Finset.mem_univ i))
    simpa [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using (sub_nonneg.mpr hmul)
  -- 4.  analyse `z`
  rcases eq_or_ne z 0 with hz_zero | hz_nonzero
  · -- 4a. (`z = 0`)  ⇒  `v = c • w`
    refine ⟨c, hc_pos, sub_eq_zero.mp (by simpa [z] using hz_zero)⟩
  · -- 4b. (`z ≠ 0`)  ⇒  contradiction
    have hz_pos : ∀ i, 0 < z i :=
      eigenvector_no_zero_entries_of_irreducible
        hA_irred hr_pos hz_eig hz_nonneg hz_nonzero
    -- the infimum is attained
    obtain ⟨i₀, _, h_inf_eq⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : n ↦ v i / w i)
    -- at the attaining index we must have `z i₀ = 0`, contradiction
    have hzi₀_zero : z i₀ = 0 := by
      have hw : w i₀ ≠ 0 := (hw_pos i₀).ne'
      have : v i₀ = c * w i₀ := (div_eq_iff hw).1 (by grind)
      simp [z, this, smul_eq_mul]
    have : 0 < z i₀ := hz_pos i₀
    have : (0 : ℝ) < 0 := by
      simp only [hzi₀_zero, lt_self_iff_false, z] at this
    simp_all only [div_pos_iff_of_pos_left, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_nonneg, sub_pos, Finset.mem_univ, lt_self_iff_false, z, c]

omit [Fintype n] [Nonempty n] in
private lemma eq_of_weights_eq_smul [Finite n] {v w : StdSimplex ℝ n} {c : ℝ}
    (h : ⇑v.weights = c • ⇑w.weights) : v = w := by
  have := Fintype.ofFinite n
  have hc : c = 1 := by
    simpa [h, ← Finset.mul_sum, w.total_of_fintype] using v.total_of_fintype
  rw [← StdSimplex.weights_inj]
  exact DFunLike.coe_injective (by rw [h, hc, one_smul])

/-- **Perron–Frobenius, primitive case (existence, positivity and uniqueness)** -/
theorem pft_primitive [DecidableEq n] (hA_prim : IsPrimitive A) (hA_nonneg : ∀ i j, 0 ≤ A i j) :
    ∃! (v : StdSimplex ℝ n), ∃ (r : ℝ) (_ : r > 0), A *ᵥ v.weights = r • ⇑v.weights := by
  obtain ⟨r, u, hr_pos, hu_pos, hu_eig⟩ :=
    exists_positive_eigenvector_of_primitive hA_prim hA_nonneg
  have hs_pos : 0 < ∑ i, u i := Finset.sum_pos (fun i _ ↦ hu_pos i) Finset.univ_nonempty
  obtain ⟨v, hv⟩ : (∑ i, u i)⁻¹ • u ∈ Set.range (fun w : StdSimplex ℝ n ↦ ⇑w.weights) := by
    rw [StdSimplex.range_toFun_comp_weights]
    exact ⟨Set.mem_iInter.2 fun i ↦ mul_nonneg (inv_pos.2 hs_pos).le (hu_pos i).le,
      by simp [← Finset.mul_sum, hs_pos.ne']⟩
  replace hv : ⇑v.weights = (∑ i, u i)⁻¹ • u := hv
  have hv_eig : A *ᵥ v.weights = r • ⇑v.weights := by rw [hv, mulVec_smul, hu_eig, smul_comm]
  have hv_pos : ∀ i, 0 < v.weights i := fun i ↦ by
    simpa [hv] using mul_pos (inv_pos.2 hs_pos) (hu_pos i)
  refine ⟨v, ⟨r, hr_pos, hv_eig⟩, fun w ⟨r', hr'_pos, hw_eig⟩ ↦ ?_⟩
  obtain ⟨hw_nonneg, hw_ne_zero⟩ := weights_mem_nonnegNeZero w
  have hw_pos : ∀ i, 0 < w.weights i :=
    eigenvector_of_primitive_is_positive hA_prim hr'_pos hw_eig hw_nonneg hw_ne_zero
  have hr_eq : r' = r :=
    (eq_perron_root_of_positive_eigenvector hA_nonneg hw_pos hr'_pos hw_eig).trans
      (eq_perron_root_of_positive_eigenvector hA_nonneg hv_pos hr_pos hv_eig).symm
  obtain ⟨c, -, hc⟩ := uniqueness_of_positive_eigenvector hA_prim hr_pos w.weights v.weights
    (hr_eq ▸ hw_eig) hv_eig hw_pos hv_pos
  exact eq_of_weights_eq_smul hc

open Quiver

/-- **Perron–Frobenius theorem for irreducible real matrices** (existence, positivity, uniqueness).

Let `A : Matrix n n ℝ` be an irreducible nonnegative matrix indexed by a finite nonempty type `n`.
Then there is a unique probability vector `v : StdSimplex ℝ n` satisfying `A *ᵥ v = r • v` for some
`r > 0`. The corresponding eigenvalue `r` is the Perron root of `A`. -/
theorem pft_irreducible (hA_irred : A.IsIrreducible) :
    ∃! (v : StdSimplex ℝ n), ∃ (r : ℝ), r > 0 ∧ A *ᵥ v.weights = r • ⇑v.weights := by
  classical
  let B : Matrix n n ℝ := 1 + A
  have hB_nonneg : ∀ i j, 0 ≤ B i j := by
    intro i j; by_cases h : i = j
    · subst h; simpa [B] using add_nonneg zero_le_one (hA_irred.nonneg i i)
    · simpa [B, h] using hA_irred.nonneg i j
  have hB_diag_pos : ∀ i, 0 < B i i := by
    intro i; simpa [B] using add_pos_of_pos_of_nonneg zero_lt_one (hA_irred.nonneg i i)
  have hB_prim : B.IsPrimitive :=
    IsPrimitive.of_irreducible_pos_diagonal B hB_nonneg (Irreducible.add_one hA_irred) hB_diag_pos
  obtain ⟨v, ⟨rB, hrB_pos, h_eig_B⟩, hv_unique⟩ := pft_primitive hB_prim hB_nonneg
  obtain ⟨hv_nonneg, hv_ne_zero⟩ := weights_mem_nonnegNeZero v
  have h_eig_A : A *ᵥ v.weights = (rB - 1) • ⇑v.weights := by
    rw [sub_smul, one_smul, ← h_eig_B, add_mulVec, one_mulVec, add_sub_cancel_left]
  have hv_pos := eigenvector_of_primitive_is_positive hB_prim hrB_pos h_eig_B hv_nonneg hv_ne_zero
  obtain ⟨i₀, j₀, hA_pos⟩ := Irreducible.exists_pos_entry hA_irred
  have hAv_pos : 0 < (A *ᵥ v.weights) i₀ := by
    rw [mulVec_apply_eq_sum]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hA_irred.nonneg _ _) (hv_nonneg k))
      ⟨j₀, Finset.mem_univ _, mul_pos hA_pos (hv_pos _)⟩
  have hr_pos : 0 < rB - 1 := by
    rw [h_eig_A, Pi.smul_apply, smul_eq_mul] at hAv_pos
    exact (mul_pos_iff_of_pos_right (hv_pos _)).1 hAv_pos
  refine ⟨v, ⟨rB - 1, hr_pos, h_eig_A⟩, fun w ⟨r, hr, hw_eig⟩ ↦
    hv_unique w ⟨r + 1, by linarith, ?_⟩⟩
  rw [add_mulVec, one_mulVec, hw_eig, add_smul, one_smul, add_comm]

end Matrix
