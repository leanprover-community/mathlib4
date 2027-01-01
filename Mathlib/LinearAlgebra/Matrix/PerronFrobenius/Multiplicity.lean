/-
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Michail Karatarakis
-/
module

public import Mathlib.LinearAlgebra.Matrix.PerronFrobenius.DominancePart2

/-!
# Multiplicity of the Perron root

Algebraic and geometric multiplicities of the Perron eigenvalue for irreducible matrices.

## Main results

* `geometric_multiplicity_one_of_irreducible`: the Perron eigenspace is one-dimensional.
* `algebraic_multiplicity_one_of_irreducible`: the Perron root is a simple eigenvalue.

## References

* {cite "seneta2006"}[E. Seneta, _Non-negative Matrices and Markov Chains_]

## Tags

Perron–Frobenius theorem, algebraic multiplicity, geometric multiplicity
-/

@[expose] public section

namespace Matrix
open Finset CollatzWielandt LinearMap

variable {n : Type*} [Fintype n] [Nonempty n]
variable {A : Matrix n n ℝ}

/-- The Perron eigenspace of an irreducible matrix is one-dimensional. -/
lemma geometric_multiplicity_one_of_irreducible
    (hA_irred : A.IsIrreducible) (hA_nonneg : ∀ i j, 0 ≤ A i j) :
    let r := perronRoot A
    ∃ v : n → ℝ, (∀ i, 0 < v i) ∧
      Module.End.eigenspace A.mulVecLin r = Submodule.span ℝ {v} := by
  classical
  let r := perronRoot A
  let f := A.mulVecLin
  obtain ⟨r_ex, v, hr_pos, hv_pos, hv_eig_mat, hr_eq_r⟩ :=
    perron_root_eq_positive_eigenvalue hA_irred hA_nonneg
  rw [← hr_eq_r] at hv_eig_mat hr_pos
  have hv_eig_f : f v = r • v := by rwa [mulVecLin_apply]
  use v, hv_pos
  apply Submodule.ext
  intro w
  constructor
  · intro hw_E_r
    have hw_eig : f w = r • w := Module.End.mem_eigenspace_iff.mp hw_E_r
    by_cases hw_zero : w = 0
    · subst hw_zero
      exact Submodule.zero_mem _
    · let w_abs := fun i ↦ |w i|
      have hw_abs_nonneg : ∀ i, 0 ≤ w_abs i := fun i ↦ abs_nonneg _
      have hw_abs_ne_zero : w_abs ≠ 0 := by
        intro h; exact hw_zero (funext (fun i ↦ abs_eq_zero.mp (congr_fun h i)))
      have h_subinv : r • w_abs ≤ f w_abs := by
        intro i
        calc _ = r * |w i| := by simp [w_abs]
             _ = |r * w i| := by rw [abs_mul, abs_of_pos hr_pos]
             _ = |(f w) i| := by rw [hw_eig]; simp
             _ = |∑ j, A i j * w j| := by simp [f, mulVec_apply_eq_sum]
             _ ≤ ∑ j, |A i j * w j| := by
                  simpa using (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset n))
                    (f := fun j ↦ A i j * w j))
              _ = ∑ j, A i j * |w j| := by simp_rw [abs_mul, abs_of_nonneg (hA_nonneg i _)]
              _ = (f w_abs) i := by simp [f, mulVec_apply_eq_sum, w_abs]
      have hw_abs_eig : f w_abs = r • w_abs := subinvariant_equality_implies_eigenvector
        hA_irred hA_nonneg hw_abs_nonneg hw_abs_ne_zero h_subinv
      have hw_abs_pos : ∀ i, 0 < w_abs i := eigenvector_is_positive_of_irreducible
        hA_irred hw_abs_eig hw_abs_nonneg hw_abs_ne_zero
      obtain ⟨c_abs, hc_abs_pos, hc_abs_eq⟩ :=
        uniqueness_of_positive_eigenvector_gen hA_irred hr_pos hw_abs_pos hv_pos hw_abs_eig hv_eig_f
      let B := 1 + A
      have hB_nonneg : ∀ i j, 0 ≤ B i j := by
        intro i j; by_cases h : i = j
        · subst h; have := hA_nonneg i i; simp [B]; linarith
        · simp [B, h, hA_nonneg i j]
      have hB_irred := Matrix.Irreducible.add_one (A := A) hA_irred
      have hB_diag_pos : ∀ i, 0 < B i i := by
        intro i; have := hA_nonneg i i; simp [B]; linarith
      have hB_prim : IsPrimitive B := IsPrimitive.of_irreducible_pos_diagonal B hB_nonneg
        hB_irred hB_diag_pos
      let rB := r + 1
      have hrB_pos : 0 < rB := by linarith [hr_pos]
      have hBw_eig : B.mulVecLin w = rB • w := by
        simp [B, LinearMap.add_apply, mulVecLin_one, add_smul, one_smul, rB]; abel_nf; aesop
      have hw_abs_eig_B : B.mulVecLin w_abs = rB • w_abs := by
        simp [B, LinearMap.add_apply, mulVecLin_one, add_smul, one_smul, rB]; abel_nf; aesop
      let wc : n → ℂ := fun i ↦ (w i : ℂ)
      have hwc_eig_B : (B.map (algebraMap ℝ ℂ)) *ᵥ wc = (rB : ℂ) • wc := by
        ext i
        have := congrArg (fun v : n → ℝ ↦ v i)
          (by simpa [mulVecLin_apply, Pi.smul_apply] using hBw_eig)
        have h_real : ∑ j, B i j * w j = rB * w i := by
          simpa [Matrix.mulVec, dotProduct] using this
        calc _ = ∑ j, (algebraMap ℝ ℂ (B i j)) * wc j := by simp [Matrix.mulVec, dotProduct]
             _ = Complex.ofReal (∑ j, B i j * w j) := by simp [wc]
             _ = Complex.ofReal (rB * w i) := by simp [h_real]
             _ = (rB : ℂ) * wc i := by simp [wc, Complex.ofReal_mul]
      have hrB_eq_perronB : rB = perronRoot B :=
        eigenvalue_is_perron_root_of_positive_eigenvector hB_irred hB_nonneg hrB_pos
          hw_abs_pos hw_abs_eig_B
      have h_norm_eig :
          (B *ᵥ fun i ↦ ‖wc i‖) = perronRoot B • (fun i ↦ ‖wc i‖) := by
        have h_eq : (fun i ↦ ‖wc i‖) = w_abs := by ext; simp [wc, w_abs]
        simpa [mulVecLin_apply, hrB_eq_perronB, h_eq] using hw_abs_eig_B
      have h_norm_pos : ∀ i, 0 < ‖wc i‖ := fun i ↦
        by simpa [wc, w_abs, Complex.norm_real] using hw_abs_pos i
      obtain ⟨c, hc_norm, hc_eq⟩ := eigenvector_phase_aligned_of_primitive hB_prim hB_nonneg
        (by simpa [hrB_eq_perronB] using perronRoot_nonneg hB_nonneg)
        hwc_eig_B h_norm_eig h_norm_pos
      have hc_eq_i := congr_fun hc_eq (Classical.arbitrary n)
      simp only [wc] at hc_eq_i
      have hc_real : c.im = 0 := by
        have : 0 = (c * (w_abs (Classical.arbitrary n))).im := by
          simpa [wc, w_abs, Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
            using (congrArg Complex.im hc_eq_i).symm
        have h' : c.im * w_abs (Classical.arbitrary n) = 0 := by
          simpa [Complex.mul_im] using this
        exact (mul_eq_zero.mp h').resolve_right (ne_of_gt (hw_abs_pos
          (Classical.arbitrary n)))
      have hw_eq_c_wabs : w = c.re • w_abs := by
        ext j
        simpa [wc, w_abs, Complex.mul_re, Complex.norm_real, smul_eq_mul, Pi.smul_apply]
          using congrArg Complex.re (congr_fun hc_eq j)
      rw [hw_eq_c_wabs, hc_abs_eq, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c.re * c_abs, rfl⟩
  · intro hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hc : f (c • v) = r • (c • v) := by simp [hv_eig_f, mul_comm, smul_smul]
    have : A.mulVecLin (c • v) = (perronRoot A) • (c • v) := by
      simpa [f, r] using hc
    exact (Module.End.mem_eigenspace_iff).2 this

open scoped Matrix InnerProductSpace

/-- The Perron root has algebraic multiplicity one. -/
lemma algebraic_multiplicity_one_of_irreducible (hA_irred : A.IsIrreducible)
    (hA_nonneg : ∀ i j, 0 ≤ A i j) :
    Module.End.maxGenEigenspace A.mulVecLin (perronRoot A) =
    Module.End.eigenspace A.mulVecLin (perronRoot A) := by
  let r := perronRoot A
  let f := A.mulVecLin
  let g := f - r • LinearMap.id
  have h_ker_sq_eq_ker : LinearMap.ker (g ^ 2) = LinearMap.ker g := by
    refine le_antisymm (fun w hw_g2 ↦ ?_) (fun x hx ↦ ?_)
    · let u := g w
      have hu_g : g u = 0 := by
        simpa [u, pow_two, LinearMap.comp_apply] using hw_g2
      have hu_eig : f u = r • u := by
        simp only [g, LinearMap.sub_apply, sub_eq_zero] at hu_g
        exact hu_g
      have hAT_irred := Matrix.IsIrreducible.transpose hA_irred
      obtain ⟨rT, u_star, hrT_pos, hu_star_pos, hu_star_eig_T_mat⟩ :=
        exists_positive_eigenvector_of_irreducible hAT_irred
      have hrT_eq_r : rT = r := by
        trans
        · exact eigenvalue_is_perron_root_of_positive_eigenvector
            hAT_irred (fun i j ↦ hA_nonneg j i) hrT_pos hu_star_pos hu_star_eig_T_mat
        · exact (perronRoot_transpose_eq A hA_irred).symm
      have hu_star_eig_r : (Aᵀ.mulVecLin) u_star = r • u_star := by
        rw [mulVecLin_apply, hu_star_eig_T_mat, hrT_eq_r]
      have h₁ : u_star ⬝ᵥ (f w) = (Aᵀ.mulVecLin u_star) ⬝ᵥ w := by
        rw [mulVecLin_apply, mulVecLin_apply, mulVec_transpose]
        exact dotProduct_mulVec u_star A w
      have h_dot_g_w : u_star ⬝ᵥ (g w) = 0 := by
        calc u_star ⬝ᵥ (g w) = u_star ⬝ᵥ (f w) - u_star ⬝ᵥ (r • w) := by
              simp [g, dotProduct_sub]
             _ = (Aᵀ.mulVecLin u_star) ⬝ᵥ w - r * (u_star ⬝ᵥ w) := by
              simp [h₁, dotProduct_smul, smul_eq_mul]
             _ = (r • u_star) ⬝ᵥ w - r * (u_star ⬝ᵥ w) := by rw [hu_star_eig_r]
             _ = r * (u_star ⬝ᵥ w) - r * (u_star ⬝ᵥ w) := by simp [smul_eq_mul]
             _ = 0 := by ring
      obtain ⟨v, hv_pos, h_Er_span⟩ :=
        geometric_multiplicity_one_of_irreducible (A := A) hA_irred hA_nonneg
      have hu_in_Er : u ∈ Module.End.eigenspace f r := by
        simpa [Module.End.mem_eigenspace_iff, f, r] using hu_eig
      have : u ∈ Submodule.span ℝ ({v} : Set (n → ℝ)) := by
        simpa [h_Er_span, r, f] using hu_in_Er
      obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.mp this
      have : u_star ⬝ᵥ (c • v) = 0 := by simpa [hc_eq] using h_dot_g_w
      have hc_mul : c * (u_star ⬝ᵥ v) = 0 := by
        simpa [dotProduct_smul, smul_eq_mul, mul_comm] using this
      have h_dot_pos : 0 < u_star ⬝ᵥ v := dotProduct_pos_of_pos_of_nonneg_ne_zero
        hu_star_pos (fun i ↦ (hv_pos i).le) (fun h ↦ (hv_pos
          (Classical.arbitrary n)).ne' (by simp [h]))
      have hu_zero : u = 0 := by
        simpa [(mul_eq_zero.mp hc_mul).resolve_right h_dot_pos.ne', zero_smul]
          using hc_eq.symm
      simpa [LinearMap.mem_ker] using hu_zero
    · simp [LinearMap.mem_ker, pow_two] at hx ⊢; simp [hx]
  calc  _ = ⨆ k, LinearMap.ker (g ^ k) := ?_
        _ = LinearMap.ker g := ?_
        _ = Module.End.eigenspace f r := ?_
  · simp [Module.End.maxGenEigenspace, Module.End.genEigenspace, g]; rfl
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun k ↦ match k with
      | 0 => fun x hx ↦ by simp [pow_zero, LinearMap.mem_ker] at hx; simp [hx]
      | k+1 => by
        rw [add_comm, ← Module.End.ker_pow_constant (k := 1)
          (by simpa using h_ker_sq_eq_ker.symm) k, pow_one]
    · exact le_iSup_of_le 1 (by simp [pow_one])
  · exact Module.End.eigenspace_def.symm

end Matrix
