/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.BuresWasserstein
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Wasserstein
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The Gelbrich lower bound for the 2-Wasserstein distance

This file defines the mean vector, covariance matrix, coupling cross-covariance matrix, and joint
covariance block matrix of probability measures on `EuclideanSpace ℝ (Fin d)`, and proves the
Gelbrich (1990) / Dowson–Landau (1982) lower bound on the squared `2`-Wasserstein distance:
`‖μ.meanVec - ν.meanVec‖ ^ 2 + Matrix.buresSq μ.covMatrix ν.covMatrix ≤ W₂(μ, ν)²`, where
`Matrix.buresSq` is the Bures–Wasserstein squared distance from
`Mathlib.Analysis.Matrix.BuresWasserstein`.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.meanVec μ`: The Bochner mean vector `∫ x, x ∂μ` of a
  probability measure on `EuclideanSpace ℝ (Fin d)`.
* `MeasureTheory.ProbabilityMeasure.covMatrix μ`: The `d × d` covariance matrix of `μ`.
* `MeasureTheory.ProbabilityMeasure.crossCovMatrix π μ ν`: The `d × d` cross-covariance matrix of
  a coupling `π`.
* `MeasureTheory.ProbabilityMeasure.jointCovMatrix π μ ν`: The `2d × 2d` block covariance matrix
  `Matrix.fromBlocks μ.covMatrix (π.crossCovMatrix μ ν) (π.crossCovMatrix μ ν)ᵀ ν.covMatrix`.

## Main results

* `MeasureTheory.ProbabilityMeasure.meanVec_apply` and
  `MeasureTheory.ProbabilityMeasure.integral_sub_meanVec`: Coordinatewise evaluation and
  zero-mean centering under first-moment integrability.
* `MeasureTheory.ProbabilityMeasure.covMatrix_posSemidef` and
  `MeasureTheory.ProbabilityMeasure.trace_covMatrix`: Positive semidefiniteness and
  trace-variance identity for `μ.covMatrix`.
* `MeasureTheory.ProbabilityMeasure.hasFiniteMoment_two_iff_integrable_sq_norm`: Equivalence
  between `HasFiniteMoment 2 μ` and `Integrable (fun x ↦ ‖x‖ ^ 2) μ` on `EuclideanSpace ℝ (Fin d)`.
* `MeasureTheory.ProbabilityMeasure.integral_norm_sub_sq_eq_mean_add_centered`: Mean-centering
  orthogonal decomposition of the quadratic transport cost for any coupling `π ∈ couplings μ ν`.
* `MeasureTheory.ProbabilityMeasure.integral_centered_norm_sub_sq_eq_trace`: Trace expansion of
  the centered quadratic transport cost in terms of `covMatrix` and `crossCovMatrix`.
* `MeasureTheory.ProbabilityMeasure.jointCovMatrix_posSemidef`: Positive semidefiniteness of the
  `2d × 2d` joint covariance matrix of any finite-second-moment coupling.
* `MeasureTheory.ProbabilityMeasure.gelbrich_coupling_lower_bound`: Coupling-level Gelbrich lower
  bound `‖μ.meanVec - ν.meanVec‖ ^ 2 + Matrix.buresSq μ.covMatrix ν.covMatrix ≤ ∫ ‖x - y‖² dπ`.
* `MeasureTheory.ProbabilityMeasure.gelbrich_lower_bound`,
  `MeasureTheory.ProbabilityMeasure.gelbrich_lower_bound_of_hasFiniteMoment`, and
  `MeasureTheory.ProbabilityMeasure.gelbrich_lower_bound_toReal`: Gelbrich's (1990) lower bound on
  the squared `2`-Wasserstein distance in extended-real and real forms.

## References

* {cite "dowson1982"}[D. C. Dowson and B. V. Landau, _The Fréchet distance between multivariate
  normal distributions_]
* {cite "gelbrich1990"}[M. Gelbrich, _On a formula for the L² Wasserstein metric between measures
  on Euclidean and Hilbert spaces_]
-/

@[expose] public section

namespace MeasureTheory

namespace ProbabilityMeasure

open scoped Matrix MatrixOrder RealInnerProductSpace Topology

section MeanAndCovariance

/-- Any real matrix whose `(a, b)` entry is `∫ ω, f ω a * f ω b ∂ρ` for square-integrable
coordinates `f · a` is positive semidefinite. -/
private lemma posSemidef_of_integral_mul {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {ρ : Measure Ω} {f : Ω → ι → ℝ} {M : Matrix ι ι ℝ}
    (hf : ∀ a : ι, MemLp (fun ω ↦ f ω a) 2 ρ)
    (hM : ∀ a b : ι, M a b = ∫ ω, f ω a * f ω b ∂ρ) :
    M.PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hint_prod : ∀ a b : ι, Integrable (fun ω ↦ f ω a * f ω b) ρ :=
    fun a b ↦ (hf a).integrable_mul (hf b)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext a b
    rw [Matrix.transpose_apply, hM b a, hM a b]
    congr 1
    ext ω
    exact mul_comm _ _
  · have hterm : ∀ a b : ι,
        v a * (M a b * v b) = ∫ ω, (v a * f ω a) * (v b * f ω b) ∂ρ := by
      intro a b
      rw [hM a b, ← integral_mul_const, ← integral_const_mul]
      congr 1
      ext ω
      ring
    have hint_term : ∀ a b : ι,
        Integrable (fun ω ↦ (v a * f ω a) * (v b * f ω b)) ρ := by
      intro a b
      have heq : (fun ω ↦ (v a * f ω a) * (v b * f ω b)) =
          fun ω ↦ (v a * v b) * (f ω a * f ω b) := by
        ext ω
        ring
      rw [heq]
      exact (hint_prod a b).const_mul (v a * v b)
    have hquad : star v ⬝ᵥ (M *ᵥ v) = ∫ ω, (∑ a : ι, v a * f ω a) ^ 2 ∂ρ := by
      calc star v ⬝ᵥ (M *ᵥ v)
          = ∑ a : ι, v a * ∑ b : ι, M a b * v b := by
              simp [dotProduct, Matrix.mulVec]
        _ = ∑ a : ι, ∑ b : ι, v a * (M a b * v b) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ a : ι, ∑ b : ι, ∫ ω, (v a * f ω a) * (v b * f ω b) ∂ρ := by
              simp_rw [hterm]
        _ = ∑ a : ι, ∫ ω, ∑ b : ι, (v a * f ω a) * (v b * f ω b) ∂ρ := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← integral_finsetSum Finset.univ fun b _ ↦ hint_term a b]
        _ = ∫ ω, ∑ a : ι, ∑ b : ι, (v a * f ω a) * (v b * f ω b) ∂ρ := by
              rw [← integral_finsetSum Finset.univ fun a _ ↦
                integrable_finsetSum Finset.univ fun b _ ↦ hint_term a b]
        _ = ∫ ω, (∑ a : ι, v a * f ω a) ^ 2 ∂ρ := by
              congr 1
              ext ω
              rw [sq, Fintype.sum_mul_sum]
    rw [hquad]
    exact integral_nonneg fun ω ↦ sq_nonneg _

variable {d : ℕ}

/-- The mean vector `∫ x, x ∂μ` of a probability measure `μ` on `EuclideanSpace ℝ (Fin d)`.

If the identity function is not Bochner integrable with respect to `μ`, this takes the junk value
`0` (the default value of the Bochner integral). -/
noncomputable def meanVec
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, x ∂(μ : Measure (EuclideanSpace ℝ (Fin d)))

/-- The `d × d` covariance matrix of a probability measure `μ` on `EuclideanSpace ℝ (Fin d)`.

If the centered coordinate products are not Bochner integrable with respect to `μ`, the
corresponding entries take the junk value `0`. -/
noncomputable def covMatrix
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ x, (x i - μ.meanVec i) * (x j - μ.meanVec j) ∂(μ : Measure (EuclideanSpace ℝ (Fin d)))

/-- Under first-moment integrability, the `i`-th coordinate of `μ.meanVec` equals
`∫ x, x i ∂μ`. -/
lemma meanVec_apply (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x) (μ : Measure _))
    (i : Fin d) :
    μ.meanVec i = ∫ x, x i ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) :=
  eval_integral_piLp (fun j ↦ hμ.eval_piLp j) i

/-- Under first-moment integrability, the centered identity map `x ↦ x - μ.meanVec` integrates to
`0` under `μ`. -/
lemma integral_sub_meanVec (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x) (μ : Measure _)) :
    ∫ x, (x - μ.meanVec) ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [integral_sub hμ (integrable_const μ.meanVec), integral_const, probReal_univ, one_smul]
  exact sub_self μ.meanVec

/-- The covariance matrix of a probability measure with finite second moment is positive
semidefinite. -/
lemma covMatrix_posSemidef (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (μ : Measure _)) :
    μ.covMatrix.PosSemidef := by
  have h2 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x) 2 (μ : Measure _) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hμ
  exact posSemidef_of_integral_mul
    (f := fun (x : EuclideanSpace ℝ (Fin d)) i ↦ x i - μ.meanVec i)
    (fun i ↦ (h2.eval_piLp i).sub (memLp_const _))
    fun _ _ ↦ rfl

/-- The trace of `μ.covMatrix` equals the total variance `∫ x, ‖x - μ.meanVec‖ ^ 2 ∂μ`. -/
lemma trace_covMatrix (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (μ : Measure _)) :
    μ.covMatrix.trace =
      ∫ x, ‖x - μ.meanVec‖ ^ 2 ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h2 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x) 2 (μ : Measure _) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hμ
  have hsq : ∀ i : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i - μ.meanVec i) ^ 2) (μ : Measure _) :=
    fun i ↦ ((h2.eval_piLp i).sub (memLp_const _)).integrable_sq
  calc μ.covMatrix.trace
      = ∑ i : Fin d,
          ∫ x : EuclideanSpace ℝ (Fin d),
            (x i - μ.meanVec i) * (x i - μ.meanVec i)
            ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) := rfl
    _ = ∑ i : Fin d,
          ∫ x : EuclideanSpace ℝ (Fin d), (x i - μ.meanVec i) ^ 2
            ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) := by
          simp_rw [sq]
    _ = ∫ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, (x i - μ.meanVec i) ^ 2
          ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) :=
          (integral_finsetSum Finset.univ fun i _ ↦ hsq i).symm
    _ = ∫ x : EuclideanSpace ℝ (Fin d), ‖x - μ.meanVec‖ ^ 2
          ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) := by
          congr 1
          ext x
          rw [EuclideanSpace.real_norm_sq_eq]
          rfl

/-- On `EuclideanSpace ℝ (Fin d)`, having a finite second moment (`HasFiniteMoment 2 μ`) is
equivalent to Bochner integrability of `x ↦ ‖x‖ ^ 2`. -/
lemma hasFiniteMoment_two_iff_integrable_sq_norm
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    HasFiniteMoment 2 μ ↔
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (μ : Measure _) := by
  have heq :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ edist x 0 ^ (2 : ℝ)) = fun x ↦ ‖‖x‖ ^ 2‖ₑ := by
    ext x
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two,
      dist_zero_right, Real.rpow_two, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  constructor
  · intro hμ
    refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← heq]
    exact hμ.lintegral_lt_top (by norm_num) 0
  · intro hμ
    refine ⟨0, ?_⟩
    rw [heq]
    exact hμ.hasFiniteIntegral

end MeanAndCovariance

section CouplingsAndGelbrich

variable {d : ℕ}

/-- The `d × d` cross-covariance matrix of a coupling `π` with respect to the means of `μ` and
`ν`.

Entries whose integrands are not Bochner integrable under `π` take the junk value `0`. -/
noncomputable def crossCovMatrix
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ z, (z.1 i - μ.meanVec i) * (z.2 j - ν.meanVec j)
      ∂(π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))

/-- The `2d × 2d` joint covariance block matrix
`Matrix.fromBlocks μ.covMatrix (π.crossCovMatrix μ ν) (π.crossCovMatrix μ ν)ᵀ ν.covMatrix`
of a coupling `π` with marginals `μ` and `ν`. -/
noncomputable def jointCovMatrix
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks μ.covMatrix (π.crossCovMatrix μ ν) (π.crossCovMatrix μ ν)ᵀ ν.covMatrix

/-- **Mean-centering orthogonal decomposition**: for any coupling `π ∈ couplings μ ν` of measures
with finite second moments on `EuclideanSpace ℝ (Fin d)`, the quadratic cost splits as the squared
mean difference plus the centered quadratic cost. -/
theorem integral_norm_sub_sq_eq_mean_add_centered
    {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (μ : Measure _))
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (ν : Measure _))
    {π : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : π ∈ couplings μ ν) :
    ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖z.1 - z.2‖ ^ 2 ∂(π : Measure _) =
      ‖μ.meanVec - ν.meanVec‖ ^ 2 +
        ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖(z.1 - μ.meanVec) - (z.2 - ν.meanVec)‖ ^ 2 ∂(π : Measure _) := by
  have hπ' :
      (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsCoupling
        (μ : Measure (EuclideanSpace ℝ (Fin d)))
        (ν : Measure (EuclideanSpace ℝ (Fin d))) := hπ
  set m : EuclideanSpace ℝ (Fin d) := μ.meanVec - ν.meanVec
  have h2μ : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x) 2 (μ : Measure _) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hμ
  have h2ν : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y) 2 (ν : Measure _) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hν
  have h2₁_c :
      MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1 - μ.meanVec) 2
        (π : Measure _) :=
    (h2μ.comp_measurePreserving ⟨measurable_fst, hπ'.fst_eq⟩).sub (memLp_const _)
  have h2₂_c :
      MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.2 - ν.meanVec) 2
        (π : Measure _) :=
    (h2ν.comp_measurePreserving ⟨measurable_snd, hπ'.snd_eq⟩).sub (memLp_const _)
  have h2_cdiff :
      MemLp
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (z.1 - μ.meanVec) - (z.2 - ν.meanVec)) 2
        (π : Measure _) :=
    h2₁_c.sub h2₂_c
  have hcdiff_int :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (z.1 - μ.meanVec) - (z.2 - ν.meanVec))
        (π : Measure _) :=
    h2_cdiff.integrable (by norm_num)
  have hcross_int :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * inner ℝ m ((z.1 - μ.meanVec) - (z.2 - ν.meanVec)))
        (π : Measure _) :=
    (hcdiff_int.const_inner m).const_mul 2
  have hcsq_int :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖(z.1 - μ.meanVec) - (z.2 - ν.meanVec)‖ ^ 2)
        (π : Measure _) :=
    (memLp_two_iff_integrable_sq_norm h2_cdiff.aestronglyMeasurable).mp h2_cdiff
  have hfst_int :
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (z.1 - μ.meanVec) ∂(π : Measure _) =
        ∫ x : EuclideanSpace ℝ (Fin d), (x - μ.meanVec) ∂(μ : Measure _) := by
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x - μ.meanVec)
        ((π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map Prod.fst) :=
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        x - μ.meanVec).aestronglyMeasurable
    rw [← hπ'.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable hm]
  have hsnd_int :
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (z.2 - ν.meanVec) ∂(π : Measure _) =
        ∫ y : EuclideanSpace ℝ (Fin d), (y - ν.meanVec) ∂(ν : Measure _) := by
    have hm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y - ν.meanVec)
        ((π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map Prod.snd) :=
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        y - ν.meanVec).aestronglyMeasurable
    rw [← hπ'.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable hm]
  have hmean_zero :
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ((z.1 - μ.meanVec) - (z.2 - ν.meanVec)) ∂(π : Measure _) = 0 := by
    rw [integral_sub (h2₁_c.integrable (by norm_num)) (h2₂_c.integrable (by norm_num)),
      hfst_int, hsnd_int, integral_sub_meanVec μ (h2μ.integrable (by norm_num)),
      integral_sub_meanVec ν (h2ν.integrable (by norm_num)), sub_zero]
  have hcross_zero :
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          2 * inner ℝ m ((z.1 - μ.meanVec) - (z.2 - ν.meanVec)) ∂(π : Measure _) = 0 := by
    rw [integral_const_mul, integral_inner hcdiff_int m, hmean_zero, inner_zero_right, mul_zero]
  have hpt :
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.1 - z.2‖ ^ 2) =
        fun z ↦ (‖m‖ ^ 2 + 2 * inner ℝ m ((z.1 - μ.meanVec) - (z.2 - ν.meanVec))) +
          ‖(z.1 - μ.meanVec) - (z.2 - ν.meanVec)‖ ^ 2 := by
    ext z
    have hsplit : z.1 - z.2 = m + ((z.1 - μ.meanVec) - (z.2 - ν.meanVec)) := by
      dsimp only [m]
      abel
    rw [hsplit, norm_add_sq_real]
  have hconst_cross :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖m‖ ^ 2 + 2 * inner ℝ m ((z.1 - μ.meanVec) - (z.2 - ν.meanVec)))
        (π : Measure _) :=
    (integrable_const (‖m‖ ^ 2)).add hcross_int
  rw [hpt, integral_add hconst_cross hcsq_int,
    integral_add (integrable_const (‖m‖ ^ 2)) hcross_int, hcross_zero, add_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Expansion of the centered quadratic coupling cost in terms of `covMatrix` and
`crossCovMatrix`. -/
theorem integral_centered_norm_sub_sq_eq_trace
    {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (μ : Measure _))
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (ν : Measure _))
    {π : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : π ∈ couplings μ ν) :
    ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖(z.1 - μ.meanVec) - (z.2 - ν.meanVec)‖ ^ 2 ∂(π : Measure _) =
      μ.covMatrix.trace + ν.covMatrix.trace - 2 * (π.crossCovMatrix μ ν).trace := by
  have hπ' :
      (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsCoupling
        (μ : Measure (EuclideanSpace ℝ (Fin d)))
        (ν : Measure (EuclideanSpace ℝ (Fin d))) := hπ
  have h2μ : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x) 2 (μ : Measure _) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hμ
  have h2ν : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y) 2 (ν : Measure _) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hν
  have h2₁_c :
      MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1 - μ.meanVec) 2
        (π : Measure _) :=
    (h2μ.comp_measurePreserving ⟨measurable_fst, hπ'.fst_eq⟩).sub (memLp_const _)
  have h2₂_c :
      MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.2 - ν.meanVec) 2
        (π : Measure _) :=
    (h2ν.comp_measurePreserving ⟨measurable_snd, hπ'.snd_eq⟩).sub (memLp_const _)
  have hsq₁ :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.1 - μ.meanVec‖ ^ 2)
        (π : Measure _) :=
    (memLp_two_iff_integrable_sq_norm h2₁_c.aestronglyMeasurable).mp h2₁_c
  have hsq₂ :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.2 - ν.meanVec‖ ^ 2)
        (π : Measure _) :=
    (memLp_two_iff_integrable_sq_norm h2₂_c.aestronglyMeasurable).mp h2₂_c
  have hcoord_prod : ∀ i : Fin d,
      Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (z.1 i - μ.meanVec i) * (z.2 i - ν.meanVec i))
        (π : Measure _) :=
    fun i ↦ (h2₁_c.eval_piLp i).integrable_mul (h2₂_c.eval_piLp i)
  have hinner_eq :
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          inner ℝ (z.1 - μ.meanVec) (z.2 - ν.meanVec)) =
        fun z ↦ ∑ i : Fin d, (z.1 i - μ.meanVec i) * (z.2 i - ν.meanVec i) := by
    ext z
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.inner_apply, PiLp.sub_apply, PiLp.sub_apply]
  have hinner_int :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          inner ℝ (z.1 - μ.meanVec) (z.2 - ν.meanVec))
        (π : Measure _) := by
    rw [hinner_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hcoord_prod i
  have hinner_trace :
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          inner ℝ (z.1 - μ.meanVec) (z.2 - ν.meanVec) ∂(π : Measure _) =
        (π.crossCovMatrix μ ν).trace := by
    rw [hinner_eq, integral_finsetSum Finset.univ fun i _ ↦ hcoord_prod i]
    rfl
  have htr₁ :
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖z.1 - μ.meanVec‖ ^ 2 ∂(π : Measure _) = μ.covMatrix.trace := by
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - μ.meanVec‖ ^ 2)
        ((π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map Prod.fst) :=
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x - μ.meanVec‖ ^ 2).aestronglyMeasurable
    rw [trace_covMatrix μ hμ, ← hπ'.fst_eq, Measure.fst,
      integral_map measurable_fst.aemeasurable hm]
  have htr₂ :
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖z.2 - ν.meanVec‖ ^ 2 ∂(π : Measure _) = ν.covMatrix.trace := by
    have hm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - ν.meanVec‖ ^ 2)
        ((π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map Prod.snd) :=
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖y - ν.meanVec‖ ^ 2).aestronglyMeasurable
    rw [trace_covMatrix ν hν, ← hπ'.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable hm]
  have hpt :
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖(z.1 - μ.meanVec) - (z.2 - ν.meanVec)‖ ^ 2) =
        fun z ↦ (‖z.1 - μ.meanVec‖ ^ 2 - 2 * inner ℝ (z.1 - μ.meanVec) (z.2 - ν.meanVec)) +
          ‖z.2 - ν.meanVec‖ ^ 2 := by
    ext z
    exact norm_sub_sq_real (z.1 - μ.meanVec) (z.2 - ν.meanVec)
  have hsq₁_sub :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖z.1 - μ.meanVec‖ ^ 2 - 2 * inner ℝ (z.1 - μ.meanVec) (z.2 - ν.meanVec))
        (π : Measure _) :=
    hsq₁.sub (hinner_int.const_mul 2)
  rw [hpt, integral_add hsq₁_sub hsq₂,
    integral_sub hsq₁ (hinner_int.const_mul 2), integral_const_mul,
    htr₁, htr₂, hinner_trace]
  ring

/-- The `2d × 2d` joint covariance block matrix `π.jointCovMatrix μ ν` of any coupling
`π ∈ couplings μ ν` with finite second moments is positive semidefinite. -/
lemma jointCovMatrix_posSemidef
    {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (μ : Measure _))
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (ν : Measure _))
    {π : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : π ∈ couplings μ ν) :
    (π.jointCovMatrix μ ν).PosSemidef := by
  have hπ' :
      (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsCoupling
        (μ : Measure (EuclideanSpace ℝ (Fin d)))
        (ν : Measure (EuclideanSpace ℝ (Fin d))) := hπ
  have h2μ : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x) 2 (μ : Measure _) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hμ
  have h2ν : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y) 2 (ν : Measure _) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hν
  have h2₁_c :
      MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1 - μ.meanVec) 2
        (π : Measure _) :=
    (h2μ.comp_measurePreserving ⟨measurable_fst, hπ'.fst_eq⟩).sub (memLp_const _)
  have h2₂_c :
      MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.2 - ν.meanVec) 2
        (π : Measure _) :=
    (h2ν.comp_measurePreserving ⟨measurable_snd, hπ'.snd_eq⟩).sub (memLp_const _)
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ :=
    fun z ↦ Sum.elim (fun i ↦ z.1 i - μ.meanVec i) (fun j ↦ z.2 j - ν.meanVec j)
  have hf : ∀ a : Fin d ⊕ Fin d,
      MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f z a) 2
        (π : Measure _) := by
    rintro (i | j)
    · exact h2₁_c.eval_piLp i
    · exact h2₂_c.eval_piLp j
  have hM : ∀ a b : Fin d ⊕ Fin d,
      π.jointCovMatrix μ ν a b = ∫ z, f z a * f z b ∂(π : Measure _) := by
    rintro (i | i) (j | j)
    · change μ.covMatrix i j =
        ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (z.1 i - μ.meanVec i) * (z.1 j - μ.meanVec j) ∂(π : Measure _)
      rw [covMatrix, Matrix.of_apply, ← hπ'.fst_eq, Measure.fst]
      exact integral_map measurable_fst.aemeasurable
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub continuous_const).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).sub
            continuous_const)).aestronglyMeasurable
    · rfl
    · simp only [jointCovMatrix, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, crossCovMatrix,
        Matrix.of_apply, f, Sum.elim_inr, Sum.elim_inl]
      congr 1
      ext z
      exact mul_comm _ _
    · change ν.covMatrix i j =
        ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (z.2 i - ν.meanVec i) * (z.2 j - ν.meanVec j) ∂(π : Measure _)
      rw [covMatrix, Matrix.of_apply, ← hπ'.snd_eq, Measure.snd]
      exact integral_map measurable_snd.aemeasurable
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub continuous_const).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).sub
            continuous_const)).aestronglyMeasurable
  exact posSemidef_of_integral_mul hf hM

/-- Coupling-level Gelbrich lower bound: every coupling `π ∈ couplings μ ν` has quadratic transport
cost bounded below by the squared mean difference plus the Bures–Wasserstein squared distance
between the covariance matrices. -/
theorem gelbrich_coupling_lower_bound
    {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (μ : Measure _))
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (ν : Measure _))
    {π : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : π ∈ couplings μ ν) :
    ‖μ.meanVec - ν.meanVec‖ ^ 2 + Matrix.buresSq μ.covMatrix ν.covMatrix ≤
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖z.1 - z.2‖ ^ 2 ∂(π : Measure _) := by
  rw [integral_norm_sub_sq_eq_mean_add_centered hμ hν hπ,
    integral_centered_norm_sub_sq_eq_trace hμ hν hπ]
  exact add_le_add le_rfl (jointCovMatrix_posSemidef hμ hν hπ).buresSq_le_trace_sub_two_mul_trace

/-- **Gelbrich lower bound** (Gelbrich 1990; Dowson–Landau 1982): for any two probability measures
`μ` and `ν` on `EuclideanSpace ℝ (Fin d)` with finite second moments, the squared `2`-Wasserstein
distance is bounded below by the squared Euclidean distance between their means plus the
Bures–Wasserstein squared distance between their covariance matrices. -/
theorem gelbrich_lower_bound
    {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (μ : Measure _))
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (ν : Measure _)) :
    ENNReal.ofReal (‖μ.meanVec - ν.meanVec‖ ^ 2 + Matrix.buresSq μ.covMatrix ν.covMatrix) ≤
      (wassersteinEDist 2 μ ν) ^ (2 : ℝ) := by
  rw [wassersteinEDist, one_div, ENNReal.rpow_inv_rpow two_ne_zero]
  refine le_optimalTransportCost_iff.mpr fun π hπ ↦ ?_
  have hπ' :
      (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsCoupling
        (μ : Measure (EuclideanSpace ℝ (Fin d)))
        (ν : Measure (EuclideanSpace ℝ (Fin d))) := hπ
  have h2μ : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x) 2 (μ : Measure _) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hμ
  have h2ν : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y) 2 (ν : Measure _) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hν
  have h2_diff :
      MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1 - z.2) 2
        (π : Measure _) :=
    (h2μ.comp_measurePreserving ⟨measurable_fst, hπ'.fst_eq⟩).sub
      (h2ν.comp_measurePreserving ⟨measurable_snd, hπ'.snd_eq⟩)
  have hdiff_int :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.1 - z.2‖ ^ 2)
        (π : Measure _) :=
    (memLp_two_iff_integrable_sq_norm h2_diff.aestronglyMeasurable).mp h2_diff
  have hcost_eq :
      ENNReal.ofReal
          (∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ‖z.1 - z.2‖ ^ 2 ∂(π : Measure _)) =
        ∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure _) := by
    rw [ofReal_integral_eq_lintegral_ofReal hdiff_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two,
      dist_eq_norm, Real.rpow_two]
  rw [← hcost_eq]
  exact ENNReal.ofReal_le_ofReal (gelbrich_coupling_lower_bound hμ hν hπ)

/-- Gelbrich's lower bound stated directly in terms of `ProbabilityMeasure.HasFiniteMoment 2`. -/
theorem gelbrich_lower_bound_of_hasFiniteMoment
    {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν) :
    ENNReal.ofReal (‖μ.meanVec - ν.meanVec‖ ^ 2 + Matrix.buresSq μ.covMatrix ν.covMatrix) ≤
      (wassersteinEDist 2 μ ν) ^ (2 : ℝ) :=
  gelbrich_lower_bound
    ((hasFiniteMoment_two_iff_integrable_sq_norm μ).mp hμ)
    ((hasFiniteMoment_two_iff_integrable_sq_norm ν).mp hν)

/-- Real-valued form of Gelbrich's lower bound for probability measures with finite second moments
on `EuclideanSpace ℝ (Fin d)`. -/
theorem gelbrich_lower_bound_toReal
    {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (μ : Measure _))
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (ν : Measure _)) :
    ‖μ.meanVec - ν.meanVec‖ ^ 2 + Matrix.buresSq μ.covMatrix ν.covMatrix ≤
      (wassersteinEDist 2 μ ν).toReal ^ 2 := by
  have hfin : wassersteinEDist 2 μ ν < ⊤ :=
    wassersteinEDist_lt_top (by norm_num)
      ((hasFiniteMoment_two_iff_integrable_sq_norm μ).mpr hμ)
      ((hasFiniteMoment_two_iff_integrable_sq_norm ν).mpr hν)
  have hfin2 : (wassersteinEDist 2 μ ν) ^ (2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg zero_le_two hfin.ne).ne
  have hnn : 0 ≤ ‖μ.meanVec - ν.meanVec‖ ^ 2 + Matrix.buresSq μ.covMatrix ν.covMatrix :=
    add_nonneg (sq_nonneg _)
      (Matrix.buresSq_nonneg (covMatrix_posSemidef μ hμ) (covMatrix_posSemidef ν hν))
  have hle := ENNReal.toReal_mono hfin2 (gelbrich_lower_bound hμ hν)
  rwa [ENNReal.toReal_ofReal hnn, ← ENNReal.toReal_rpow, Real.rpow_two] at hle

end CouplingsAndGelbrich

end ProbabilityMeasure

end MeasureTheory
