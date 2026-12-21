/-
Copyright (c) 2025 Iván Renison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Renison, Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Traces in inner product spaces

This file contains various results about traces of (continuous) linear operators in
inner product spaces.

## Main definitions
 - `ContinuousLinearMap.trace` the trace for continuous linear maps between Hilbert spaces.

## Implementation details
The lemma `traceOfBasis_eq` shows that the trace is independent of basis. Hence, it matters not
which basis we choose for the definition of the map `trace`. Since there always exists at least one
such basis by the theorem `exists_hilbertBasis` we use the axiom of choice to simply choose any.
This mirrors the construction of `LinearMap.trace`.

## TODO
 - generalize `IsPositive.traceOfBasis_eq`, and the results depending on it, from `E →L[ℂ] E` to
   `E →L[𝕜] E` once CFC for the latter has been implemented.
 - generalize `trace_rankOne` from linear maps on a finite dimensional space to continuous linear
   maps on an infinite dimensional space.
-/

public section

namespace LinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

open scoped InnerProductSpace

lemma trace_eq_sum_inner (T : E →ₗ[𝕜] E) (b : OrthonormalBasis ι 𝕜 E) :
    T.trace 𝕜 E = ∑ i, ⟪b i, T (b i)⟫_𝕜 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis T]
  apply Fintype.sum_congr
  intro i
  rw [Matrix.diag_apply, T.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply]

variable [FiniteDimensional 𝕜 E]
variable {n : ℕ} (hn : Module.finrank 𝕜 E = n)

lemma IsSymmetric.trace_eq_sum_eigenvalues {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    T.trace 𝕜 E = ∑ i, hT.eigenvalues hn i := by
  simp [Module.End.trace_eq_sum_roots_charpoly_of_splits hT.splits_charpoly,
    hT.roots_charpoly_eq_eigenvalues hn, List.sum_ofFn]

lemma IsSymmetric.re_trace_eq_sum_eigenvalues {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    RCLike.re (T.trace 𝕜 E) = ∑ i, hT.eigenvalues hn i := by
  rw [hT.trace_eq_sum_eigenvalues]
  exact RCLike.ofReal_re_ax _

open InnerProductSpace in
@[simp]
lemma _root_.InnerProductSpace.trace_rankOne (x y : E) :
    (rankOne 𝕜 x y).trace 𝕜 E = inner 𝕜 y x := by
  rw [rankOne_def', ContinuousLinearMap.toLinearMap_comp, trace_comp_comm',
    ← ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.comp_toSpanSingleton]
  simp [trace_eq_sum_inner _ (OrthonormalBasis.singleton Unit 𝕜)]

end LinearMap

namespace ContinuousLinearMap

open ComplexOrder
open scoped ComplexConjugate ENNReal InnerProductSpace

/-- The sum of the squared norms of the images of a Hilbert basis under `S` equals the corresponding
sum for the adjoint of `S`, for any choice of Hilbert bases. In particular, neither sum depends on
the choice of basis. -/
theorem tsum_eNorm_sq_adjoint {𝕜 E F ι ι' : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (S : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis ι' 𝕜 F) :
    ∑' j, ‖S.adjoint (c j)‖ₑ ^ 2 = ∑' i, ‖S (b i)‖ₑ ^ 2 := by
  simp_rw [← c.tsum_eNorm_inner_sq, ← b.tsum_eNorm_inner_sq]
  rw [tsum_comm]
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  rw [adjoint_inner_right, ← inner_conj_symm, RCLike.eNorm_conj]

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The trace of an operator on `E` for a given basis `b`. -/
@[expose]
noncomputable def traceOfBasis (A : E →L[𝕜] E) {ι : Type*} (b : HilbertBasis ι 𝕜 E) : 𝕜 :=
  ∑' i, ⟪b i, A (b i)⟫_𝕜

theorem traceOfBasis_def (A : E →L[𝕜] E) {ι : Type*} (b : HilbertBasis ι 𝕜 E) :
    traceOfBasis A b = ∑' i, ⟪b i, A (b i)⟫_𝕜 :=
  rfl

section Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem IsPositive.traceOfBasis_eq_tsum_eNorm_sq {A : H →L[ℂ] H} (hA : A.IsPositive) {ι : Type*}
    (b : HilbertBasis ι ℂ H) :
    traceOfBasis A b = (∑' i, ‖CFC.sqrt A (b i)‖ₑ ^ 2).toReal := by
  rw [traceOfBasis_def, ENNReal.tsum_toReal_eq fun _ ↦ by finiteness, Complex.ofReal_tsum]
  refine tsum_congr fun i ↦ ?_
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg, mul_apply_eq_comp,
    ← (CFC.sqrt_nonneg A).isSelfAdjoint.isSymmetric.apply_clm]
  simp [inner_self_eq_norm_sq_to_K]

theorem IsPositive.traceOfBasis_eq {A : H →L[ℂ] H} (hA : A.IsPositive) {ι ι' : Type*}
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H) :
    traceOfBasis A b = traceOfBasis A b' := by
  have h : (CFC.sqrt A).adjoint = CFC.sqrt A := (CFC.sqrt_nonneg A).isSelfAdjoint
  rw [hA.traceOfBasis_eq_tsum_eNorm_sq, hA.traceOfBasis_eq_tsum_eNorm_sq,
    ← tsum_eNorm_sq_adjoint _ b b', h]

end Complex

theorem IsPositive.traceOfBasis_eq_toReal_tsum {A : E →L[𝕜] E} (hA : A.IsPositive) {ι : Type*}
    (b : HilbertBasis ι 𝕜 E) :
    traceOfBasis A b = (∑' i, ENNReal.ofReal (RCLike.re ⟪b i, A (b i)⟫_𝕜)).toReal := by
  rw [traceOfBasis_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top, RCLike.ofReal_tsum]
  refine tsum_congr fun i ↦ ?_
  obtain ⟨hre, him⟩ := RCLike.nonneg_iff.mp (hA.inner_nonneg_right (b i))
  rw [ENNReal.toReal_ofReal hre]
  exact (RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr him)).symm

variable [CompleteSpace E]

variable (𝕜 E) in
/-- The index set of the Hilbert basis `traceBasis 𝕜 E` used to define
`ContinuousLinearMap.trace`. -/
noncomputable def traceBasisIndex : Set E := (exists_hilbertBasis 𝕜 E).choose

variable (𝕜 E) in
/-- An arbitrary Hilbert basis of `E`, used to define `ContinuousLinearMap.trace`. The trace of a
positive operator does not depend on this choice, see `traceOfBasis_eq`. -/
noncomputable def traceBasis : HilbertBasis (traceBasisIndex 𝕜 E) 𝕜 E :=
    (exists_hilbertBasis 𝕜 E).choose_spec.choose

/-- The trace of an operator on `E`. -/
@[expose]
noncomputable def trace (A : E →L[𝕜] E) : 𝕜 := traceOfBasis A (traceBasis 𝕜 E)

theorem trace_def (A : E →L[𝕜] E) : A.trace = A.traceOfBasis (traceBasis 𝕜 E) := rfl

variable (A : E →L[𝕜] E)

@[simp]
theorem trace_zero : trace (0 : E →L[𝕜] E) = 0 := by
  simp [trace_def, traceOfBasis_def]

@[simp]
theorem trace_smul (c : 𝕜) : (c • A).trace = c * A.trace := by
  simp [trace_def, traceOfBasis_def, ← tsum_mul_left, inner_smul_right]

@[simp]
theorem trace_adjoint : A.adjoint.trace = conj A.trace := by
  simp [trace_def, traceOfBasis_def, RCLike.conj_tsum, ContinuousLinearMap.adjoint_inner_right]

@[simp]
theorem trace_neg : (-A).trace = -A.trace := by
  simp [trace_def, traceOfBasis_def, tsum_neg]

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

instance : Finite (traceBasisIndex 𝕜 E) :=
  (traceBasis 𝕜 E).orthonormal.linearIndependent.finite

theorem trace_toLinearMap : A.toLinearMap.trace 𝕜 E = A.trace := by
  have := Fintype.ofFinite (traceBasisIndex 𝕜 E)
  simp [trace_def, traceOfBasis_def,
    LinearMap.trace_eq_sum_inner _ (traceBasis 𝕜 E).toOrthonormalBasis]

end FiniteDimensional

section IsPositive

variable {A B : E →L[𝕜] E}

theorem IsPositive.trace_nonneg (hA : A.IsPositive) : 0 ≤ A.trace :=
  tsum_nonneg fun _ ↦ hA.inner_nonneg_right _

theorem IsPositive.trace_add_le (hA : A.IsPositive) (hB : B.IsPositive) :
    trace (A + B) ≤ trace A + trace B := by
  simp_rw [trace_def, traceOfBasis_eq_toReal_tsum (hA.add hB), traceOfBasis_eq_toReal_tsum hA,
    traceOfBasis_eq_toReal_tsum hB, add_apply, inner_add_right, map_add,
    ENNReal.ofReal_add (hA.re_inner_nonneg_right _) (hB.re_inner_nonneg_right _), tsum_add]
  exact_mod_cast ENNReal.toReal_add_le

end IsPositive

section Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem IsPositive.trace_eq_traceOfBasis {A : H →L[ℂ] H} (hA : A.IsPositive) {ι : Type*}
    (b : HilbertBasis ι ℂ H) : trace A = traceOfBasis A b := by
  rw [trace_def]
  exact traceOfBasis_eq hA _ b

end Complex

end ContinuousLinearMap
