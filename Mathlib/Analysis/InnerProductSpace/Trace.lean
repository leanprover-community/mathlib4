/-
Copyright (c) 2025 Iván Renison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Renison, Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Traces in inner product spaces

This file contains various results about traces of (continuous) linear operators in
inner product spaces.

## Main definitions
 - `ContinuousLinearMap.trace` the trace for continuous linear maps on Hilbert spaces.
 - `ContinuousLinearMap.eTrace` the extended trace, with values in `ℝ≥0∞`. For positive operators
   it is additive and monotone, and `trace` is its real part.

## Main results
 - `ContinuousLinearMap.IsPositive.traceOfBasis_eq`: the trace of a positive operator does not
   depend on the basis.
 - `ContinuousLinearMap.IsPositive.eTraceOfBasis_eq`: the extended trace of a positive operator
   does not depend on the basis.
 - `ContinuousLinearMap.IsPositive.trace_eq_toReal_eTrace`: for a positive operator, the trace is
   the extended trace converted to a real number.

## Implementation details
The lemmas `IsPositive.traceOfBasis_eq` and `IsPositive.eTraceOfBasis_eq` show that the `trace` and
`eTrace` of positive operators are independent of basis. Hence, for these operators, it does not
matter which basis we choose for the definitions of the maps `trace` and `eTrace`. Since there
always exists at least one such basis by the theorem `exists_hilbertBasis` we use the axiom of
choice to simply choose any. This mirrors the construction of `LinearMap.trace`.

## TODO
 - generalize `IsPositive.traceOfBasis_eq` and `IsPositive.eTraceOfBasis_eq`, and the results
   depending on them, from `E →L[ℂ] E` to `E →L[𝕜] E` once CFC for the latter has been implemented.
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
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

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

/-! ### Trace and extended trace with respect to a given basis -/

/-- The trace of an operator on `E` for a given basis `b`.

When the sum doesn't converge, it takes the junk value `0`. -/
@[expose]
noncomputable def traceOfBasis (A : E →L[𝕜] E) {ι : Type*} (b : HilbertBasis ι 𝕜 E) : 𝕜 :=
  ∑' i, ⟪b i, A (b i)⟫_𝕜

theorem traceOfBasis_def (A : E →L[𝕜] E) {ι : Type*} (b : HilbertBasis ι 𝕜 E) :
    traceOfBasis A b = ∑' i, ⟪b i, A (b i)⟫_𝕜 :=
  rfl

/-- The extended trace of an operator on `E` for a given basis `b`: the sum of the positive parts
of the real parts of the diagonal entries. -/
@[expose]
noncomputable def eTraceOfBasis (A : E →L[𝕜] E) {ι : Type*} (b : HilbertBasis ι 𝕜 E) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, A (b i)⟫_𝕜)

theorem eTraceOfBasis_def (A : E →L[𝕜] E) {ι : Type*} (b : HilbertBasis ι 𝕜 E) :
    eTraceOfBasis A b = ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, A (b i)⟫_𝕜) :=
  rfl

section eTraceOfBasis

variable {ι : Type*} (b : HilbertBasis ι 𝕜 E)

@[simp]
theorem eTraceOfBasis_zero : eTraceOfBasis (0 : E →L[𝕜] E) b = 0 := by
  simp [eTraceOfBasis_def]

theorem eTraceOfBasis_mono {A B : E →L[𝕜] E} (h : A ≤ B) : eTraceOfBasis A b ≤ eTraceOfBasis B b :=
  tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal <| by
    simpa [inner_sub_right] using (le_def.mp h).re_inner_nonneg_right (b i)

variable {A B : E →L[𝕜] E}

theorem IsPositive.ofReal_re_inner (hA : A.IsPositive) (x : E) :
    ((RCLike.re ⟪x, A x⟫_𝕜 : ℝ) : 𝕜) = ⟪x, A x⟫_𝕜 :=
  hA.isSymmetric x x ▸ hA.isSymmetric.coe_re_inner_apply_self x

theorem IsPositive.traceOfBasis_eq_toReal_eTraceOfBasis (hA : A.IsPositive) :
    traceOfBasis A b = ((eTraceOfBasis A b).toReal : 𝕜) := by
  rw [traceOfBasis_def, eTraceOfBasis_def,
    ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top, RCLike.ofReal_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.toReal_ofReal (hA.re_inner_nonneg_right _), hA.ofReal_re_inner]

theorem IsPositive.eTraceOfBasis_add (hA : A.IsPositive) (hB : B.IsPositive) :
    eTraceOfBasis (A + B) b = eTraceOfBasis A b + eTraceOfBasis B b := by
  simp_rw [eTraceOfBasis_def, add_apply, inner_add_right, map_add,
    ENNReal.ofReal_add (hA.re_inner_nonneg_right _) (hB.re_inner_nonneg_right _), tsum_add]

/-- The diagonal of a positive operator with finite extended trace is summable. -/
theorem IsPositive.summable_of_eTraceOfBasis_ne_top (hA : A.IsPositive)
    (h : eTraceOfBasis A b ≠ ∞) : Summable fun i ↦ ⟪b i, A (b i)⟫_𝕜 := by
  have hs : Summable fun i ↦ RCLike.re ⟪b i, A (b i)⟫_𝕜 := by
    simpa [ENNReal.toReal_ofReal (hA.re_inner_nonneg_right _)] using ENNReal.summable_toReal h
  exact ((RCLike.summable_ofReal 𝕜).mpr hs).congr fun i ↦ hA.ofReal_re_inner _

end eTraceOfBasis

/-! ### The trace and the extended trace -/

variable [CompleteSpace E]

variable (𝕜 E) in
/-- The index set of the Hilbert basis `traceBasis 𝕜 E` used to define both
`ContinuousLinearMap.trace` and `ContinuousLinearMap.eTrace`. -/
noncomputable def traceBasisIndex : Set E := (exists_hilbertBasis 𝕜 E).choose

variable (𝕜 E) in
/-- An arbitrary Hilbert basis of `E`, used to define both `ContinuousLinearMap.trace` and
`ContinuousLinearMap.eTrace`. These do not depend on this choice, when the operator is of trace
class and positive respectively. -/
noncomputable def traceBasis : HilbertBasis (traceBasisIndex 𝕜 E) 𝕜 E :=
  (exists_hilbertBasis 𝕜 E).choose_spec.choose

/-- The trace of an operator on `E`. -/
@[expose]
noncomputable def trace (A : E →L[𝕜] E) : 𝕜 := traceOfBasis A (traceBasis 𝕜 E)

theorem trace_def (A : E →L[𝕜] E) : A.trace = A.traceOfBasis (traceBasis 𝕜 E) := rfl

/-- The extended trace of an operator on `E`: the sum of the positive parts
of the real parts of the diagonal entries. -/
@[expose]
noncomputable def eTrace (A : E →L[𝕜] E) : ℝ≥0∞ := eTraceOfBasis A (traceBasis 𝕜 E)

theorem eTrace_def (A : E →L[𝕜] E) : A.eTrace = A.eTraceOfBasis (traceBasis 𝕜 E) := rfl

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

@[simp]
theorem eTrace_zero : eTrace (0 : E →L[𝕜] E) = 0 := eTraceOfBasis_zero _

@[gcongr]
theorem eTrace_mono {A B : E →L[𝕜] E} (h : A ≤ B) : A.eTrace ≤ B.eTrace :=
  eTraceOfBasis_mono _ h

theorem eTrace_add_le (B : E →L[𝕜] E) : (A + B).eTrace ≤ A.eTrace + B.eTrace := by
  simp_rw [eTrace_def, eTraceOfBasis_def, add_apply, inner_add_right, map_add]
  rw [← tsum_add]
  exact tsum_le_tsum fun _ ↦ ENNReal.ofReal_add_le

theorem eTrace_smul (c : ℝ≥0) : (((c : ℝ) : 𝕜) • A).eTrace = c • A.eTrace := by
  rw [eTrace_def, eTrace_def, eTraceOfBasis_def, eTraceOfBasis_def, ENNReal.smul_def, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [smul_apply, inner_smul_right, RCLike.re_ofReal_mul]
  simp [ENNReal.ofReal_mul]

section Adjoint

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

theorem eTraceOfBasis_adjoint_comp_self (T : E →L[𝕜] F) {ι : Type*} (b : HilbertBasis ι 𝕜 E) :
    eTraceOfBasis (T.adjoint ∘L T) b = ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  refine tsum_congr fun i ↦ ?_
  rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem eTrace_adjoint_comp_self (T : E →L[𝕜] F) {ι : Type*} (b : HilbertBasis ι 𝕜 E) :
    (T.adjoint ∘L T).eTrace = ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  rw [eTrace_def, eTraceOfBasis_adjoint_comp_self,
    ← tsum_eNorm_sq_adjoint T (traceBasis 𝕜 E) (traceBasis 𝕜 F),
    tsum_eNorm_sq_adjoint T b (traceBasis 𝕜 F)]

theorem eTrace_comp_adjoint (T : E →L[𝕜] F) :
    (T ∘L T.adjoint).eTrace = (T.adjoint ∘L T).eTrace := by
  rw [eTrace_adjoint_comp_self T (traceBasis 𝕜 E),
    ← tsum_eNorm_sq_adjoint T (traceBasis 𝕜 E) (traceBasis 𝕜 F),
    ← eTrace_adjoint_comp_self T.adjoint (traceBasis 𝕜 F), adjoint_adjoint]

end Adjoint

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

instance : Finite (traceBasisIndex 𝕜 E) :=
  (traceBasis 𝕜 E).orthonormal.linearIndependent.finite

theorem trace_toLinearMap : A.toLinearMap.trace 𝕜 E = A.trace := by
  have := Fintype.ofFinite (traceBasisIndex 𝕜 E)
  simp [trace_def, traceOfBasis_def,
    LinearMap.trace_eq_sum_inner _ (traceBasis 𝕜 E).toOrthonormalBasis]

end FiniteDimensional

namespace IsPositive

section RCLike

variable {A B : E →L[𝕜] E}

theorem trace_eq_toReal_eTrace (hA : A.IsPositive) :
    A.trace = (A.eTrace.toReal : 𝕜) :=
  hA.traceOfBasis_eq_toReal_eTraceOfBasis _

theorem eTrace_add (hA : A.IsPositive) (hB : B.IsPositive) :
    (A + B).eTrace = A.eTrace + B.eTrace :=
  hA.eTraceOfBasis_add _ hB

theorem trace_nonneg (hA : A.IsPositive) : 0 ≤ A.trace :=
  tsum_nonneg fun _ ↦ hA.inner_nonneg_right _

end RCLike

/-! ### Independence of the basis -/

section Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

theorem eTraceOfBasis_eq_tsum_eNorm_sq (hA : A.IsPositive) {ι : Type*}
    (b : HilbertBasis ι ℂ H) :
    eTraceOfBasis A b = ∑' i, ‖CFC.sqrt A (b i)‖ₑ ^ 2 := by
  rw [← eTraceOfBasis_adjoint_comp_self, (CFC.sqrt_nonneg A).isSelfAdjoint.adjoint_eq, ← mul_def,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- `eTraceOfBasis` is independent of the choice of basis, when `A` is a positive operator. -/
theorem eTraceOfBasis_eq (hA : A.IsPositive) {ι ι' : Type*}
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H) :
    eTraceOfBasis A b = eTraceOfBasis A b' := by
  rw [hA.eTraceOfBasis_eq_tsum_eNorm_sq, hA.eTraceOfBasis_eq_tsum_eNorm_sq,
    ← tsum_eNorm_sq_adjoint _ b b', (CFC.sqrt_nonneg A).isSelfAdjoint.adjoint_eq]

/-- `eTrace` can be equivalently expressed in any basis, when `A` is a positive operator. -/
theorem eTrace_eq_eTraceOfBasis (hA : A.IsPositive) {ι : Type*}
    (b : HilbertBasis ι ℂ H) : A.eTrace = eTraceOfBasis A b :=
  hA.eTraceOfBasis_eq _ b

/-- `traceOfBasis` is independent of the choice of basis, when `A` is a positive operator. -/
theorem traceOfBasis_eq (hA : A.IsPositive) {ι ι' : Type*}
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H) :
    traceOfBasis A b = traceOfBasis A b' := by
  rw [hA.traceOfBasis_eq_toReal_eTraceOfBasis, hA.traceOfBasis_eq_toReal_eTraceOfBasis,
    hA.eTraceOfBasis_eq b b']

/-- `trace` can be equivalently expressed in any basis, when `A` is a positive operator. -/
theorem trace_eq_traceOfBasis (hA : A.IsPositive) {ι : Type*}
    (b : HilbertBasis ι ℂ H) : A.trace = traceOfBasis A b :=
  hA.traceOfBasis_eq _ b

theorem eTrace_eq_zero_iff (hA : A.IsPositive) : A.eTrace = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [eTrace_def, hA.eTraceOfBasis_eq_tsum_eNorm_sq, tsum_eq_zero_iff] at h
  have h0 : CFC.sqrt A = 0 := by
    refine ContinuousLinearMap.ext_on (s := Set.range (traceBasis ℂ H)) ?_ ?_
    · exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (traceBasis ℂ H).dense_span
    · rintro _ ⟨i, rfl⟩
      simpa using h i
  rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg, h0, mul_zero]

theorem summable_of_eTrace_ne_top (hA : A.IsPositive) (h : A.eTrace ≠ ∞) {ι : Type*}
    (b : HilbertBasis ι ℂ H) : Summable fun i ↦ ⟪b i, A (b i)⟫_ℂ :=
  hA.summable_of_eTraceOfBasis_ne_top b (hA.eTrace_eq_eTraceOfBasis b ▸ h)

theorem hasSum_traceOfBasis (hA : A.IsPositive) (h : A.eTrace ≠ ∞) {ι : Type*}
    (b : HilbertBasis ι ℂ H) : HasSum (fun i ↦ ⟪b i, A (b i)⟫_ℂ) (traceOfBasis A b) :=
  (hA.summable_of_eTrace_ne_top h b).hasSum

end Complex

end IsPositive

end ContinuousLinearMap
