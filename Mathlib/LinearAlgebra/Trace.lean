/-
Copyright (c) 2019 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen, Antoine Labelle
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.TensorProduct.Free

import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Trace of a linear map

This file defines the trace of a linear map.

See also `Mathlib/LinearAlgebra/Matrix/Trace.lean` for the trace of a matrix.

## Tags

linear map, trace, diagonal
-/

@[expose] public section

noncomputable section

universe u v w

namespace LinearMap

open scoped Matrix
open Module TensorProduct

section

variable (R : Type u) [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]
variable {ι : Type w} [DecidableEq ι] [Fintype ι]
variable {κ : Type*} [DecidableEq κ] [Fintype κ]
variable (b : Basis ι R M) (c : Basis κ R M)

/-- The trace of an endomorphism given a basis. -/
@[deprecated "`LinearMap.trace` no longer uses this helper. If this was being used downstream it
  can be replaced with `Matrix.traceLinearMap ι R R ∘ₗ LinearMap.toMatrix b b`"
  (since := "2026-12-10")]
def traceAux : (M →ₗ[R] M) →ₗ[R] R :=
  Matrix.traceLinearMap ι R R ∘ₗ ↑(LinearMap.toMatrix b b)

-- Can't be `simp` because it would cause a loop.
@[deprecated "`LinearMap.traceAux` is being deprecated." (since := "2026-12-10")]
theorem traceAux_def (b : Basis ι R M) (f : M →ₗ[R] M) :
    traceAux R b f = Matrix.trace (LinearMap.toMatrix b b f) :=
  rfl

/-- The `Matrix.trace` of a linear map is independent of basis. For the corresponding equivalence of
linear maps see `LinearMap.traceLinearMap_comp_toMatrix_eq`. -/
theorem trace_toMatrix_eq_trace_toMatrix (f : M →ₗ[R] M) :
    (toMatrix b b f).trace = (toMatrix c c f).trace := by
  trans (toMatrix c b id * toMatrix c c f * toMatrix b c id).trace
  · simp [← toMatrix_comp]
  · simp [Matrix.trace_mul_comm _ (toMatrix b c id), ← Matrix.mul_assoc, ← toMatrix_comp c _ c]

/-- `LinearMap.trace_toMatrix_eq_trace_toMatrix` as an equivalence of linear maps. -/
theorem traceLinearMap_comp_toMatrix_eq : Matrix.traceLinearMap ι R R ∘ₗ toMatrix b b =
    Matrix.traceLinearMap κ R R ∘ₗ (toMatrix c c).toLinearMap :=
  LinearMap.ext (fun f ↦ trace_toMatrix_eq_trace_toMatrix R b c f)

@[deprecated "`LinearMap.traceAux` is being deprecated, `LinearMap.traceLinearMap_comp_toMatrix_eq`
  now proves this result (with `traceAux` unfolded)" (since := "2026-12-10")]
theorem traceAux_eq : traceAux R b = traceAux R c :=
  LinearMap.ext fun f =>
    calc
      Matrix.trace (LinearMap.toMatrix b b f) =
          Matrix.trace (LinearMap.toMatrix b b ((LinearMap.id.comp f).comp LinearMap.id)) := by
        rw [LinearMap.id_comp, LinearMap.comp_id]
      _ = Matrix.trace (LinearMap.toMatrix c b LinearMap.id * LinearMap.toMatrix c c f *
          LinearMap.toMatrix b c LinearMap.id) := by
        rw [LinearMap.toMatrix_comp _ c, LinearMap.toMatrix_comp _ c]
      _ = Matrix.trace (LinearMap.toMatrix c c f * LinearMap.toMatrix b c LinearMap.id *
          LinearMap.toMatrix c b LinearMap.id) := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = Matrix.trace (LinearMap.toMatrix c c ((f.comp LinearMap.id).comp LinearMap.id)) := by
        rw [LinearMap.toMatrix_comp _ b, LinearMap.toMatrix_comp _ c]
      _ = Matrix.trace (LinearMap.toMatrix c c f) := by rw [LinearMap.comp_id, LinearMap.comp_id]

variable (M) in
open scoped Classical in
/-- The trace of an endomorphism `M →ₗ[R] M` independent of basis.

**Caution:** This definition does not impose `[Finite M]` or `[Free M]`, but if `M` does not have a
finite basis then `trace R M = 0`.

Given a finite basis, `trace R M` can be expanded using the backwards direction of
`traceLinearMap_comp_toMatrix`. If no such basis exists, then `trace R M = 0` can be obtained from
`trace_eq_zero_of_isEmpty`.
-/
def trace : (M →ₗ[R] M) →ₗ[R] R :=
  /- We use a `Finset M` as the index type to encapsulate the underlying basis since a general index
  `ι : Type*` would need additional `DecidableEq` and `Fintype` instance arguments (which can't be
  put in the existential quantifier due to proof irrelevance). -/
  if H : ∃ s : Finset M, Nonempty (Basis s R M) then
    Matrix.traceLinearMap H.choose R R ∘ₗ toMatrix H.choose_spec.some H.choose_spec.some
  else 0

/-- `LinearMap.trace_eq_matrix_trace` (with the equality filped) as an equivalence of linear maps.
-/
@[simp]
theorem traceLinearMap_comp_toMatrix :
    Matrix.traceLinearMap ι R R ∘ₗ toMatrix b b = trace R M := by
  classical
  ext
  rw [trace, dite_eq_left ⟨Finset.univ.image b, ⟨b.reindexFinsetRange⟩⟩]
  apply trace_toMatrix_eq_trace_toMatrix

theorem trace_eq_zero_of_isEmpty (h : ∀ s : Finset M, IsEmpty (Basis s R M)) : trace R M = 0 := by
  apply dite_eq_right
  simp_rw [not_exists, not_nonempty_iff, h, forall_true_iff]

/-- The `LinearMap.trace` of an endomorphism is equal to its `Matrix.trace` in a given basis. For
the corrseponding equivalence of linear maps (with the equality flipped) see
`trace_eq_traceLinearMap_comp_toMatrix`. -/
theorem trace_eq_matrix_trace (f : M →ₗ[R] M) :
    trace R M f = Matrix.trace (LinearMap.toMatrix b b f) := by
  simp [← traceLinearMap_comp_toMatrix R b, -traceLinearMap_comp_toMatrix]

@[deprecated "This result is now a special case of `trace_eq_matrix_trace` (the proof of
  `trace_eq_matrix_trace` has been refactored and no longer depends on this theorem)."
  (since := "2026-12-14")]
alias trace_eq_matrix_trace_of_finset := trace_eq_matrix_trace

variable {R} in
@[simp] theorem _root_.Matrix.trace_toLin_eq (A : Matrix ι ι R) (b : Basis ι R M) :
    trace R _ (Matrix.toLin b b A) = A.trace := by
  simp [trace_eq_matrix_trace R b]

omit [DecidableEq ι] in
variable {R} in
@[simp] theorem _root_.Matrix.trace_mulVecLin_eq (A : Matrix ι ι R) :
    trace R _ A.mulVecLin = A.trace :=
  by classical exact A.trace_toLin_eq (Pi.basisFun R ι)

variable {R} in
@[deprecated Matrix.trace_mulVecLin_eq +typeChanged (since := "2026-11-25")]
theorem _root_.Matrix.trace_toLin'_eq (A : Matrix ι ι R) :
    LinearMap.trace R _ A.toLin' = A.trace :=
  A.trace_mulVecLin_eq

theorem trace_mul_comm (f g : M →ₗ[R] M) : trace R M (f * g) = trace R M (g * f) := by
  classical
  by_cases H : ∃ s : Finset M, Nonempty (Basis s R M)
  · simpa [trace_eq_matrix_trace R H.choose_spec.some, toMatrix_mul] using Matrix.trace_mul_comm _ _
  · simp [trace, dite_eq_right H, -traceLinearMap_comp_toMatrix]

lemma trace_mul_cycle (f g h : M →ₗ[R] M) :
    trace R M (f * g * h) = trace R M (h * f * g) := by
  rw [trace_mul_comm, ← mul_assoc]

lemma trace_mul_cycle_assoc (f g h : M →ₗ[R] M) :
    trace R M (f * (g * h)) = trace R M (h * (f * g)) := by
  rw [← mul_assoc, trace_mul_comm]

@[deprecated (since := "2026-12-10")]
alias trace_mul_cycle' := trace_mul_cycle_assoc

lemma trace_lie_mul_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f g h : M →ₗ[R] M) : trace R M (⁅f, g⁆ * h) = trace R M (f * ⁅g, h⁆) := by
  simp_rw [Ring.lie_def, sub_mul, mul_sub, map_sub, ← mul_assoc, trace_mul_cycle R f h g]

/-- The trace of an endomorphism is invariant under conjugation by an element of `GL(M)` -/
@[simp]
theorem trace_conj_inv_right (g : M →ₗ[R] M) (f : (M →ₗ[R] M)ˣ) :
    trace R M (f * g * f⁻¹) = trace R M g := by
  simp [trace_mul_cycle R f g]

@[deprecated (since := "2026-12-10")]
alias trace_conj := trace_conj_inv_right

/-- The trace of an endomorphism is invariant under conjugation by an element of `GL(M)` -/
@[simp]
theorem trace_conj_inv_right_assoc (g : M →ₗ[R] M) (f : (M →ₗ[R] M)ˣ) :
    trace R M (f * (g * f⁻¹)) = trace R M g := by
  simp [← mul_assoc]

/-- The trace of an endomorphism is invariant under conjugation by an element of `GL(M)` -/
@[simp]
theorem trace_conj_inv_left (g : M →ₗ[R] M) (f : (M →ₗ[R] M)ˣ) :
    trace R M (f⁻¹ * g * f) = trace R M g := by
  simp [trace_mul_cycle]

/-- The trace of an endomorphism is invariant under conjugation by an element of `GL(M)` -/
@[simp]
theorem trace_conj_inv_left_assoc (g : M →ₗ[R] M) (f : (M →ₗ[R] M)ˣ) :
    trace R M (f⁻¹ * (g * f)) = trace R M g := by
  simp [← mul_assoc]

@[simp]
lemma trace_lie {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (f g : Module.End R M) :
    trace R M ⁅f, g⁆ = 0 := by
  simp [Ring.lie_def, trace_mul_comm]

end

section

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable (N P : Type*) [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable {ι : Type*}

/-- The trace of a linear map corresponds to the contraction pairing under the isomorphism
`End(M) ≃ M* ⊗ M` -/
theorem trace_eq_contract_of_basis [Finite ι] (b : Basis ι R M) :
    LinearMap.trace R M ∘ₗ dualTensorHom R M M = contractLeft R M := by
  classical
    cases nonempty_fintype ι
    apply Basis.ext (Basis.tensorProduct (Basis.dualBasis b) b)
    rintro ⟨i, j⟩
    simp only [Function.comp_apply, Basis.tensorProduct_apply, Basis.coe_dualBasis, coe_comp]
    rw [trace_eq_matrix_trace R b, toMatrix_dualTensorHom]
    obtain rfl | hij := eq_or_ne i j
    · simp
    rw [Matrix.trace_single_eq_of_ne j i (1 : R) hij.symm]
    simp [hij]

/-- The trace of a linear map corresponds to the contraction pairing under the isomorphism
`End(M) ≃ M* ⊗ M`. -/
theorem trace_eq_contract_of_basis' [Fintype ι] [DecidableEq ι] (b : Basis ι R M) :
    LinearMap.trace R M = contractLeft R M ∘ₗ (dualTensorHomEquivOfBasis b).symm.toLinearMap := by
  simp [LinearEquiv.eq_comp_toLinearMap_symm, trace_eq_contract_of_basis b]

section
variable (R M)
variable [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]

/-- When `M` is finite free, the trace of a linear map corresponds to the contraction pairing under
the isomorphism `End(M) ≃ M* ⊗ M`. -/
@[simp]
theorem trace_eq_contract : LinearMap.trace R M ∘ₗ dualTensorHom R M M = contractLeft R M :=
  trace_eq_contract_of_basis (Module.Free.chooseBasis R M)

@[simp]
theorem trace_eq_contract_apply (x : Module.Dual R M ⊗[R] M) :
    (LinearMap.trace R M) ((dualTensorHom R M M) x) = contractLeft R M x := by
  rw [← comp_apply, trace_eq_contract]

/-- When `M` is finite free, the trace of a linear map corresponds to the contraction pairing under
the isomorphism `End(M) ≃ M* ⊗ M`. -/
theorem trace_eq_contract' :
    LinearMap.trace R M = contractLeft R M ∘ₗ (dualTensorHomEquiv R M M).symm.toLinearMap := by
  rw [← dualTensorHomEquivOfBasis_eq_dualTensorHomEquiv (Module.Free.chooseBasis R M)]
  exact trace_eq_contract_of_basis' _

/-- The trace of the identity endomorphism is the dimension of the free module. -/
@[simp]
theorem trace_one : trace R M 1 = (finrank R M : R) := by
  cases subsingleton_or_nontrivial R
  · simp [eq_iff_true_of_subsingleton]
  have b := Module.Free.chooseBasis R M
  rw [trace_eq_matrix_trace R b, toMatrix_one, finrank_eq_card_chooseBasisIndex]
  simp

/-- The trace of the identity endomorphism is the dimension of the free module. -/
@[simp]
theorem trace_id : trace R M id = (finrank R M : R) := by rw [← Module.End.one_eq_id, trace_one]

@[simp]
theorem trace_transpose : trace R (Module.Dual R M) ∘ₗ Module.Dual.transpose = trace R M := by
  let e := dualTensorHomEquiv R M M
  have h : Function.Surjective e.toLinearMap := e.surjective
  refine (cancel_right h).1 ?_
  ext f m; simp [e]

theorem trace_prodMap :
    trace R (M × N) ∘ₗ prodMapLinear R M N M N R = coprod (trace R M) (trace R N) := by
  let e := (dualTensorHomEquiv R M M).prodCongr (dualTensorHomEquiv R N N)
  refine (cancel_right e.surjective).1 ?_
  ext <;> simp [e]

variable {R M N P}

theorem trace_prodMap' (f : M →ₗ[R] M) (g : N →ₗ[R] N) :
    trace R (M × N) (prodMap f g) = trace R M f + trace R N g := by
  simpa using congr($(trace_prodMap R M N) (f, g))

variable (R M N P)

open TensorProduct Function

theorem trace_tensorProduct : compr₂ (mapBilinear (.id R) M N M N) (trace R (M ⊗ N)) =
    compl₁₂ (lsmul R R : R →ₗ[R] R →ₗ[R] R) (trace R M) (trace R N) := by
  apply
    (compl₁₂_inj (show Surjective (dualTensorHom R M M) from (dualTensorHomEquiv R M M).surjective)
        (show Surjective (dualTensorHom R N N) from (dualTensorHomEquiv R N N).surjective)).1
  ext f m g n
  simp only [AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    coe_restrictScalars, compl₁₂_apply, compr₂_apply, mapBilinear_apply,
    trace_eq_contract_apply, contractLeft_apply, lsmul_apply, smul_eq_mul,
    map_dualTensorHom, dualDistrib_apply]

theorem trace_comp_comm :
    compr₂ (llcomp R M N M) (trace R M) = compr₂ (llcomp R N M N).flip (trace R N) := by
  apply
    (compl₁₂_inj (show Surjective (dualTensorHom R N M) from (dualTensorHomEquiv R N M).surjective)
        (show Surjective (dualTensorHom R M N) from (dualTensorHomEquiv R M N).surjective)).1
  ext g m f n
  simp only [AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    coe_restrictScalars, compl₁₂_apply, compr₂_apply, flip_apply, llcomp_apply',
    comp_dualTensorHom, LinearMapClass.map_smul, trace_eq_contract_apply,
    contractLeft_apply, smul_eq_mul, mul_comm]

variable {R M N P}

@[simp]
theorem trace_transpose' (f : M →ₗ[R] M) :
    trace R _ (Module.Dual.transpose (R := R) f) = trace R M f := by
  rw [← comp_apply, trace_transpose]

theorem trace_tensorProduct' (f : M →ₗ[R] M) (g : N →ₗ[R] N) :
    trace R (M ⊗ N) (map f g) = trace R M f * trace R N g := by
  have h := LinearMap.ext_iff.1 (LinearMap.ext_iff.1 (trace_tensorProduct R M N) f) g
  simp only [compr₂_apply, mapBilinear_apply, compl₁₂_apply, lsmul_apply,
    smul_eq_mul] at h
  exact h

theorem trace_comp_comm' (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    trace R M (g ∘ₗ f) = trace R N (f ∘ₗ g) := by
  have h := LinearMap.ext_iff.1 (LinearMap.ext_iff.1 (trace_comp_comm R M N) g) f
  simp only [llcomp_apply', compr₂_apply, flip_apply] at h
  exact h

@[simp]
lemma trace_smulRight (f : M →ₗ[R] R) (x : M) :
    trace R M (f.smulRight x) = f x := by
  rw [trace_eq_matrix_trace _ (Free.chooseBasis R M), ← (Free.chooseBasis R M).sum_repr x]
  simp [-Basis.sum_repr, dotProduct]

end

variable {N P}

variable [Module.Free R N] [Module.Finite R N] [Module.Free R P] [Module.Finite R P] in
lemma trace_comp_cycle (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : P →ₗ[R] M) :
    trace R P (g ∘ₗ f ∘ₗ h) = trace R N (f ∘ₗ h ∘ₗ g) := by
  rw [trace_comp_comm', comp_assoc]

variable [Module.Free R M] [Module.Finite R M] [Module.Free R P] [Module.Finite R P] in
lemma trace_comp_cycle_assoc (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : P →ₗ[R] M) :
    trace R P ((g ∘ₗ f) ∘ₗ h) = trace R M ((h ∘ₗ g) ∘ₗ f) := by
  rw [trace_comp_comm', ← comp_assoc]

@[deprecated (since := "2026-12-10")]
alias trace_comp_cycle' := trace_comp_cycle_assoc

@[simp]
theorem trace_linearEquivConj (f : M →ₗ[R] M) (e : M ≃ₗ[R] N) :
    trace R N (e.conj f) = trace R M f := by
  classical
  by_cases hM : ∃ s : Finset M, Nonempty (Basis s R M)
  · obtain ⟨s, ⟨b⟩⟩ := hM
    have := Module.Finite.of_basis b
    have := (Module.free_def R M).mpr ⟨_, ⟨b⟩⟩
    have := Module.Finite.of_basis (b.map e)
    have := (Module.free_def R N).mpr ⟨_, ⟨(b.map e).reindex (e.toEquiv.image _)⟩⟩
    simp [e.conj_apply, trace_comp_comm', ← comp_assoc]
  · rw [trace, trace, dite_eq_right hM, dite_eq_right ?_, LinearMap.zero_apply,
      LinearMap.zero_apply]
    rintro ⟨s, ⟨b⟩⟩
    exact hM ⟨s.image e.symm, ⟨(b.map e.symm).reindex
      ((e.symm.toEquiv.image s).trans (Set.equivOfEq Finset.coe_image.symm))⟩⟩

@[deprecated (since := "2026-12-10")]
alias trace_conj' := trace_linearEquivConj

@[simp] theorem trace_map {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {F : Type*} [EquivLike F (End K V) (End K W)] [AlgEquivClass F K _ _]
    (f : F) (x : End K V) : (f x).trace K W = x.trace K V :=
  have ⟨_, h⟩ := (AlgEquiv.ofClass f).eq_linearEquivConjAlgEquiv
  (by simpa using congr($h x)) ▸ trace_linearEquivConj _ _

@[simp] theorem _root_.Matrix.trace_map {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    {F : Type*} [EquivLike F (Matrix m m K) (Matrix n n K)]
    [AlgEquivClass F K _ _] (f : F) (x : Matrix m m K) : (f x).trace = x.trace := by
  classical simpa [toMatrixAlgEquiv', Matrix.toLinAlgEquiv'] using
    LinearMap.trace_map ((Matrix.toLinAlgEquiv'.symm.trans
      (AlgEquiv.ofClass f)).trans Matrix.toLinAlgEquiv') x.toLin'

@[simp] theorem _root_.Matrix.trace_map' {K m F : Type*} [Field K] [Fintype m] [DecidableEq m]
    [FunLike F (Matrix m m K) (Matrix m m K)] [AlgHomClass F K _ _] (f : F) (x : Matrix m m K) :
    (f x).trace = x.trace := by
  by_cases! Nonempty m
  · exact Matrix.trace_map (AlgEquiv.ofBijective _ (AlgHom.ofClass f).bijective) x
  · simp

theorem IsProj.trace {p : Submodule R M} {f : M →ₗ[R] M} (h : IsProj p f) [Module.Free R p]
    [Module.Finite R p] [Module.Free R (ker f)] [Module.Finite R (ker f)] :
    trace R M f = (finrank R p : R) := by
  rw [h.eq_conj_prodMap, trace_linearEquivConj, trace_prodMap', trace_id, map_zero, add_zero]

open LinearMap in
/-- An idempotent endomorphism of a module over a characteristic-zero commutative ring
with vanishing trace is the zero map, provided its range and kernel are finite and free.

The `Module.Free` and `Module.Finite` instance arguments on `range e` and `ker e` are
automatic over a field, and more generally over any principal ideal domain `R` for which
`M` itself is finite and free (submodules of finite free modules over a PID are finite
and free). -/
theorem IsIdempotentElem.trace_eq_zero_iff {R : Type*} [CommRing R] [CharZero R]
    {M : Type*} [AddCommGroup M] [Module R M]
    {e : M →ₗ[R] M} (he : IsIdempotentElem e)
    [Module.Free R (range e)] [Module.Finite R (range e)]
    [Module.Free R (ker e)] [Module.Finite R (ker e)] :
    trace R M e = 0 ↔ e = 0 := by
  rw [he.isProj_range.trace, Nat.cast_eq_zero, finrank_eq_zero_iff_of_free,
    Submodule.subsingleton_iff_eq_bot, range_eq_bot]

alias ⟨IsIdempotentElem.eq_zero_of_trace_eq_zero, _⟩ := IsIdempotentElem.trace_eq_zero_iff

lemma isNilpotent_trace_of_isNilpotent {f : M →ₗ[R] M} (hf : IsNilpotent f) :
    IsNilpotent (trace R M f) := by
  by_cases H : ∃ s : Finset M, Nonempty (Basis s R M)
  swap
  · rw [LinearMap.trace, dite_eq_right H]
    exact IsNilpotent.zero
  obtain ⟨s, ⟨b⟩⟩ := H
  classical
  rw [trace_eq_matrix_trace R b]
  apply Matrix.isNilpotent_trace_of_isNilpotent
  simpa

lemma trace_comp_eq_mul_of_commute_of_isNilpotent [IsReduced R] {f g : Module.End R M}
    (μ : R) (h_comm : Commute f g) (hg : IsNilpotent (g - algebraMap R _ μ)) :
    trace R M (f ∘ₗ g) = μ * trace R M f := by
  set n := g - algebraMap R _ μ
  replace hg : trace R M (f ∘ₗ n) = 0 := by
    rw [← isNilpotent_iff_eq_zero, ← Module.End.mul_eq_comp]
    refine isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_left ?_ hg)
    exact h_comm.sub_right (Algebra.commute_algebraMap_right μ f)
  have hμ : g = algebraMap R _ μ + n := eq_add_of_sub_eq' rfl
  have : f ∘ₗ algebraMap R _ μ = μ • f := by ext; simp -- TODO Surely exists?
  rw [hμ, comp_add, map_add, hg, add_zero, this, map_smul, smul_eq_mul]

-- This result requires `Mathlib/RingTheory/TensorProduct/Free.lean`.
-- Maybe it should move elsewhere?
@[simp]
lemma trace_baseChange [Module.Free R M] [Module.Finite R M]
    (f : M →ₗ[R] M) (A : Type*) [CommRing A] [Algebra R A] :
    trace A _ (f.baseChange A) = algebraMap R A (trace R _ f) := by
  let b := Module.Free.chooseBasis R M
  let b' := Algebra.TensorProduct.basis A b
  change _ = (algebraMap R A : R →+ A) _
  simp [b', trace_eq_matrix_trace R b, trace_eq_matrix_trace A b', AddMonoidHom.map_trace]

end

end LinearMap

/-- If `S` is an `R`-algebra that is free of rank `1` over `R`, the map `R →+* S` is an
isomorphism. -/
lemma Module.Free.bijective_algebraMap_of_finrank_eq_one {R S : Type*} [CommRing R] [Ring S]
    [Algebra R S] [Nontrivial R] [Free R S] (h : finrank R S = 1) :
    Function.Bijective (algebraMap R S) := by
  have : Module.Finite R S := finite_of_finrank_pos (by grind)
  have : Free R (Module.End R S) := .of_equiv (dualTensorHomEquiv R S S)
  let f : S →ₐ[R] (S →ₗ[R] S) := Algebra.lmul R S
  have h1 : LinearMap.trace R S ∘ₗ f ∘ₗ Algebra.linearMap R S = LinearMap.id := by ext; simp [h]
  let b : Basis (Unit × Unit) R (End R S) :=
    .map (.tensorProduct (.dualBasis <| basisUnique Unit h) (basisUnique Unit h))
      (dualTensorHomEquiv R S S)
  have h2 : (f ∘ₗ Algebra.linearMap R S) ∘ₗ LinearMap.trace R S = LinearMap.id :=
    b.ext fun i ↦
      (basisUnique Unit h).ext fun j ↦ (by simp [f, b, Basis.tensorProduct, dualTensorHomEquiv])
  let eq : R ≃ₗ[R] End R S := .ofLinearMap (f ∘ₗ Algebra.linearMap R S) (.trace R S) h2 h1
  have hf : Function.Bijective f := ⟨Algebra.lmul_injective, .of_comp eq.surjective⟩
  exact (Function.Bijective.of_comp_iff' hf _).mp eq.bijective
