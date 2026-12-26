/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.Basis

/-!
# Unimodular elements and completion to a basis

An element `v` of a module is _unimodular_ if some linear functional takes the value `1` at `v`.
For a free module this is equivalent to the coordinates of `v` in any basis generating the unit
ideal (for `M = ℤⁿ`: the gcd of the coordinates is `1`, i.e. `v` is a _primitive_ vector).

## Main definitions

* `Module.IsUnimodular R v`: some linear functional takes the value `1` at `v`.

## Main results

* `Module.Basis.isUnimodular_iff_span_repr_eq_top`: the coordinate characterisation of unimodularity
  in the free case.
* `Module.Basis.isUnimodular_iff_isCoprime`: the coordinate characterisation of unimodularity for a
  rank-two module.
* `Module.IsUnimodular.exists_basis_zero_eq`: a unimodular vector of a rank-two module can be
  completed to a basis.
* `Module.Free.isUnimodular_one`: in a nonzero algebra that is free as a module, `1` is unimodular.

## References

* {cite "lam_2006"}[T. Y. Lam, _Serre's Problem on Projective Modules_].
-/

public section

namespace Module

variable {R A F M N ι : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] {v : M}

variable (R v) in
/-- An element `v` of an `R`-module is _unimodular_ if some linear functional takes the value
`1` at `v`. -/
def IsUnimodular : Prop := ∃ f : M →ₗ[R] R, f v = 1

theorem isUnimodular_iff : IsUnimodular R v ↔ ∃ f : M →ₗ[R] R, f v = 1 := Iff.rfl

theorem isUnimodular_of_apply_eq_one {f : M →ₗ[R] R} (hf : f v = 1) : IsUnimodular R v := ⟨f, hf⟩

theorem IsUnimodular.ne_zero [Nontrivial R] (h : IsUnimodular R v) : v ≠ 0 := by
  rintro rfl
  simp [isUnimodular_iff] at h

theorem IsUnimodular.of_map [FunLike F M N] [LinearMapClass F R M N] {f : F}
    (h : IsUnimodular R <| f v) : IsUnimodular R v :=
  h.imp' (.comp · <| .ofClass f) fun _ ↦ id

@[simp]
theorem isUnimodular_map_iff [EquivLike F M N] [LinearEquivClass F R M N] {f : F} :
    IsUnimodular R (f v) ↔ IsUnimodular R v :=
  ⟨.of_map, fun _ ↦ .of_map <| by rwa [← LinearEquiv.coe_ofClass f, LinearEquiv.symm_apply_apply]⟩

alias ⟨_, IsUnimodular.map⟩ := isUnimodular_map_iff

theorem IsUnimodular.of_smul {G : Type*} [DistribSMul G M] [SMulCommClass G R M] {g : G}
    (h : IsUnimodular R <| g • v) : IsUnimodular R v :=
  h.of_map (f := DistribSMul.toLinearMap ..)

@[simp]
theorem isUnimodular_smul_iff {G : Type*} [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {g : G} : IsUnimodular R (g • v) ↔ IsUnimodular R v :=
  ⟨.of_smul, .map (f := DistribMulAction.toLinearEquiv ..)⟩

alias ⟨_, IsUnimodular.smul⟩ := isUnimodular_smul_iff

theorem IsUnimodular.units_smul {u : Rˣ} (h : IsUnimodular R v) : IsUnimodular R <| u • v :=
  h.elim fun f hf ↦ .of_map (f := f.smulRight ↑u⁻¹) ⟨.id, by simp [u.smul_def, hf]⟩

@[simp]
theorem isUnimodular_units_smul_iff {u : Rˣ} : IsUnimodular R (u • v) ↔ IsUnimodular R v :=
  ⟨(by simpa using ·.units_smul (u := u⁻¹)), .units_smul⟩

alias ⟨IsUnimodular.of_units_smul, _⟩ := isUnimodular_units_smul_iff

/-- A vector is unimodular iff its coordinates in a basis satisfy a Bézout identity. -/
theorem Basis.isUnimodular_iff_exists_sum_repr_eq_one (b : Basis ι R M) :
    IsUnimodular R v ↔ ∃ c : ι → R, (b.repr v).sum (fun i a ↦ a * c i) = 1 := by
  simp [isUnimodular_iff, b.constr ℕ |>.surjective.exists, constr_apply]

end Semiring

section Ring

variable [Ring R] [AddCommGroup M] [Module R M] {v : M}

@[simp]
theorem isUnimodular_neg_iff : IsUnimodular R (-v) ↔ IsUnimodular R v :=
  isUnimodular_map_iff (f := LinearEquiv.neg R)

alias ⟨IsUnimodular.of_neg, IsUnimodular.neg⟩ := isUnimodular_neg_iff

end Ring

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M] {b : Basis ι R M} {v : M}

/-- Coordinate characterisation of unimodularity in the free case: given a basis `b`, the
coordinates of `v` generate the unit ideal iff `v` is unimodular. -/
theorem Basis.isUnimodular_iff_span_repr_eq_top :
    IsUnimodular R v ↔ Ideal.span (Set.range (b.repr v)) = ⊤ := by
  simp [Ideal.eq_top_iff_one, span_repr_eq_range_applyₗ, isUnimodular_iff]

/-- Coordinate characterisation of unimodularity for a rank-two module: a vector is unimodular iff
its two coordinates in a basis are coprime. -/
theorem Basis.isUnimodular_iff_isCoprime (b : Basis (Fin 2) R M) :
    IsUnimodular R v ↔ IsCoprime (b.repr v 0) (b.repr v 1) := by
  simp [b.isUnimodular_iff_exists_sum_repr_eq_one, Fin.exists_fin_succ_pi, Finsupp.sum_fintype,
    IsCoprime, mul_comm]

theorem Basis.isUnimodular_of_isUnit_repr {i : ι} (h : IsUnit <| b.repr v i) : IsUnimodular R v :=
  isUnimodular_of_apply_eq_one (f := h.unit⁻¹ • b.coord i) <| by simp [Units.smul_def]

end CommSemiring

section CommRing

variable [CommRing R] [AddCommGroup M] [Module R M] {v : M}

/-- In a nonzero algebra that is free as a module, `1` is _unimodular_. -/
theorem Free.isUnimodular_one [Nontrivial A] [Ring A] [Algebra R A] [Free R A] :
    IsUnimodular R (1 : A) :=
  Basis.isUnimodular_iff_span_repr_eq_top.mpr (chooseBasis R A).span_repr_one_eq_top

/-- A unimodular vector of a rank-two module is the first vector of some basis. -/
theorem IsUnimodular.exists_basis_zero_eq (h : IsUnimodular R v) (b : Basis (Fin 2) R M) :
    ∃ e : Basis (Fin 2) R M, e 0 = v := by
  rcases b.isUnimodular_iff_isCoprime.mp h |>.exists_SL2_col 0 with ⟨g, hg⟩
  exact ⟨b.map <| g.val.toLinearEquiv b <| by simp, by simpa [b.ext_elem_iff] using hg⟩

end CommRing

section Semifield

variable [Semifield F] [AddCommMonoid M] [Module F M] [Projective F M] {v : M}

theorem isUnimodular_iff_ne_zero : IsUnimodular F v ↔ v ≠ 0 :=
  ⟨IsUnimodular.ne_zero, Projective.exists_dual_eq_one F⟩

end Semifield

section Pi

variable [CommSemiring R] {v : ι → R}

theorem isUnimodular_iff_exists_dotProduct_eq_one [Fintype ι] :
    IsUnimodular R v ↔ ∃ c : ι → R, v ⬝ᵥ c = 1 := by
  simp [Pi.basisFun R ι |>.isUnimodular_iff_exists_sum_repr_eq_one, Finsupp.sum_fintype, dotProduct]

alias ⟨IsUnimodular.exists_dotProduct_eq_one, _⟩ := isUnimodular_iff_exists_dotProduct_eq_one

theorem isUnimodular_iff_span_eq_top [Finite ι] : IsUnimodular R v ↔ Ideal.span (Set.range v) = ⊤ :=
  Pi.basisFun .. |>.isUnimodular_iff_span_repr_eq_top

alias ⟨IsUnimodular.span_eq_top, _⟩ := isUnimodular_iff_span_eq_top

theorem isUnimodular_of_isCoprime (i j : ι) (h : IsCoprime (v i) (v j)) : IsUnimodular R v :=
  h.elim fun a ⟨b, h⟩ ↦ isUnimodular_of_apply_eq_one (f := a • .proj i + b • .proj j) <| by simpa

theorem isUnimodular_iff_isCoprime {v : Fin 2 → R} : IsUnimodular R v ↔ IsCoprime (v 0) (v 1) :=
  Pi.basisFun .. |>.isUnimodular_iff_isCoprime

alias ⟨IsUnimodular.isCoprime, _⟩ := isUnimodular_iff_isCoprime

theorem isUnimodular_of_isUnit (i : ι) (h : IsUnit <| v i) : IsUnimodular R v :=
  isUnimodular_of_apply_eq_one (f := h.unit⁻¹ • .proj i) <| by simp [Units.smul_def]

theorem IsUnimodular.comp' [Finite ι] [CommSemiring A] {f : R →+* A} (h : IsUnimodular R v) :
    IsUnimodular A <| f ∘ v := by
  rw [isUnimodular_iff_span_eq_top, Set.range_comp, ← Ideal.map_span, h.span_eq_top, Ideal.map_top]

variable [Semifield F] [CommSemiring A] {f : F →+* A} {v : ι → F}

theorem IsUnimodular.comp (h : IsUnimodular F v) : IsUnimodular A <| f ∘ v :=
  Function.ne_iff.mp h.ne_zero |>.elim fun _ h' ↦ isUnimodular_of_isUnit _ <| h'.isUnit.map f

@[simp]
theorem isUnimodular_comp_iff [Nontrivial A] : IsUnimodular A (f ∘ v) ↔ IsUnimodular F v :=
  ⟨fun h ↦ Function.ne_iff.mp h.ne_zero |>.elim
    fun _ h' ↦ isUnimodular_of_isUnit _ <| Ne.isUnit <| ne_zero_of_map h', .comp⟩

alias ⟨IsUnimodular.of_comp, _⟩ := isUnimodular_comp_iff

end Pi

end Module
