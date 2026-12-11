/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Unimodular elements and completion to a basis

An element `v` of a module is _unimodular_ if some linear functional takes the value `1` at `v`.
For a free module this is equivalent to the coordinates of `v` in any basis generating the unit
ideal (for `M = ℤⁿ`: the gcd of the coordinates is `1`, i.e. `v` is a _primitive_ vector).

## Main definitions

* `Module.IsUnimodular R v`: some linear functional takes the value `1` at `v`.

## Main results

* `Module.Basis.span_repr_eq_range_applyₗ`: the coordinates of `v` in a basis generate the ideal of
  values taken at `v` by the linear functionals.
* `Module.Basis.isUnimodular_iff_span_repr_eq_top`: the coordinate characterisation of unimodularity
  in the free case.
* `Module.Basis.isUnimodular_iff_isCoprime`: the coordinate characterisation of unimodularity for a
  rank-two module.
* `Module.IsUnimodular.exists_basis_zero_eq`: a unimodular vector of a rank-two module can be
  completed to a basis.
* `Module.Free.isUnimodular_one`: in a nonzero algebra that is free as a module, `1` is unimodular.

## References

* [T. Y. Lam, _Serre's Problem on Projective Modules_][lam_2006].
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
    (hv : IsUnimodular R <| f v) : IsUnimodular R v :=
  hv.imp' (.comp · <| .ofClass f) fun _ ↦ id

theorem IsUnimodular.map [EquivLike F M N] [LinearEquivClass F R M N] (h : IsUnimodular R v)
    (f : F) : IsUnimodular R <| f v :=
  .of_map <| by rwa [← LinearEquiv.coe_ofClass f, LinearEquiv.symm_apply_apply]

@[simp]
theorem isUnimodular_map_iff [EquivLike F M N] [LinearEquivClass F R M N] (f : F) :
    IsUnimodular R (f v) ↔ IsUnimodular R v :=
  ⟨.of_map, (·.map f)⟩

theorem IsUnimodular.of_smul {G : Type*} [DistribSMul G M] [SMulCommClass G R M] {g : G}
    (h : IsUnimodular R <| g • v) : IsUnimodular R v :=
  h.of_map (f := DistribSMul.toLinearMap ..)

theorem IsUnimodular.smul {G : Type*} [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    (h : IsUnimodular R v) (g : G) : IsUnimodular R <| g • v :=
  h.map <| DistribMulAction.toLinearEquiv ..

@[simp]
theorem isUnimodular_smul_iff {G : Type*} [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    (g : G) : IsUnimodular R (g • v) ↔ IsUnimodular R v :=
  ⟨.of_smul, (·.smul g)⟩

theorem IsUnimodular.units_smul (h : IsUnimodular R v) (u : Rˣ) : IsUnimodular R <| u • v :=
  h.elim fun f hf ↦ .of_map (f := f.smulRight ↑u⁻¹) ⟨.id, by simp [u.smul_def, hf]⟩

@[simp]
theorem isUnimodular_units_smul_iff (u : Rˣ) : IsUnimodular R (u • v) ↔ IsUnimodular R v :=
  ⟨(by simpa using ·.units_smul u⁻¹), (·.units_smul u)⟩

/-- A vector is unimodular iff its coordinates in a basis satisfy a Bézout identity. -/
theorem Basis.isUnimodular_iff_exists_sum_repr_eq_one (b : Basis ι R M) :
    IsUnimodular R v ↔ ∃ c : ι → R, (b.repr v).sum (fun i a ↦ a * c i) = 1 := by
  simp [isUnimodular_iff, b.constr ℕ |>.surjective.exists, constr_apply]

end Semiring

section Ring

variable [Ring R] [AddCommGroup M] [Module R M] {v : M}

@[simp]
theorem isUnimodular_neg_iff : IsUnimodular R (-v) ↔ IsUnimodular R v :=
  isUnimodular_map_iff <| LinearEquiv.neg R

alias ⟨_, IsUnimodular.neg⟩ := isUnimodular_neg_iff

end Ring

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M] {b : Basis ι R M} {v : M}

variable (b v) in
/-- The coordinates of `v` in a basis `b` generate the ideal of values taken at `v` by the linear
functionals on `M`. In particular this ideal does not depend on `b`. -/
theorem Basis.span_repr_eq_range_applyₗ :
    Ideal.span (Set.range (b.repr v)) = LinearMap.range (LinearMap.applyₗ v) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨b.coord i, rfl⟩
  · rintro _ ⟨f, rfl⟩
    simp only [LinearMap.applyₗ_apply_apply, ← congr_arg f (b.linearCombination_repr v),
      Finsupp.linearCombination_apply, map_finsuppSum, map_smul, smul_eq_mul]
    exact Submodule.finsuppSum_mem R _ _ _ fun i _ ↦
      Ideal.mul_mem_right _ _ Ideal.mem_span_range_self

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

end CommSemiring

section CommRing

variable [CommRing R] [AddCommGroup M] [Module R M] {v : M}

/-- In a nonzero algebra that is free as a module, `1` is _unimodular_. -/
theorem Free.isUnimodular_one [Nontrivial A] [Ring A] [Algebra R A] [Free R A] :
    IsUnimodular R (1 : A) :=
  Basis.isUnimodular_iff_span_repr_eq_top.mpr (chooseBasis R A).span_repr_one_eq_top

/-- A unimodular vector of a rank-two module is the first vector of some basis. -/
theorem IsUnimodular.exists_basis_zero_eq (hv : IsUnimodular R v) (b : Basis (Fin 2) R M) :
    ∃ e : Basis (Fin 2) R M, e 0 = v := by
  rcases b.isUnimodular_iff_isCoprime.mp hv |>.exists_SL2_col 0 with ⟨g, hg⟩
  exact ⟨b.map <| g.val.toLinearEquiv b <| by simp, by simpa [b.ext_elem_iff] using hg⟩

end CommRing

end Module
