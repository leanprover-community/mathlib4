/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.QuadraticAlgebra

/-!
# Galois theory of quadratic extensions

We define the conjugation of a quadratic extension of rings `A/R` by `x ↦ trace x - x`.

If `A` is a domain, then every automorphism of `A/R` is either the identity or the conjugation.
If `K/F` is a separable quadratic extension of fields, then the conjugation is the only
nontrivial element of the Galois group of `K/F`.

## Main definitions and results

* `Algebra.IsQuadraticExtension.conj`: the conjugation of a quadratic extension of rings `A/R`.
* `Algebra.IsQuadraticExtension.eq_or_eq_comp_conj`: if `φ` is an `R`-algebra homomorphism from
  `A` to a domain `B`, then every `R`-algebra homomorphism from `A` to `B` is either `φ` or
  `φ ∘ conj R A`.
* `Algebra.IsQuadraticExtension.eq_one_or_eq_conj`: if `A` is a domain, then an automorphism
  of `A/R` is either `1` or the conjugation.
* `Algebra.IsQuadraticExtension.map_conj_eq_star`: if `φ` is a ring homomorphism from `A` to a
  domain with a star such that `star` fixes the image of `R` but not `φ` itself, then `φ` turns
  the conjugation of `A/R` into `star`.
-/

public section

namespace Algebra.IsQuadraticExtension

section CommRing

open QuadraticAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {a b : R}

/-- The map `x ↦ trace x - x` corresponds to `star` under an isomorphism with a quadratic
algebra. -/
theorem map_algebraMap_trace_sub (e : A ≃ₐ[R] QuadraticAlgebra R a b) (x : A) :
    e (algebraMap R A (trace R A x) - x) = star (e x) := by
  rw [map_sub, AlgEquiv.commutes, star_eq, ← Algebra.trace_quadraticAlgebra_apply,
    Algebra.trace_eq_of_algEquiv]

variable [StrongRankCondition R] [IsQuadraticExtension R A]

/-- The map `x ↦ trace x - x` preserves the trace. -/
@[simp]
theorem trace_algebraMap_trace_sub (x : A) :
    trace R A (algebraMap R A (trace R A x) - x) = trace R A x := by
  simp [trace_algebraMap, finrank_eq_two, two_smul]

theorem algebraMap_trace_mul_sub (x y : A) :
    algebraMap R A (trace R A (x * y)) - x * y =
      (algebraMap R A (trace R A x) - x) * (algebraMap R A (trace R A y) - y) := by
  obtain ⟨a, b, ⟨e⟩⟩ := exists_algEquiv_quadraticAlgebra (R := R) (A := A)
  exact e.injective (by rw [map_algebraMap_trace_sub, _root_.map_mul e, _root_.map_mul e,
    map_algebraMap_trace_sub, map_algebraMap_trace_sub, star_mul, mul_comm])

variable (R A) in
/-- The conjugation of a quadratic extension `A/R` defined by `x ↦ trace x - x`. -/
noncomputable def conj : A ≃ₐ[R] A where
  toFun x := algebraMap R A (trace R A x) - x
  invFun x := algebraMap R A (trace R A x) - x
  left_inv x := by simp
  right_inv x := by simp
  map_mul' := algebraMap_trace_mul_sub
  map_add' x y := by simp [add_sub_add_comm]
  map_smul' r x := by simp [smul_sub, ← Algebra.smul_def]

theorem conj_apply (x : A) : conj R A x = algebraMap R A (trace R A x) - x := by rfl

/-- The conjugation of `A` corresponds to `star` under an isomorphism with a quadratic algebra. -/
@[simp]
theorem map_conj (e : A ≃ₐ[R] QuadraticAlgebra R a b) (x : A) :
    e (conj R A x) = star (e x) :=
  map_algebraMap_trace_sub e x

@[simp]
theorem conj_conj (x : A) : conj R A (conj R A x) = x := by
  simp [conj_apply]

variable (R A)

theorem conj_involutive : Function.Involutive (conj R A) :=
  conj_conj

@[simp]
theorem conj_mul_conj : conj R A * conj R A = 1 :=
  AlgEquiv.ext conj_conj

@[simp]
theorem conj_symm : (conj R A).symm = conj R A :=
  AlgEquiv.ext fun _ ↦ rfl

variable {R A}

@[simp]
theorem trace_conj (x : A) : trace R A (conj R A x) = trace R A x :=
  trace_eq_of_algEquiv (conj R A) x

@[simp]
theorem norm_conj (x : A) : norm R (conj R A x) = norm R x :=
  norm_eq_of_algEquiv (conj R A) x

variable (R)

/-- The sum of an element and its conjugate is its trace. -/
theorem add_conj (x : A) : x + conj R A x = algebraMap R A (trace R A x) :=
  add_sub_cancel x _

/-- The product of an element and its conjugate is its norm. -/
theorem mul_conj (x : A) : x * conj R A x = algebraMap R A (norm R x) := by
  rw [conj_apply, mul_sub, ← sq, sq_eq_trace_smul_sub_norm R, Algebra.smul_def, mul_comm]
  ring

variable {R}

/-- Let `φ : A →ₐ[R] B` be an `R`-algebra homomorphism with `B` a domain. Then every
`R`-algebra homomorphism `ψ : A →ₐ[R] B` is either `φ` or `φ ∘ conj R A`. -/
theorem eq_or_eq_comp_conj {B : Type*} [CommRing B] [IsDomain B] [Algebra R B] (φ ψ : A →ₐ[R] B) :
    ψ = φ ∨ ψ = φ.comp (conj R A : A →ₐ[R] A) := by
  suffices h_main : ∀ x, ψ x = φ x ∨ ψ x = φ (conj R A x) by
    obtain h | h : ⊤ ≤ AlgHom.equalizer ψ φ ∨ ⊤ ≤ AlgHom.equalizer ψ (φ.comp (conj R A)) :=
      AddSubgroupClass.subset_union.mp fun x _ ↦ by simpa using h_main x
    · exact Or.inl <| AlgHom.ext fun _ ↦ h mem_top
    · exact Or.inr <| AlgHom.ext fun _ ↦ h mem_top
  intro x
  have hφ := congr_arg φ <| sq_eq_trace_smul_sub_norm R x
  have hψ := congr_arg ψ <| sq_eq_trace_smul_sub_norm R x
  simp only [map_pow, map_sub, Algebra.smul_def, map_mul, AlgHom.commutes] at hφ hψ
  rw [conj_apply, map_sub, AlgHom.commutes, ← sub_eq_zero, ← sub_eq_zero (a := ψ x), ← mul_eq_zero]
  linear_combination hψ - hφ

/-- Let `φ` be a ring homomorphism from `A` to a domain `B` with a star. If the image by `φ`
of `R` is fixed by `star`, but not `φ` itself, then `φ` turns the conjugation of `A/R` into
`star`. -/
theorem map_conj_eq_star {B : Type*} [CommRing B] [IsDomain B] [StarRing B] {φ : A →+* B}
    (h₁ : ∀ x : R, IsSelfAdjoint (φ (algebraMap R A x))) (h₂ : ¬ IsSelfAdjoint φ) (x : A) :
    φ (conj R A x) = star (φ x) := by
  let : Algebra R B := (φ.comp (algebraMap R A)).toAlgebra
  let ψ : A →ₐ[R] B := { φ with commutes' _ := rfl }
  let ψ' : A →ₐ[R] B := { star φ with commutes' x := (h₁ x).star_eq }
  obtain h | h := eq_or_eq_comp_conj ψ ψ'
  · exact (h₂ <| RingHom.ext <| AlgHom.congr_fun h).elim
  · exact (AlgHom.congr_fun h x).symm

/-- If `A` is a domain, then every nontrivial automorphism of `A/R` is the conjugation. -/
theorem eq_conj_of_ne_one [IsDomain A] {σ : Gal(A/R)} (hσ : σ ≠ 1) : σ = conj R A := by
  ext x
  refine AlgHom.congr_fun ((eq_or_eq_comp_conj (AlgHom.id R A) σ.toAlgHom).resolve_left ?_) x
  rwa [← ne_eq, ← AlgEquiv.refl_toAlgHom, AlgEquiv.coe_toAlgHom_injective.ne_iff]

/-- If `A` is a domain, then an automorphism of `A/R` is either the identity or the
conjugation. -/
theorem eq_one_or_eq_conj [IsDomain A] (σ : Gal(A/R)) : σ = 1 ∨ σ = conj R A :=
  or_iff_not_imp_left.mpr fun h ↦ eq_conj_of_ne_one h

variable (R A) in
/-- If `A` is a domain, then the Galois group of `A/R` is generated by the conjugation. -/
theorem zpowers_conj_eq_top [IsDomain A] : Subgroup.zpowers (conj R A) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun σ ↦ ?_
  obtain rfl | rfl := eq_one_or_eq_conj σ <;> simp

end CommRing

section Field

variable (F K : Type*) [Field F] [Field K] [Algebra F K] [IsQuadraticExtension F K]
  [Algebra.IsSeparable F K]

/-- The Galois group of a separable quadratic extension has order `2`. -/
theorem card_aut_eq_two : Nat.card Gal(K/F) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, IsQuadraticExtension.finrank_eq_two]

instance : Nontrivial Gal(K/F) :=
  (Finite.one_lt_card_iff_nontrivial (α := Gal(K/F))).mp <| card_aut_eq_two F K ▸ one_lt_two

theorem conj_ne_one : conj F K ≠ 1 := by
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(K/F))
  exact (eq_conj_of_ne_one hσ) ▸ hσ

theorem orderOf_conj : orderOf (conj F K) = 2 :=
  orderOf_eq_prime (by rw [pow_two, conj_mul_conj]) (conj_ne_one F K)

/-- An element of `K` is fixed by the conjugation if and only if it lies in `F`. -/
theorem conj_eq_self_iff (x : K) : conj F K x = x ↔ x ∈ Set.range (algebraMap F K) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  refine ⟨fun hσ σ ↦ ?_, fun h ↦ h (conj F K)⟩
  obtain h | h := eq_one_or_eq_conj σ <;> simp [h, hσ]

end Field

end Algebra.IsQuadraticExtension
