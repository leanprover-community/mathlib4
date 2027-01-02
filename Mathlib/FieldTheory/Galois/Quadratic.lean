/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.QuadraticAlgebra

/-!
# Galois theory of quadratic extensions

We define the conjugation of a quadratic extension of rings `A/R` by `x ↦ trace x - x`.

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

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {a b : R}

private theorem map_algebraMap_trace_sub (e : A ≃ₐ[R] QuadraticAlgebra R a b) (x : A) :
    e (algebraMap R A (trace R A x) - x) = star (e x) := by
  rw [map_sub, AlgEquiv.commutes, QuadraticAlgebra.star_eq, ← Algebra.trace_quadraticAlgebra_apply,
    Algebra.trace_eq_of_algEquiv]

variable [StrongRankCondition R] [IsQuadraticExtension R A]

private theorem trace_algebraMap_trace_sub (x : A) :
    trace R A (algebraMap R A (trace R A x) - x) = trace R A x := by
  simp [trace_algebraMap, finrank_eq_two, two_smul]

private theorem algebraMap_trace_mul_sub (x y : A) :
    algebraMap R A (trace R A (x * y)) - x * y =
      (algebraMap R A (trace R A x) - x) * (algebraMap R A (trace R A y) - y) := by
  obtain ⟨a, b, ⟨e⟩⟩ := exists_algEquiv_quadraticAlgebra (R := R) (A := A)
  exact e.injective (by rw [map_algebraMap_trace_sub, map_mul e, map_mul e,
    map_algebraMap_trace_sub, map_algebraMap_trace_sub, star_mul, mul_comm])

variable (R A) in
/-- The conjugation of a quadratic extension `A/R` defined by `x ↦ trace x - x`. -/
noncomputable def conj : A ≃ₐ[R] A where
  toFun x := algebraMap R A (trace R A x) - x
  invFun x := algebraMap R A (trace R A x) - x
  left_inv x := by simp [trace_algebraMap_trace_sub]
  right_inv x := by simp [trace_algebraMap_trace_sub]
  map_mul' := algebraMap_trace_mul_sub
  map_add' x y := by simp [add_sub_add_comm]
  map_smul' r x := by simp [smul_sub, ← Algebra.smul_def]

theorem conj_apply (x : A) : conj R A x = algebraMap R A (trace R A x) - x := by rfl

@[simp]
theorem map_conj {A' : Type*} [CommRing A'] [Algebra R A'] [IsQuadraticExtension R A']
    (e : A ≃ₐ[R] A') (x : A) :
    e (conj R A x) = conj R A' (e x) := by
  simp [conj_apply, trace_eq_of_algEquiv]

/-- The conjugation of a quadratic algebra is `star`. -/
@[simp]
theorem conj_quadraticAlgebra :
    conj R (QuadraticAlgebra R a b) = QuadraticAlgebra.starAlgEquiv :=
  AlgEquiv.ext fun x ↦ map_algebraMap_trace_sub .refl x

@[simp]
theorem conj_conj (x : A) : conj R A (conj R A x) = x := by
  simp [conj_apply, trace_algebraMap_trace_sub]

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

variable (A) in
theorem conj_eq_one_iff : conj R A = 1 ↔ trace R A = 0 := by
  obtain ⟨a, b, ⟨e⟩⟩ := exists_algEquiv_quadraticAlgebra (R := R) (A := A)
  simp_rw [AlgEquiv.ext_iff, AlgEquiv.one_apply, ← e.injective.eq_iff, map_conj,
    conj_quadraticAlgebra, QuadraticAlgebra.starAlgEquiv_apply, e.symm.surjective.forall,
    AlgEquiv.apply_symm_apply, ← funext_iff, ← Function.id_def, QuadraticAlgebra.star_eq_id_iff,
    ← QuadraticAlgebra.trace_eq_zero_iff (a := a)]
  simp [LinearMap.ext_iff, e.symm.surjective.forall, ← trace_eq_of_algEquiv e]

variable {R}

theorem conj_ne_one (h : trace R A ≠ 0) : conj R A ≠ 1 :=
  (conj_eq_one_iff R A).not.mpr h

theorem orderOf_conj (h : trace R A ≠ 0) : orderOf (conj R A) = 2 :=
  orderOf_eq_prime (by rw [pow_two, conj_mul_conj]) (conj_ne_one h)

theorem conj_eq_self_iff [IsDomain R] (h : trace R A ≠ 0) (x : A) :
    conj R A x = x ↔ x ∈ Set.range (algebraMap R A) := by
  obtain ⟨a, b, ⟨e⟩⟩ := exists_algEquiv_quadraticAlgebra (R := R) (A := A)
  have := QuadraticAlgebra.star_eq_self_iff (a := a) (b := b) (fun h' ↦ h <| by
    ext y
    simp [← trace_eq_of_algEquiv e, h']) (e x)
  simpa [← map_conj, ← conj_quadraticAlgebra, ← QuadraticAlgebra.starAlgEquiv_apply,
    ← e.commutes, -AlgEquiv.commutes] using this

theorem eq_or_eq_comp_conj {B : Type*} [CommRing B] [NoZeroDivisors B] [Algebra R B]
    (φ ψ : A →ₐ[R] B) :
    ψ = φ ∨ ψ = φ.comp (conj R A : A →ₐ[R] A) := by
  obtain ⟨a, b, ⟨e⟩⟩ := exists_algEquiv_quadraticAlgebra (R := R) (A := A)
  simpa [AlgHom.ext_iff, e.surjective.forall, ← map_conj, ← conj_quadraticAlgebra,
    ← QuadraticAlgebra.starAlgEquiv_apply] using
    QuadraticAlgebra.algHom_eq_or_eq_comp_star (φ.comp e.symm.toAlgHom) (ψ.comp e.symm.toAlgHom)

/-- If `star` fixes the image of `R` under `φ : A →+* B` but not `φ` itself, then `φ` turns the
conjugation of `A/R` into `star`. -/
theorem map_conj_eq_star {B : Type*} [CommRing B] [NoZeroDivisors B] [StarRing B] {φ : A →+* B}
    (h₁ : IsSelfAdjoint (φ.comp (algebraMap R A))) (h₂ : ¬ IsSelfAdjoint φ) (x : A) :
    φ (conj R A x) = star (φ x) := by
  let : Algebra R B := (φ.comp (algebraMap R A)).toAlgebra
  let ψ : A →ₐ[R] B := { φ with commutes' _ := rfl }
  let ψ' : A →ₐ[R] B := { star φ with commutes' x := RingHom.congr_fun h₁ x }
  obtain h | h := eq_or_eq_comp_conj ψ ψ'
  · exact (h₂ <| RingHom.ext <| AlgHom.congr_fun h).elim
  · exact (AlgHom.congr_fun h x).symm

/-- If `A` is a domain, then an automorphism of `A/R` is either the identity or the
conjugation. -/
theorem eq_one_or_eq_conj [IsDomain A] (σ : A ≃ₐ[R] A) : σ = 1 ∨ σ = conj R A := by
  simpa [AlgHom.ext_iff, AlgEquiv.ext_iff] using
    eq_or_eq_comp_conj (AlgHom.id R A) (σ : A →ₐ[R] A)

theorem eq_conj_of_ne_one [IsDomain A] {σ : A ≃ₐ[R] A} (hσ : σ ≠ 1) : σ = conj R A :=
  (eq_one_or_eq_conj σ).resolve_left hσ

variable (R A) in
/-- If `A` is a domain, then the automorphism group of `A/R` is generated by the conjugation. -/
theorem zpowers_conj_eq_top [IsDomain A] : Subgroup.zpowers (conj R A) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun σ ↦ ?_
  obtain rfl | rfl := eq_one_or_eq_conj σ <;> simp

theorem card_aut_eq_two [IsDomain A] (h : trace R A ≠ 0) : Nat.card (A ≃ₐ[R] A) = 2 := by
  rw [← orderOf_conj h, ← Nat.card_zpowers, zpowers_conj_eq_top, Subgroup.card_top]

end CommRing

instance (F K : Type*) [Field F] [Field K] [Algebra F K] [IsQuadraticExtension F K]
    [Algebra.IsSeparable F K] : Nontrivial Gal(K/F) :=
  ⟨conj F K, 1, conj_ne_one (trace_ne_zero F K)⟩

end Algebra.IsQuadraticExtension
