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

When `K/F` is a separable quadratic extension of fields, it is the only nontrivial element
of the Galois group of `K/F`.

## Main definitions and results

* `Algebra.IsQuadraticExtension.conj`: the conjugation of a quadratic extension of rings `A/R`.
* `Algebra.IsQuadraticExtension.eq_one_or_eq_conj`: an automorphism of `K/F` is either `1` or
  the conjugation.
* `Algebra.IsQuadraticExtension.eq_or_eq_comp_conj`: if `φ` is an embedding of `K` into a
  field `L`, then the embeddings of `K` into `L` are `φ` and `φ ∘ conj F K`.
* `Algebra.IsQuadraticExtension.map_conj_eq_star`: if `φ` is an embedding of `K` into a field
  with a star such that `star` fixes the image of `F` but not `φ` itself, then `φ` turns the
  conjugation of `K/F` into `star`.
-/

public section

open Module

namespace Algebra.IsQuadraticExtension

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
@[expose] noncomputable def conj : A ≃ₐ[R] A where
  toFun x := algebraMap R A (trace R A x) - x
  invFun x := algebraMap R A (trace R A x) - x
  left_inv x := by simp
  right_inv x := by simp
  map_mul' := algebraMap_trace_mul_sub
  map_add' x y := by simp [add_sub_add_comm]
  map_smul' r x := by
    rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def r x, Algebra.smul_def, mul_sub]

theorem conj_apply (x : A) : conj R A x = algebraMap R A (trace R A x) - x := rfl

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

end Algebra.IsQuadraticExtension

namespace Algebra.IsQuadraticExtension

variable (F K : Type*) [Field F] [Field K] [Algebra F K] [IsQuadraticExtension F K]
  [Algebra.IsSeparable F K]

/-- The Galois group of a separable quadratic extension has order `2`. -/
theorem card_aut_eq_two : Nat.card Gal(K/F) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, IsQuadraticExtension.finrank_eq_two]

instance : Nontrivial Gal(K/F) :=
  (Finite.one_lt_card_iff_nontrivial (α := Gal(K/F))).mp <| card_aut_eq_two F K ▸ one_lt_two

variable {F K}

/-- The conjugation is the only nontrivial automorphism of `K/F`. -/
theorem eq_conj_of_ne_one {σ : Gal(K/F)} (hσ : σ ≠ 1) : σ = conj F K := by
  ext
  rw [conj_apply, trace_eq_sum_automorphisms, Fintype.sum_eq_add 1 σ hσ.symm, AlgEquiv.one_apply,
    add_sub_cancel_left]
  intro τ ⟨hτ₁, hτ₂⟩
  exact (hτ₂ <| ((Nat.card_eq_two_iff' 1).mp (card_aut_eq_two F K)).unique hτ₁ hσ).elim

variable (F K) in
theorem conj_ne_one : conj F K ≠ 1 := by
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(K/F))
  exact (eq_conj_of_ne_one hσ) ▸ hσ

/-- An automorphism of `K/F` is either the identity or the conjugation. -/
theorem eq_one_or_eq_conj (σ : Gal(K/F)) : σ = 1 ∨ σ = conj F K :=
  or_iff_not_imp_left.mpr fun h ↦ eq_conj_of_ne_one h

variable (F K) in
theorem orderOf_conj : orderOf (conj F K) = 2 :=
  orderOf_eq_prime (by rw [pow_two, conj_mul_conj]) (conj_ne_one F K)

variable (F K) in
/-- The Galois group of `K/F` is generated by the conjugation. -/
theorem zpowers_conj_eq_top : Subgroup.zpowers (conj F K) = ⊤ :=
  Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, orderOf_conj, card_aut_eq_two])

/-- An element of `K` is fixed by the conjugation if and only if it lies in `F`. -/
theorem conj_eq_self_iff (x : K) : conj F K x = x ↔ x ∈ Set.range (algebraMap F K) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  refine ⟨fun hσ σ ↦ ?_, fun h ↦ h (conj F K)⟩
  obtain h | h := eq_one_or_eq_conj σ <;> simp [h, hσ]

/-- Composing an embedding with the conjugation gives a different embedding. -/
theorem comp_conj_ne_self {S : Type*} [Semiring S] [Nontrivial S] [Algebra F S]
    (φ : K →ₐ[F] S) : φ.comp (conj F K : K →ₐ[F] K) ≠ φ :=
  fun h ↦ conj_ne_one F K <| AlgEquiv.ext fun x ↦ φ.injective (AlgHom.congr_fun h x)

section embedding

variable {L : Type*} [Field L] [Algebra F L]

/-- If there is an embedding of `K` into `L`, then there are exactly two. -/
theorem card_algHom_eq_two (φ : K →ₐ[F] L) : Nat.card (K →ₐ[F] L) = 2 :=
  IsQuadraticExtension.finrank_eq_two F K ▸ IsGalois.card_algHom_eq_finrank φ

/-- Given an embedding `φ` of `K` into `L`, the only other one is `φ ∘ conj F K`. -/
theorem eq_or_eq_comp_conj (φ ψ : K →ₐ[F] L) : ψ = φ ∨ ψ = φ.comp (conj F K : K →ₐ[F] K) :=
  or_iff_not_imp_left.mpr fun h ↦
    (Nat.card_eq_two_iff' φ |>.mp (card_algHom_eq_two φ)).unique h (comp_conj_ne_self φ)

end embedding

section star

variable {L : Type*} [Field L] [StarRing L]

/-- Let `φ` be an embedding of `K` into a field `L` with a star. If the image by `φ` of `F` is
fixed by `star`, but not `φ` itself, then `φ` turns the conjugation of `K/F` into `star`. -/
theorem map_conj_eq_star {φ : K →+* L} (h₁ : ∀ x : F, IsSelfAdjoint (φ (algebraMap F K x)))
    (h₂ : ¬ IsSelfAdjoint φ) (x : K) :
    φ (conj F K x) = star (φ x) := by
  let : Algebra F L := (φ.comp (algebraMap F K)).toAlgebra
  let ψ : K →ₐ[F] L := { φ with commutes' _ := rfl }
  let ψ' : K →ₐ[F] L := { star φ with commutes' x := (h₁ x).star_eq }
  obtain h | h := eq_or_eq_comp_conj ψ ψ'
  · exact (h₂ <| RingHom.ext <| AlgHom.congr_fun h).elim
  · exact (AlgHom.congr_fun h x).symm

end star

end Algebra.IsQuadraticExtension
