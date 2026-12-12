/-
Copyright (c) 2022 Antoine Labelle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Labelle
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Characters of representations

This file introduces characters of representation and proves basic lemmas about how characters
behave under various operations on representations.

A key result is the orthogonality of characters for irreducible representations of finite group
over an algebraically closed field whose characteristic doesn't divide the order of the group. It
is the theorem `char_orthonormal`

## Implementation notes

Irreducible representations are implemented categorically, using the `CategoryTheory.Simple` class
defined in `Mathlib/CategoryTheory/Simple.lean`

## TODO

* Once we have the monoidal closed structure on `FDRep k G` and a better API for the rigid
  structure, `char_dual` and `char_linHom` should probably be stated
  in terms of `Vᘁ` and `ihom V W`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory LinearMap CategoryTheory.MonoidalCategory Representation Module

variable {k : Type u} [Field k]

namespace Representation

section Monoid

variable {G k V W : Type*} [Monoid G] [CommRing k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W)
  [Free k ρ.asModule] [Free k σ.asModule]
  [Module.Finite k ρ.asModule] [Module.Finite k σ.asModule]

/-- The character of a representation `ρ : Representation k G V` is the function associating to
`g : G` the trace of the linear map `ρ g`. -/
def character (g : G) :=
  LinearMap.trace k V (ρ g)

omit [Free k ρ.asModule] [Module.Finite k ρ.asModule] in
theorem char_mul_comm (g : G) (h : G) :
    ρ.character (h * g) = ρ.character (g * h) := by simp only [trace_mul_comm, character, map_mul]

@[simp]
theorem char_one : ρ.character 1 = Module.finrank k V := by
  have := Module.Finite.equiv ρ.asModuleEquiv
  have := Module.Free.of_equiv ρ.asModuleEquiv
  simp only [character, map_one, trace_one]

/-- The character is multiplicative under the tensor product. -/
@[simp]
theorem char_tensor : (tprod ρ σ).character = ρ.character * σ.character := by
  have := Module.Finite.equiv ρ.asModuleEquiv
  have := Module.Free.of_equiv ρ.asModuleEquiv
  have := Module.Finite.equiv σ.asModuleEquiv
  have := Module.Free.of_equiv σ.asModuleEquiv
  ext g; convert! trace_tensorProduct' (ρ g) (σ g)

omit [Free k ρ.asModule] [Module.Finite k ρ.asModule]
  [Free k σ.asModule] [Module.Finite k σ.asModule] in
variable {ρ σ} in
/-- The character of isomorphic representations is the same. -/
theorem char_iso (φ : Equiv ρ σ) : ρ.character = σ.character := by
  ext g
  simp [character, ← φ.conj_apply_self]

end Monoid

section Group

variable {G k V W : Type*} [Group G] [AddCommGroup V] [AddCommGroup W]

section CommRing

variable [CommRing k] [Module k V] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W)
  [Free k ρ.asModule] [Module.Finite k ρ.asModule] [Module.Finite k σ.asModule] [Free k σ.asModule]

omit [Free k ρ.asModule] [Module.Finite k ρ.asModule] in
/-- The character of a representation is constant on conjugacy classes. -/
@[simp]
theorem char_conj (g : G) (h : G) : ρ.character (h * g * h⁻¹) = ρ.character g := by
  rw [char_mul_comm, inv_mul_cancel_left]

@[simp]
theorem char_dual (g : G) : ρ.dual.character g = ρ.character g⁻¹ :=
  have := Module.Finite.equiv ρ.asModuleEquiv
  have := Module.Free.of_equiv ρ.asModuleEquiv
  trace_transpose' (ρ g⁻¹)

@[simp]
theorem char_linHom (g : G) :
    (linHom ρ σ).character g = ρ.character g⁻¹ * σ.character g := by
  have := Module.Finite.equiv ρ.asModuleEquiv
  have := Module.Free.of_equiv ρ.asModuleEquiv
  rw [← char_iso (Equiv.dualTensorHom ρ σ), char_tensor, Pi.mul_apply, char_dual]

end CommRing

variable [Field k] [Module k V] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W)
  [FiniteDimensional k ρ.asModule] [FiniteDimensional k σ.asModule]

theorem isIntegral_character [Finite G] (g : G) : IsIntegral ℤ (ρ.character g) := by
  have := ρ.asModuleEquiv.finiteDimensional
  rw [← isIntegral_algebraMap_iff (B := AlgebraicClosure k), character, ← trace_baseChange,
    End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine IsIntegral.multiset_sum fun x hx ↦ ?_
  obtain ⟨v, hv⟩ := End.hasEigenvalue_iff_isRoot_charpoly .. |>.2
    (Polynomial.isRoot_of_mem_roots hx) |>.exists_hasEigenvector
  have hxn : x ^ orderOf g = 1 := smul_left_injective (R := AlgebraicClosure k) hv.2 <| by
    simp [← hv.pow_apply, ← baseChange_pow, ← map_pow]
  exact IsIntegral.of_pow (orderOf_pos g) (hxn ▸ isIntegral_one)

variable [Fintype G] [Invertible (Nat.card G : k)]

theorem card_inv_mul_sum_char_eq_finrank :
    (Nat.card G : k)⁻¹ * ∑ g : G, ρ.character g = finrank k (invariants ρ) := by
  have := ρ.asModuleEquiv.finiteDimensional
  have : Invertible (Fintype.card G : k) := by rwa [Fintype.card_eq_nat_card]
  rw [← (isProj_averageMap ρ).trace]
  simp [character, GroupAlgebra.average, _root_.map_sum]

/--
If `V` and `W` are finite-dimensional representations of a finite group, then the
scalar product of their characters is equal to the dimension of the space of
equivariant maps from `V` to `W`.
-/
theorem card_inv_mul_sum_char_mul_char_eq_finrank :
    (Nat.card G : k)⁻¹ * ∑ g : G, σ.character g * ρ.character g⁻¹ =
      finrank k (IntertwiningMap ρ σ) := by
  have := ρ.asModuleEquiv.finiteDimensional
  have := σ.asModuleEquiv.finiteDimensional
  simp_rw [mul_comm, ← char_linHom, card_inv_mul_sum_char_eq_finrank,
    (invariantsEquivIntertwiningMap ρ σ).finrank_eq]

end Group

section Orthogonality

variable {G k V W : Type*} [Group G] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W)

variable [Fintype G] [Invertible (Nat.card G : k)] [IsAlgClosed k]

open scoped Classical in
/-- Orthogonality of characters for irreducible representations of finite group over an
algebraically closed field whose characteristic doesn't divide the order of the group. -/
theorem char_orthonormal [IsIrreducible ρ] [IsIrreducible σ] :
    (Nat.card G : k)⁻¹ * ∑ g : G, ρ.character g * σ.character g⁻¹ =
      if Nonempty (Equiv σ ρ) then ↑1 else ↑0 := by
  have := ρ.asModuleEquiv.finiteDimensional
  have := σ.asModuleEquiv.finiteDimensional
  cases isEmpty_or_nonempty (Equiv σ ρ)
  · rw [card_inv_mul_sum_char_mul_char_eq_finrank]
    simpa [finrank_eq_zero_of_subsingleton]
  · obtain φ : σ.Equiv ρ := Classical.choice inferInstance
    rw [char_iso φ, card_inv_mul_sum_char_mul_char_eq_finrank]
    simp

end Orthogonality

end Representation

namespace FDRep

section Monoid

variable {G : Type v} [Monoid G]

/-- The character of a representation `V : FDRep k G` is the function associating to `g : G` the
trace of the linear map `V.ρ g`. -/
def character (V : FDRep k G) (g : G) :=
  LinearMap.trace k V (V.ρ g)

theorem char_mul_comm (V : FDRep k G) (g : G) (h : G) :
    V.character (h * g) = V.character (g * h) := by simp only [trace_mul_comm, character, map_mul]

@[simp]
theorem char_one (V : FDRep k G) : V.character 1 = Module.finrank k V := by
  simp only [character, map_one, trace_one]

/-- The character is multiplicative under the tensor product. -/
@[simp]
theorem char_tensor (V W : FDRep k G) : (V ⊗ W).character = V.character * W.character := by
  ext g; convert! trace_tensorProduct' (V.ρ g) (W.ρ g)

/-- The character of isomorphic representations is the same. -/
theorem char_iso {V W : FDRep k G} (i : V ≅ W) : V.character = W.character := by
  ext g
  simp only [character, FDRep.Iso.conj_ρ i]
  exact (trace_conj' (V.ρ g) _).symm

end Monoid

section Group

variable {G : Type v} [Group G]

/-- The character of a representation is constant on conjugacy classes. -/
@[simp]
theorem char_conj (V : FDRep k G) (g : G) (h : G) : V.character (h * g * h⁻¹) = V.character g := by
  rw [char_mul_comm, inv_mul_cancel_left]

@[simp]
theorem char_dual (V : FDRep k G) (g : G) : (of (dual V.ρ)).character g = V.character g⁻¹ :=
  trace_transpose' (V.ρ g⁻¹)

@[simp]
theorem char_linHom (V W : FDRep k G) (g : G) :
    (of (linHom V.ρ W.ρ)).character g = V.character g⁻¹ * W.character g := by
  rw [← char_iso (dualTensorIsoLinHom _ _), char_tensor, Pi.mul_apply, char_dual]

theorem isIntegral_character [Finite G] (V : FDRep k G) (g : G) : IsIntegral ℤ (V.character g) := by
  rw [character, ← Representation.character]; exact Representation.isIntegral_character ..

variable [Fintype G] [Invertible (Nat.card G : k)]

theorem average_char_eq_finrank_invariants (V : FDRep k G) :
    (Nat.card G : k)⁻¹ * ∑ g : G, V.character g = finrank k (invariants V.ρ) := by
  have : Invertible (Fintype.card G : k) := by
    rwa [Fintype.card_eq_nat_card]
  rw [← (isProj_averageMap V.ρ).trace]
  simp [character, GroupAlgebra.average, _root_.map_sum]

/--
If `V` and `W` are finite-dimensional representations of a finite group, then the
scalar product of their characters is equal to the dimension of the space of
equivariant maps from `V` to `W`.
-/
theorem scalar_product_char_eq_finrank_equivariant (V W : FDRep k G) :
    (Nat.card G : k)⁻¹ * ∑ g : G, W.character g * V.character g⁻¹ =
    Module.finrank k (V ⟶ W) := by
  conv_lhs => enter [2, 2, _]; rw [mul_comm, ← FDRep.char_linHom]
  -- The scalar product is the character of `Hom(V, W).`
  rw [FDRep.average_char_eq_finrank_invariants, ← LinearEquiv.finrank_eq
    (Representation.linHom.invariantsEquivFDRepHom V W), of_ρ']
  -- The average over the group of the character of a representation equals the dimension of the
  -- space of invariants, and the space of invariants of `Hom(V, W)` is the subspace of
  -- `G`-equivariant linear maps, `Hom_G(V, W)`.

end Group

section Orthogonality

variable {G : Type v} [Group G] [IsAlgClosed k]

variable [Fintype G] [Invertible (Nat.card G : k)]

open scoped Classical in
/-- Orthogonality of characters for irreducible representations of finite group over an
algebraically closed field whose characteristic doesn't divide the order of the group. -/
theorem char_orthonormal (V W : FDRep k G) [Simple V] [Simple W] :
    (Nat.card G : k)⁻¹ * ∑ g : G, V.character g * W.character g⁻¹ =
      if Nonempty (V ≅ W) then ↑1 else ↑0 := by
  rw [scalar_product_char_eq_finrank_equivariant]
  -- The scalar product of the characters is equal to the dimension of the space of
  -- equivariant maps `W ⟶ V`.
  rw_mod_cast [finrank_hom_simple_simple W V, Iso.nonempty_iso_symm]
  -- By Schur's Lemma, the dimension of `Hom_G(W, V)` is `1` if `V ≅ W` and `0` otherwise.

end Orthogonality

end FDRep
