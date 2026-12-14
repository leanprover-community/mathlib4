/-
Copyright (c) 2025 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison, Sophie Morel
-/
module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Basis for `PiTensorProduct`

This file constructs a basis for a finite-indexed `PiTensorProduct` given bases on the component
spaces.

It also provides an instance showing that a finite-indexed `PiTensorProduct` of free modules is
free.

-/

@[expose] public section

section PiTensorProduct

attribute [local ext] PiTensorProduct.ext

open PiTensorProduct Module TensorProduct

variable {ι R : Type*} {M : ι → Type*} {κ : ι → Type*} [CommSemiring R] [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]

open scoped Classical in
/-- Let `ι` be a `Finite` type and `M` be a family of modules indexed by `ι`. If `b i : κ i → M i`
is a basis for every `i` in `ι`, then `fun (p : Π i, κ i) ↦ ⨂ₜ[R] i, b i (p i)` is a basis
of `⨂[R] i, M i`.
-/
noncomputable def Module.Basis.piTensorProduct [Finite ι] (b : Π i, Basis (κ i) R (M i)) :
    Basis (Π i, κ i) R (⨂[R] i, M i) :=
  haveI := Fintype.ofFinite ι
  Finsupp.basisSingleOne.map
    ((PiTensorProduct.congr (fun i ↦ (b i).repr)) ≪≫ₗ
      ofFinsuppEquiv ≪≫ₗ
      Finsupp.lcongr (Equiv.refl _) (constantBaseRingEquiv _ R).toLinearEquiv).symm

@[simp]
theorem Module.Basis.piTensorProduct_repr_tprod_apply [Fintype ι] (b : Π i, Basis (κ i) R (M i))
    (x : Π i, M i) (p : Π i, κ i) :
    (Basis.piTensorProduct b).repr (tprod R x) p = ∏ i : ι, (b i).repr (x i) (p i) := by
  rw [piTensorProduct, Subsingleton.elim (Fintype.ofFinite ι) ‹_›]
  simp

@[simp]
theorem Module.Basis.piTensorProduct_apply [Finite ι] (b : Π i, Basis (κ i) R (M i))
    (p : Π i, κ i) : Basis.piTensorProduct b p = ⨂ₜ[R] i, (b i) (p i) := by
  have := Fintype.ofFinite ι
  classical
  refine (Basis.piTensorProduct b).ext_elem (fun q ↦ ?_)
  simp [Finsupp.single_apply, Fintype.prod_ite_zero, ← funext_iff]

instance PiTensorProduct.instFree [Finite ι] [∀ i, Free R (M i)] : Free R (⨂[R] i, M i) :=
  Free.of_basis (Basis.piTensorProduct fun i ↦ Free.chooseBasis R (M i))

end PiTensorProduct

@[deprecated (since := "2026-12-14")] alias Basis.piTensorProduct := Module.Basis.piTensorProduct
@[deprecated (since := "2026-12-14")]
alias Basis.piTensorProduct_repr_tprod_apply := Module.Basis.piTensorProduct_repr_tprod_apply
@[deprecated (since := "2026-12-14")]
alias Basis.piTensorProduct_apply := Module.Basis.piTensorProduct_apply
