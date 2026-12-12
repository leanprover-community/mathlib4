/-
Copyright (c) 2025 FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FLT Project
-/
module

public import Mathlib.RepresentationTheory.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Subrepresentations

This file defines subrepresentations of a monoid representation.
-/

@[expose] public section

open scoped Pointwise
open scoped MonoidAlgebra

variable {A G W M : Type*}

variable [Semiring A] [Monoid G] [AddCommMonoid W] [Module A W]
  (ρ : Representation A G W) [AddCommMonoid M] [Module A[G] M] in
/-- A subrepresentation of `G` of the `A`-module `W` is a submodule of `W`
which is stable under the `G`-action.
-/
@[ext]
structure Subrepresentation where
  /-- A subrepresentation is a submodule. -/
  toSubmodule : Submodule A W
  apply_mem_toSubmodule (g : G) ⦃v : W⦄ : v ∈ toSubmodule → ρ g v ∈ toSubmodule

namespace Subrepresentation

section non_comm

variable [Semiring A] [Monoid G] [AddCommMonoid W] [Module A W] {ρ : Representation A G W}
  [AddCommMonoid M] [Module A[G] M]

lemma toSubmodule_injective :
    Function.Injective (toSubmodule : Subrepresentation ρ → Submodule A W) := by
  rintro ⟨_, _⟩
  congr!

@[simp]
lemma toSubmodule_inj {ρ₁ ρ₂ : Subrepresentation ρ} :
    ρ₁.toSubmodule = ρ₂.toSubmodule ↔ ρ₁ = ρ₂ :=
  toSubmodule_injective.eq_iff

instance : SetLike (Subrepresentation ρ) W where
  coe ρ' := ρ'.toSubmodule
  coe_injective := SetLike.coe_injective.comp toSubmodule_injective

instance : PartialOrder (Subrepresentation ρ) := .ofSetLike (Subrepresentation ρ)

/-- A subrepresentation is a representation. -/
def toRepresentation (ρ' : Subrepresentation ρ) : Representation A G ρ'.toSubmodule where
  toFun g := (ρ g).restrict (ρ'.apply_mem_toSubmodule g)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

@[simp]
lemma toRepresentation_apply_mk {ρ' : Subrepresentation ρ} {g : G} {v w : W} {hv : v ∈ ρ'}
    {hw : w ∈ ρ'} :
    ρ'.toRepresentation g ⟨v, hv⟩ = ⟨w, hw⟩ ↔ ρ g v = w := by
  rw [Subtype.ext_iff]; rfl

lemma toRepresentation_apply_coe {ρ' : Subrepresentation ρ} {g : G} {v w : ρ'.toSubmodule} :
    ρ'.toRepresentation g v = w ↔ ρ g v.val = w.val := by
  rw [Subtype.ext_iff]; rfl

instance : Max (Subrepresentation ρ) where
  max ρ₁ ρ₂ := .mk (ρ₁.toSubmodule ⊔ ρ₂.toSubmodule) <| by
      simp only [Submodule.forall_mem_sup, map_add]
      intro g x₁ hx₁ x₂ hx₂
      exact Submodule.mem_sup.mpr
        ⟨ρ g x₁, ρ₁.apply_mem_toSubmodule g hx₁, ρ g x₂, ρ₂.apply_mem_toSubmodule g hx₂, rfl⟩

instance : Min (Subrepresentation ρ) where
  min ρ₁ ρ₂ := .mk (ρ₁.toSubmodule ⊓ ρ₂.toSubmodule) <| by
      simp only [Submodule.mem_inf, and_imp]
      rintro g x hx₁ hx₂
      exact ⟨ρ₁.apply_mem_toSubmodule g hx₁, ρ₂.apply_mem_toSubmodule g hx₂⟩

@[simp, norm_cast]
lemma coe_sup (ρ₁ ρ₂ : Subrepresentation ρ) : ↑(ρ₁ ⊔ ρ₂) = (ρ₁ : Set W) + (ρ₂ : Set W) :=
  Submodule.coe_sup ρ₁.toSubmodule ρ₂.toSubmodule

@[simp, norm_cast]
lemma coe_inf (ρ₁ ρ₂ : Subrepresentation ρ) : ↑(ρ₁ ⊓ ρ₂) = (ρ₁ ∩ ρ₂ : Set W) := rfl

@[simp]
lemma toSubmodule_sup (ρ₁ ρ₂ : Subrepresentation ρ) :
  (ρ₁ ⊔ ρ₂).toSubmodule = ρ₁.toSubmodule ⊔ ρ₂.toSubmodule := rfl

@[simp]
lemma toSubmodule_inf (ρ₁ ρ₂ : Subrepresentation ρ) :
  (ρ₁ ⊓ ρ₂).toSubmodule = ρ₁.toSubmodule ⊓ ρ₂.toSubmodule := rfl

instance : Lattice (Subrepresentation ρ) :=
  toSubmodule_injective.lattice _ .rfl .rfl toSubmodule_sup toSubmodule_inf

instance : BoundedOrder (Subrepresentation ρ) where
  top := ⟨⊤, by simp⟩
  le_top _ := le_top (α := Submodule A W)
  bot := ⟨⊥, by simp⟩
  bot_le _ := bot_le (α := Submodule A W)

end non_comm

section quotient

variable {A G W : Type*} [Ring A] [Monoid G] [AddCommGroup W] [Module A W]

/-- The quotient representation associated to a subrepresentation. -/
def quotient {ρ : Representation A G W} (ρ' : Subrepresentation ρ) :
    Representation A G (W ⧸ ρ'.toSubmodule) :=
  ρ.quotient ρ'.toSubmodule (fun g _ hw => ρ'.apply_mem_toSubmodule g hw)

lemma quotient_apply_mk {ρ : Representation A G W} (ρ' : Subrepresentation ρ)
    (g : G) (w : W) :
    ρ'.quotient g ⟦w⟧ = ⟦ρ g w⟧ := by
  rfl

end quotient

variable [CommSemiring A] [Monoid G] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W} [AddCommMonoid M] [Module A[G] M]

/-- A subrepresentation of `ρ` can be thought of as an `A[G]` submodule of `ρ.asModule`.
-/
def asSubmodule (σ : Subrepresentation ρ) : Submodule A[G] ρ.asModule where
  carrier := σ.toSubmodule.comap ρ.asModuleEquiv.toLinearMap
  __ := σ.toSubmodule.comap ρ.asModuleEquiv.toLinearMap
  smul_mem' c v hv := by
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp [zero_smul]
    | add x y hx hy => rw [add_smul]; exact σ.toSubmodule.add_mem' hx hy
    | single g a =>
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        Representation.asModuleEquiv_apply_single_smul]
      exact σ.toSubmodule.smul_mem' a (σ.apply_mem_toSubmodule g hv)

@[simp]
lemma mem_asSubmodule_iff {σ : Subrepresentation ρ} {v : W} : v ∈ asSubmodule σ ↔ v ∈ σ := by rfl

/-- A subrepresentation of `ofModule M` can be thought of as an `A[G]` submodule of `M`.
-/
def asSubmodule' (σ : Subrepresentation (Representation.ofModule (k := A) (G := G) M)) :
    Submodule A[G] M where
  __ := σ.toSubmodule
  smul_mem' c m hm := by
    induction c using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul]; exact σ.toSubmodule.zero_mem'
    | add x y hx hy => rw [add_smul]; exact σ.toSubmodule.add_mem' hx hy
    | single g a =>
      rw [← mul_one a, ← smul_eq_mul, ← MonoidAlgebra.smul_single, Algebra.smul_def, mul_smul]
      exact σ.toSubmodule.smul_mem' ((algebraMap A A) a) <| by
        simpa [Representation.ofModule, RestrictScalars.lsmul] using! σ.apply_mem_toSubmodule g hm

@[simp]
lemma mem_asSubmodule'_iff {σ : Subrepresentation (Representation.ofModule (k := A) (G := G) M)}
    {m : M} : m ∈ asSubmodule' σ ↔ m ∈ σ := by rfl

/-- A submodule of an `A[G]`-module `M` can be thought of as a subrepresentation of `ofModule M`.
-/
def ofSubmodule (N : Submodule A[G] M) :
    Subrepresentation (Representation.ofModule (k := A) (G := G) M) where
  toSubmodule := { N with
    smul_mem' a m hm := N.smul_mem' (algebraMap A A[G] a) hm }
  apply_mem_toSubmodule g v hv := by
    simpa [Representation.ofModule, RestrictScalars.lsmul] using!
      Submodule.smul_of_tower_mem N (MonoidAlgebra.single g 1) hv

@[simp]
lemma mem_ofSubmodule_iff {N : Submodule A[G] M} {m : M} : m ∈ ofSubmodule N ↔ m ∈ N := by rfl

/-- An `A[G]`-submodule of `ρ.asModule` can be thought of as a subrepresentation of `ρ`. -/
noncomputable def ofSubmodule' (N : Submodule A[G] ρ.asModule) : Subrepresentation ρ where
  toSubmodule := { (N.restrictScalars A).comap ρ.asModuleEquiv.symm.toLinearMap with
    smul_mem' a w hw := by
      replace hw : ρ.asModuleEquiv.symm w ∈ N := by simpa using hw
      simpa using N.smul_mem (algebraMap A A[G] a) hw }
  apply_mem_toSubmodule g w hw := by
    rw [Submodule.mem_comap] at hw
    simpa using N.smul_of_tower_mem (MonoidAlgebra.single g (1 : A)) hw

@[simp]
lemma mem_ofSubmodule'_iff {N : Submodule A[G] ρ.asModule} {w : W} :
    w ∈ ofSubmodule' N ↔ ρ.asModuleEquiv.symm w ∈ N :=
  .rfl

/-- An order-preserving equivalence between subrepresentations of `ρ` and submodules of
`ρ.asModule`. -/
@[simps] noncomputable
def subrepresentationSubmoduleOrderIso : Subrepresentation ρ ≃o Submodule A[G] ρ.asModule where
  toFun := asSubmodule
  invFun := ofSubmodule'
  left_inv σ := rfl
  right_inv N := rfl
  map_rel_iff' := by rfl

/-- An order-preserving equivalence between `A[G]`-submodules of an `A[G]`-module M and
subrepresentations of `ρ`. -/
@[simps]
def submoduleSubrepresentationOrderIso : Submodule A[G] M ≃o
    Subrepresentation (Representation.ofModule (k := A) (G := G) M) where
  toFun := ofSubmodule
  invFun := asSubmodule'
  left_inv N := rfl
  right_inv σ := rfl
  map_rel_iff' := by rfl

end Subrepresentation
