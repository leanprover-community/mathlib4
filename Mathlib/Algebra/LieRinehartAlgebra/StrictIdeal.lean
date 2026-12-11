/-
Copyright (c) 2026 Leonid Ryvkin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Leonid Ryvkin
-/
module

public import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Lie-Rinehart ideals

A strict Lie-Rinehart ideal of a Lie-Rinehart algebra `(R A L)` is an `A`-submodule of `L`,
which is a Lie ideal with respect to the Lie bracket and whose action on `A` is trivial.
This can be defined independently of `R` and of most Lie-Rinehart algebra axioms.

## Main definitions/statements

* We define `StrictLieRinehartIdeal` to be an `A`-submodule of `L` forming an ideal under the Lie
  bracket, and acting trivially on `A`.
* The inverse image of a strict Lie-Rinehart ideal under a Lie-Rinehart algebra homomorphism over
  `f : L₁ →ₗ⁅.id R A⁆ L₂` is a strict Lie-Rinehart ideal. In particular the kernel of such an `f`
  is a strict ideal.

## Remark on strictness

The strict notion corresponds to ideals which realize kernels of Lie-Rinehart homomorphisms over
the identity algebra map of `A`. Strict ideals are simply called ideals in
{cite "castiglioni_garcia-martinez_ladra_2018"}[Castiglioni, García-Martínez and Ladra,
_Universal central extensions of Lie-Rinehart algebras_]. We use the word strict, because more
flexible notions of ideals exist, see
{cite "albuquerque_barreiro_calderon_sanchez_2021"}[Albuquerque et al.,
_Split Lie-Rinehart algebras_].

## References

* {cite "castiglioni_garcia-martinez_ladra_2018"}[J. L. Castiglioni, X. García-Martínez, M. Ladra,
  _Universal central extensions of Lie-Rinehart algebras_]
* {cite "albuquerque_barreiro_calderon_sanchez_2021"}[H. Albuquerque, E. Barreiro, A. J. Calderón,
  J. M. Sánchez, _Split Lie-Rinehart algebras_]
-/

public section

/-- A strict Lie-Rinehart ideal of a Lie-Rinehart ring `(A L)` is an `A`-submodule of `L`,
which is a Lie ideal with respect to the Lie bracket and acts trivially on `A`. -/
structure StrictLieRinehartIdeal (A L : Type*) [CommRing A] [LieRing L] [Module A L]
    [LieRingModule L A] extends Submodule A L where
  lie_mem_of_left' {l l'} : l ∈ carrier → ⁅l, l'⁆ ∈ carrier := by membership
  isotropic' (l : L) (a : A) : l ∈ carrier → ⁅l, a⁆ = 0

namespace LieRinehartAlgebra

/-- Forgetting that a strict Lie-Rinehart ideal is also a Lie ideal. -/
add_decl_doc StrictLieRinehartIdeal.toSubmodule

variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]

lemma toSubmodule_injective :
    (StrictLieRinehartIdeal.toSubmodule : StrictLieRinehartIdeal A L → Submodule A L).Injective :=
  fun ⟨s, _, _⟩ t ↦ by congr!

instance : SetLike (StrictLieRinehartIdeal A L) L where
  coe s := s.carrier
  coe_injective := SetLike.coe_injective.comp toSubmodule_injective

initialize_simps_projections StrictLieRinehartIdeal (carrier → coe, as_prefix coe)

lemma isotropic {s : StrictLieRinehartIdeal A L} {l : L} (h : l ∈ s) (a : A) : ⁅l, a⁆ = 0 :=
  s.isotropic' l a h

@[membership .]
lemma lie_mem_of_left {s : StrictLieRinehartIdeal A L} {l : L} (h : l ∈ s) (l' : L) : ⁅l, l'⁆ ∈ s :=
  s.lie_mem_of_left' h

instance : PartialOrder (StrictLieRinehartIdeal A L) := .ofSetLike (StrictLieRinehartIdeal A L)

instance : AddSubgroupClass (StrictLieRinehartIdeal A L) L where
  add_mem {s} := s.add_mem
  zero_mem {s} := s.zero_mem
  neg_mem {s} := s.neg_mem

instance : SMulMemClass (StrictLieRinehartIdeal A L) A L where
  smul_mem {s} := s.smul_mem'

@[membership .]
lemma lie_mem_of_right {s : StrictLieRinehartIdeal A L} (l : L) {l' : L} (h : l' ∈ s) :
    ⁅l, l'⁆ ∈ s := by
  rw [← lie_skew]
  membership

@[ext]
theorem ext {s t : StrictLieRinehartIdeal A L} (h : ∀ x : L, x ∈ s ↔ x ∈ t) : s = t :=
  SetLike.ext h

@[simp]
lemma coe_mk (s : Submodule A L) (h₁) (h₂) : (StrictLieRinehartIdeal.mk s h₁ h₂ : Set L) = s := rfl

@[simp, membership .]
theorem mem_toSubmodule {s : StrictLieRinehartIdeal A L} {x} : x ∈ s.toSubmodule ↔ x ∈ s := .rfl

@[simp]
theorem coe_toSubmodule (s : StrictLieRinehartIdeal A L) : (s.toSubmodule : Set L) = s := rfl

@[simp]
theorem toSubmodule_inj {s t : StrictLieRinehartIdeal A L} :
    s.toSubmodule = t.toSubmodule ↔ s = t :=
  toSubmodule_injective.eq_iff

@[simp]
theorem toSubmodule_le_toSubmodule {s t : StrictLieRinehartIdeal A L} :
    s.toSubmodule ≤ t.toSubmodule ↔ s ≤ t := .rfl

instance : Zero (StrictLieRinehartIdeal A L) where
  zero.toSubmodule := 0
  zero.lie_mem_of_left' {x y} hx := by simp_all
  zero.isotropic' := by simp_all

instance : Inhabited (StrictLieRinehartIdeal A L) := ⟨0⟩

/- TODO: The below instance might in future be modified to use a typeclass
`[StrictLieRinehartIdealClass S A L] {s : S}` rather than the current
`{s : StrictLieRinehartIdeal A L}`. This would be useful if restrictions of the notion of
strict Lie-Rinehart ideal are needed.
-/
/-- A strict Lie-Rinehart ideal forms a Lie ring. -/
instance lieRing {s : StrictLieRinehartIdeal A L} : LieRing s where
  bracket x y := ⟨⁅x.val, y.val⁆, lie_mem_of_left x.property _⟩
  lie_add _ _ _ := by simp
  add_lie _ _ _ := by simp
  lie_self _ := by ext; simp
  leibniz_lie _ _ _ := by simp

@[simp]
lemma subtypeVal_bracket {s : StrictLieRinehartIdeal A L} (x y : s) : ⁅x, y⁆ = ⁅(x : L), (y : L)⁆ :=
  rfl

@[deprecated (since := "2026-11-24")] alias coe_bracket := subtypeVal_bracket

section LieModule

variable {s : StrictLieRinehartIdeal A L} {M : Type*} [AddCommGroup M] [LieRingModule L M]

instance : Bracket s M where
  bracket x m := ⁅(x : L), m⁆

@[simp]
theorem bracket_subtypeVal (x : s) (m : M) : ⁅x, m⁆ = ⁅(x : L), m⁆ :=
  rfl

@[deprecated (since := "2026-11-24")] alias bracket_coe := bracket_subtypeVal

instance : IsLieTower s L M where
  leibniz_lie x y m := leibniz_lie x.val y m

/-- Given a Lie-Rinehart algebra `L` containing a strict Lie-Rinehart ideal `s ⊆ L`, together with a
Lie ring module `M` over `L`, we may regard `M` as a Lie ring module over `s` by restriction. -/
instance lieRingModule : LieRingModule s M where
  add_lie x y m := add_lie (x : L) y m
  lie_add x y m := lie_add (x : L) y m
  leibniz_lie x y m := leibniz_lie x (y : L) m

end LieModule

variable [LieRinehartRing A L]

/-- A strict Lie-Rinehart ideal of a Lie-Rinehart ring forms a new Lie-Rinehart ring. -/
instance {s : StrictLieRinehartIdeal A L} : LieRinehartRing A s where
  lie_smul_eq_mul' a b x := LieRinehartRing.lie_smul_eq_mul a b (x : L)
  leibniz_mul_right' x a b := LieRinehartRing.leibniz_mul_right (x : L) a b
  leibniz_smul_right' x y a := by ext; exact LieRinehartRing.leibniz_smul_right (x : L) y a

variable {R : Type*} [CommRing R] [Algebra R A] [LieAlgebra R L] [LieRinehartAlgebra R A L]

/-- A strict Lie-Rinehart ideal forms a Lie algebra. -/
instance lieAlgebra {s : StrictLieRinehartIdeal A L} : LieAlgebra R s where
  lie_smul _ _ _ := by ext; apply lie_smul

variable (R) in
/-- Converts a strict Lie-Rinehart ideal to the corresponding Lie ideal. -/
def toLieIdeal (s : StrictLieRinehartIdeal A L) : LieIdeal R L where
  toSubmodule := s.toSubmodule.restrictScalars R
  lie_mem {_ _} hy := lie_mem_of_right _ hy

theorem toLieIdeal_injective : Function.Injective
    (toLieIdeal R : StrictLieRinehartIdeal A L → LieIdeal R L) := fun s₁ s₂ h ↦ by
  rw [SetLike.ext_iff] at h; ext x; exact h x

@[simp]
theorem toLieIdeal_inj {s t : StrictLieRinehartIdeal A L} :
    toLieIdeal R s = toLieIdeal R t ↔ s = t := toLieIdeal_injective.eq_iff

@[simp]
theorem coe_toLieIdeal {s : StrictLieRinehartIdeal A L} : ((toLieIdeal R s) : Set L) = s := by
  rfl

@[simp]
theorem mem_toLieIdeal {s : StrictLieRinehartIdeal A L} {x} : x ∈ toLieIdeal R s ↔ x ∈ s := .rfl

section LieModule

variable {M : Type*} [AddCommGroup M] [LieRingModule L M] [Module R M] [LieModule R L M]

/-- Given a Lie-Rinehart algebra `L` containing a strict Lie-Rinehart ideal `s ⊆ L`, together with a
Lie module `M` over `L`, we may regard `M` as a Lie module over `s` by restriction. -/
instance lieModule {s : StrictLieRinehartIdeal A L} : LieModule R s M where
  smul_lie t x m := by simp
  lie_smul t x m := by simp

end LieModule

/-- A strict Lie-Rinehart ideal forms a new Lie-Rinehart algebra. -/
instance {s : StrictLieRinehartIdeal A L} : LieRinehartAlgebra R A s where

variable (R) in
/-- The embedding of a strict Lie-Rinehart ideal into the ambient space as a morphism of
Lie-Rinehart algebras. -/
def incl (s : StrictLieRinehartIdeal A L) : s →ₗ⁅.id R A⁆ L where
  __ := s.toSubmodule.subtype.restrictScalars R
  map_lie' {_ _} := by simp
  map_smul_apply' a x := s.toSubmodule.subtype.map_smul a x
  apply_lie' a x := rfl

@[simp]
theorem coe_incl {s : StrictLieRinehartIdeal A L} : ⇑(incl R s) = ((↑) : s → L) := by rfl

variable {L₁ L₂ : Type*} [LieRing L₁] [Module A L₁] [LieRingModule L₁ A] [LieAlgebra R L₁]
  [LieRing L₂] [Module A L₂] [LieRingModule L₂ A] [LieAlgebra R L₂]

/-- The preimage of a strict Lie-Rinehart ideal under a homomorphism `f`, which lies over the
identity of `A`, is a strict Lie-Rinehart ideal. -/
def comap (f : L₁ →ₗ⁅.id R A⁆ L₂) (s₂ : StrictLieRinehartIdeal A L₂) :
    StrictLieRinehartIdeal A L₁ where
  toSubmodule := s₂.toSubmodule.comap f.toLinearMap'
  lie_mem_of_left' {x y} (h : f x ∈ s₂) := by
    change f ⁅x, y⁆ ∈ s₂
    simp [lie_mem_of_left h (f y)]
  isotropic' x a (h : f x ∈ s₂) := by
    have h' : ⁅x, a⁆ = ⁅f x, a⁆ := f.apply_lie a x
    rw [h']
    exact isotropic h a

@[simp]
lemma coe_comap (f : L₁ →ₗ⁅.id R A⁆ L₂) (s : StrictLieRinehartIdeal A L₂) :
    ↑(comap f s) = f ⁻¹' ↑s := by rfl

@[simp]
lemma comap_toSubmodule (f : L₁ →ₗ⁅.id R A⁆ L₂) (s : StrictLieRinehartIdeal A L₂) :
    (comap f s).toSubmodule = Submodule.comap f.toLinearMap' s.toSubmodule := by rfl

@[simp]
lemma mem_comap {s : StrictLieRinehartIdeal A L₂} {f : L₁ →ₗ⁅.id R A⁆ L₂} {x : L₁} :
    x ∈ comap f s ↔ f x ∈ s := .rfl

namespace Hom

variable {R A L₁ L₂ : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L₁] [Module A L₁]
  [LieRingModule L₁ A] [LieAlgebra R L₁] [LieRing L₂] [Module A L₂] [LieRingModule L₂ A]
  [LieAlgebra R L₂] (f : L₁ →ₗ⁅.id R A⁆ L₂)

/-- The kernel of a Lie-Rinehart homomorphism `f`, which lies over the
identity of `A`, is a strict Lie-Rinehart ideal. -/
def ker : StrictLieRinehartIdeal A L₁ := comap f 0

@[simp] theorem mem_ker {l : L₁} : l ∈ f.ker ↔ f l = 0 := .rfl

@[simp] theorem coe_ker : (f.ker : Set L₁) = f⁻¹' {0} := by rfl

end Hom

end LieRinehartAlgebra

end
