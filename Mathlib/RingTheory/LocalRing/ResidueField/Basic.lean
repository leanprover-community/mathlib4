/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Chris Hughes, Mario Carneiro
-/
module

public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Residue Field of local rings

We prove basic properties of the residue field of a local ring.
-/

@[expose] public section

variable {R S T : Type*}

namespace IsLocalRing

section

variable [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] [CommRing T] [IsLocalRing T]

lemma residue_def (x) : residue R x = Ideal.Quotient.mk (maximalIdeal R) x := rfl

lemma ker_residue : RingHom.ker (residue R) = maximalIdeal R :=
  Ideal.mk_ker

@[simp]
lemma residue_eq_zero_iff (x : R) : residue R x = 0 ↔ x ∈ maximalIdeal R := by
  rw [← RingHom.mem_ker, ker_residue]

lemma residue_ne_zero_iff_isUnit (x : R) : residue R x ≠ 0 ↔ IsUnit x := by
  simp

lemma residue_surjective :
    Function.Surjective (IsLocalRing.residue R) :=
  Ideal.Quotient.mk_surjective

instance : RingHomSurjective (residue R) := ⟨residue_surjective⟩

variable (R)

instance ResidueField.algebra {R₀} [CommRing R₀] [Algebra R₀ R] :
    Algebra R₀ (ResidueField R) :=
  inferInstanceAs <| Algebra R₀ (_ ⧸ _)

instance {R₁ R₂} [CommRing R₁] [CommRing R₂]
    [Algebra R₁ R₂] [Algebra R₁ R] [Algebra R₂ R] [IsScalarTower R₁ R₂ R] :
    IsScalarTower R₁ R₂ (ResidueField R) :=
  inferInstanceAs <| IsScalarTower R₁ R₂ (_ ⧸ _)

@[simp]
theorem ResidueField.algebraMap_eq : algebraMap R (ResidueField R) = residue R :=
  rfl

instance : IsLocalHom (IsLocalRing.residue R) :=
  ⟨fun _ ha =>
    Classical.not_not.mp (Ideal.Quotient.eq_zero_iff_mem.not.mp (isUnit_iff_ne_zero.mp ha))⟩

#adaptation_note /-- Needed after leanprover/lean4#12564 -/
noncomputable instance {R₀} [CommRing R₀] [Algebra R₀ R] : Module R₀ (ResidueField R) :=
  inferInstanceAs <| Module R₀ (R ⧸ maximalIdeal R)

instance {R₀} [CommRing R₀] [Algebra R₀ R] [Module.Finite R₀ R] :
    Module.Finite R₀ (ResidueField R) :=
  .of_surjective (IsScalarTower.toAlgHom R₀ R _).toLinearMap Ideal.Quotient.mk_surjective

variable {R}

namespace ResidueField

/-- A local ring homomorphism into a field can be descended onto the residue field. -/
def lift {R S : Type*} [CommRing R] [IsLocalRing R] [Field S] (f : R →+* S) [IsLocalHom f] :
    IsLocalRing.ResidueField R →+* S :=
  Ideal.Quotient.lift _ f fun a ha =>
    by_contradiction fun h => ha (isUnit_of_map_unit f a (isUnit_iff_ne_zero.mpr h))

theorem lift_comp_residue {R S : Type*} [CommRing R] [IsLocalRing R] [Field S] (f : R →+* S)
    [IsLocalHom f] : (lift f).comp (residue R) = f :=
  RingHom.ext fun _ => rfl

@[simp]
theorem lift_residue_apply {R S : Type*} [CommRing R] [IsLocalRing R] [Field S] (f : R →+* S)
    [IsLocalHom f] (x) : lift f (residue R x) = f x :=
  rfl

/-- If `S` is an algebra over a local ring `R` with maximal ideal `m`, then `S ⧸ m S` is an algebra
over the residue field of `R`. -/
instance {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] :
    Algebra (ResidueField R) (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map

instance {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] :
    IsScalarTower R (ResidueField R) (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
  .of_algebraMap_eq fun _ ↦ rfl

set_option backward.isDefEq.respectTransparency false in
/-- The map on residue fields induced by a local homomorphism between local rings -/
noncomputable def map (f : R →+* S) [IsLocalHom f] : ResidueField R →+* ResidueField S :=
  Ideal.Quotient.lift (maximalIdeal R) ((Ideal.Quotient.mk _).comp f) fun a ha => by
    unfold ResidueField
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact map_nonunit f a ha

/-- Applying `IsLocalRing.ResidueField.map` to the identity ring homomorphism gives the identity
ring homomorphism. -/
@[simp]
theorem map_id :
    IsLocalRing.ResidueField.map (RingHom.id R) = RingHom.id (IsLocalRing.ResidueField R) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ => rfl

/-- The composite of two `IsLocalRing.ResidueField.map`s is the `IsLocalRing.ResidueField.map` of
the composite. -/
theorem map_comp (f : T →+* R) (g : R →+* S) [IsLocalHom f] [IsLocalHom g] :
    IsLocalRing.ResidueField.map (g.comp f) =
      (IsLocalRing.ResidueField.map g).comp (IsLocalRing.ResidueField.map f) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ => rfl

theorem map_comp_residue (f : R →+* S) [IsLocalHom f] :
    (ResidueField.map f).comp (residue R) = (residue S).comp f :=
  rfl

@[simp]
theorem map_residue (f : R →+* S) [IsLocalHom f] (r : R) :
    ResidueField.map f (residue R r) = residue S (f r) :=
  rfl

theorem map_id_apply (x : ResidueField R) : map (RingHom.id R) x = x :=
  congr($map_id x)

@[simp]
theorem map_map (f : R →+* S) (g : S →+* T) (x : ResidueField R) [IsLocalHom f]
    [IsLocalHom g] : map g (map f x) = map (g.comp f) x :=
  congr($((map_comp f g).symm) x)

/-- A ring isomorphism defines an isomorphism of residue fields. -/
@[simps apply]
noncomputable def mapEquiv (f : R ≃+* S) :
    IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S where
  toFun := map f.toRingHom
  invFun := map f.symm.toRingHom
  left_inv x := by
    rw [map_map]
    convert map_id_apply x
    ext; simp
  right_inv x := by
    rw [map_map]
    convert map_id_apply x
    ext; simp
  map_mul' := map_mul _
  map_add' := map_add _

@[simp]
theorem mapEquiv.symm (f : R ≃+* S) : (mapEquiv f).symm = mapEquiv f.symm :=
  rfl

@[simp]
theorem mapEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  RingEquiv.toRingHom_injective <| map_comp (.ofClass e₁) (.ofClass e₂)

@[simp]
theorem mapEquiv_refl : mapEquiv (RingEquiv.refl R) = RingEquiv.refl _ :=
  RingEquiv.toRingHom_injective map_id

/-- The group homomorphism from `RingAut R` to `RingAut k` where `k`
is the residue field of `R`. -/
@[simps]
noncomputable def mapAut : RingAut R →* RingAut (IsLocalRing.ResidueField R) where
  toFun := mapEquiv
  map_mul' e₁ e₂ := mapEquiv_trans e₂ e₁
  map_one' := mapEquiv_refl

section MulSemiringAction

variable (G : Type*) [Group G] [MulSemiringAction G R]

/-- If `G` acts on `R` as a `MulSemiringAction`, then it also acts on `IsLocalRing.ResidueField R`.
-/
noncomputable instance : MulSemiringAction G (IsLocalRing.ResidueField R) :=
  MulSemiringAction.compHom _ <| mapAut.comp (MulSemiringAction.toRingAut G R)

@[simp]
theorem residue_smul (g : G) (r : R) : residue R (g • r) = g • residue R r :=
  rfl

end MulSemiringAction

section FiniteDimensional

variable [Algebra R S] [IsLocalHom (algebraMap R S)]

instance : (maximalIdeal S).LiesOver (maximalIdeal R) :=
  ⟨(((local_hom_tfae (algebraMap R S)).out 1 5 rfl rfl).mp inferInstance).symm⟩

instance : Algebra (ResidueField R) (ResidueField S) :=
  Ideal.Quotient.algebraOfLiesOver _ _

@[simp] lemma algebraMap_residue (x : R) :
    algebraMap (ResidueField R) (ResidueField S) (residue R x) =
      residue S (algebraMap R S x) := rfl

instance {R₀ : Type*} [CommRing R₀] [Algebra R₀ R] [Algebra R₀ S] [IsScalarTower R₀ R S] :
    IsScalarTower R₀ (ResidueField R) (ResidueField S) :=
  Ideal.Quotient.isScalarTower_of_liesOver ..

instance {R₀ : Type*} [CommRing R₀] [Algebra R₀ R] [Algebra R₀ S] [IsScalarTower R₀ R S]
    [IsLocalRing R₀] [IsLocalHom (algebraMap R₀ R)] [IsLocalHom (algebraMap R₀ S)] :
    IsScalarTower (ResidueField R₀) (ResidueField R) (ResidueField S) := by
  refine .of_algebraMap_eq fun x ↦ ?_
  obtain ⟨x, rfl⟩ := residue_surjective x
  simp [← IsScalarTower.algebraMap_apply]

#adaptation_note /-- Needed after leanprover/lean4#12564 -/
noncomputable instance : Module (ResidueField R) (ResidueField S) :=
  inferInstanceAs <| Module (R ⧸ maximalIdeal R) (S ⧸ maximalIdeal S)

instance finite_of_module_finite [Module.Finite R S] :
    Module.Finite (ResidueField R) (ResidueField S) :=
  .of_restrictScalars_finite R _ _

lemma finite_of_finite [Module.Finite R S] (hfin : Finite (ResidueField R)) :
    Finite (ResidueField S) := Module.finite_of_finite (ResidueField R)

end FiniteDimensional

omit [IsLocalRing R]

variable [Algebra R S] [Algebra R T]

/--
A local algebra homomorphism induces an algebra homomorphism on the residue fields.

See `mapAlgHom'` for a variant where the base ring `R` is also quotiented.
-/
noncomputable def mapAlgHom (e : S →ₐ[R] T) [IsLocalHom e] :
    ResidueField S →ₐ[R] ResidueField T where
  __ := map e
  commutes' x := by
    simp [IsScalarTower.algebraMap_apply R S (ResidueField S),
      IsScalarTower.algebraMap_apply R T (ResidueField T)]

@[simp]
theorem mapAlgHom_residue (e : S →ₐ[R] T) [IsLocalHom e] (x : S) :
    mapAlgHom e (residue S x) = residue T (e x) :=
  rfl

/--
A local algebra isomorphism induces an algebra isomorphism on the residue fields.

See `mapAlgEquiv'` for a variant where the base ring `R` is also quotiented.
-/
noncomputable def mapAlgEquiv (e : S ≃ₐ[R] T) : ResidueField S ≃ₐ[R] ResidueField T where
  __ := mapAlgHom e.toAlgHom
  __ := mapEquiv e.toRingEquiv

@[simp]
theorem mapAlgEquiv_residue (e : S ≃ₐ[R] T) (x : S) :
    mapAlgEquiv e (residue S x) = residue T (e x) :=
  rfl

variable [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap R T)]

/--
A local algebra homomorphism induces an algebra homomorphism on the residue fields.

See `mapAlgHom` for a variant where the base ring `R` is not quotiented.
-/
noncomputable def mapAlgHom' (e : S →ₐ[R] T) [IsLocalHom e] :
    ResidueField S →ₐ[ResidueField R] ResidueField T :=
  (mapAlgHom e).extendScalarsOfSurjective residue_surjective

@[simp]
theorem mapAlgHom'_residue [IsLocalRing R] (e : S →ₐ[R] T) [IsLocalHom e] (x : S) :
    mapAlgHom' e (residue S x) = residue T (e x) :=
  rfl

/--
A local algebra isomorphism induces an algebra isomorphism on the residue fields.

See `mapAlgEquiv` for a variant where the base ring `R` is not quotiented.
-/
noncomputable def mapAlgEquiv' (e : S ≃ₐ[R] T) :
    ResidueField S ≃ₐ[ResidueField R] ResidueField T :=
  (mapAlgEquiv e).extendScalarsOfSurjective residue_surjective

@[simp]
theorem mapAlgEquiv'_residue [IsLocalRing R] (e : S ≃ₐ[R] T) (x : S) :
    mapAlgEquiv' e (residue S x) = residue T (e x) :=
  rfl

end ResidueField

end

end IsLocalRing
