/-
Copyright (c) 2025 Raphael Douglas Giles. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Douglas Giles, Zhixuan Dai, Zhenyan Fu, Yiming Fu, Jingting Wang, Eric Wieser
-/
module

public import Mathlib.LinearAlgebra.TensorAlgebra.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Symmetric Algebras

Given a commutative semiring `R`, and an `R`-module `M`, we construct the symmetric algebra of `M`.
This is the free commutative `R`-algebra generated (`R`-linearly) by the module `M`.

## Notation

* `SymmetricAlgebra R M`: a concrete construction of the symmetric algebra defined as a
  quotient of the tensor algebra. It is endowed with an R-algebra structure and a commutative
  ring structure.
* `SymmetricAlgebra.ι R`: the canonical R-linear map `M →ₗ[R] SymmetricAlgebra R M`.
* Given a morphism `ι : M →ₗ[R] A`, `IsSymmetricAlgebra ι` is a proposition saying that the algebra
  homomorphism from `SymmetricAlgebra R M` to `A` lifted from `ι` is bijective.
* Given a linear map `f : M →ₗ[R] A'` to a commutative R-algebra `A'`, and a morphism
  `ι : M →ₗ[R] A` with `p : IsSymmetricAlgebra ι`, `IsSymmetricAlgebra.lift p f`
  is the lift of `f` to an `R`-algebra morphism `A →ₐ[R] A'`.

## Note

See `SymAlg R` instead if you are looking for the symmetrized algebra, which gives a commutative
multiplication on `R` by $`a \circ b = \frac{1}{2}(ab + ba)`.
-/

@[expose] public section

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Relation on the tensor algebra which will yield the symmetric algebra when
quotiented out by. -/
inductive TensorAlgebra.SymRel : TensorAlgebra R M → TensorAlgebra R M → Prop where
  | mul_comm (x y : M) : SymRel (ι R x * ι R y) (ι R y * ι R x)

/-- `SymRel` as a ring congruence, used to build the quotient. -/
@[no_expose] def TensorAlgebra.symRingCon : RingCon (TensorAlgebra R M) := ringConGen (SymRel R M)

open TensorAlgebra

/-- Concrete construction of the symmetric algebra of `M` by quotienting out
the tensor algebra by the commutativity relation. -/
abbrev SymmetricAlgebra := symRingCon R M |>.Quotient

namespace SymmetricAlgebra

/-- Algebra homomorphism from the tensor algebra over `M` to the symmetric algebra over `M`. -/
abbrev algHom : TensorAlgebra R M →ₐ[R] SymmetricAlgebra R M := RingCon.mkₐ R _

lemma algHom_surjective : Function.Surjective (algHom R M) := Quotient.mk_surjective

/-- Canonical inclusion of `M` into the symmetric algebra `SymmetricAlgebra R M`. -/
def ι : M →ₗ[R] SymmetricAlgebra R M := algHom R M ∘ₗ TensorAlgebra.ι R

@[elab_as_elim]
theorem induction {motive : SymmetricAlgebra R M → Prop}
    (algebraMap : ∀ r, motive (algebraMap R (SymmetricAlgebra R M) r)) (ι : ∀ x, motive (ι R M x))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (a : SymmetricAlgebra R M) : motive a := by
  rcases algHom_surjective _ _ a with ⟨a, rfl⟩
  induction a using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact algebraMap r
  | ι x => exact ι x
  | mul x y hx hy => rw [map_mul]; exact mul _ _ hx hy
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

open TensorAlgebra in
instance : CommSemiring (SymmetricAlgebra R M) where
  mul_comm a b := by
    change Commute a b
    induction b using SymmetricAlgebra.induction with
    | algebraMap r => exact Algebra.commute_algebraMap_right _ _
    | ι x => induction a using SymmetricAlgebra.induction with
      | algebraMap r => exact Algebra.commute_algebraMap_left _ _
      | ι y =>
        have := RingCon.le_ringConGen (r := SymRel R M) _ _ <| SymRel.mul_comm y x
        simpa [commute_iff_eq, ι, ← RingCon.coe_mul]
      | mul a b ha hb => exact ha.mul_left hb
      | add a b ha hb => exact ha.add_left hb
    | mul b c hb hc => exact hb.mul_right hc
    | add b c hb hc => exact hb.add_right hc

instance (R M) [CommRing R] [AddCommMonoid M] [Module R M] : CommRing (SymmetricAlgebra R M) where
  __ := (inferInstance : CommSemiring (SymmetricAlgebra R M))
  __ := (inferInstance : Ring (SymmetricAlgebra R M))

variable {R M} {A : Type*} [CommSemiring A] [Algebra R A]

/-- For any linear map `f : M →ₗ[R] A`, `SymmetricAlgebra.lift f` lifts the linear map to an
R-algebra homomorphism from `SymmetricAlgebra R M` to `A`. -/
def lift : (M →ₗ[R] A) ≃ (SymmetricAlgebra R M →ₐ[R] A) :=
  let equiv : (TensorAlgebra R M →ₐ[R] A) ≃
    {f : TensorAlgebra R M →ₐ[R] A //
      TensorAlgebra.symRingCon R M ≤ RingCon.ker (f : TensorAlgebra R M →+* A)} :=
      (Equiv.subtypeUnivEquiv fun h _ _ h' ↦ ?_).symm
  (TensorAlgebra.lift R).trans <| equiv.trans <| RingCon.liftₐEquiv (symRingCon R M)
where finally
  refine RingCon.ringConGen_le.2 (fun x y h' => ?_) h'
  induction h' with | mul_comm x y
  rw [RingCon.ker_apply, map_mul, map_mul, mul_comm]

variable (f : M →ₗ[R] A)

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma lift_ι_apply (a : M) : lift f (ι R M a) = f a := by
  simp [lift, ι, algHom, RingCon.liftₐEquiv]

@[simp]
lemma lift_comp_ι : lift f ∘ₗ ι R M = f := LinearMap.ext <| lift_ι_apply f

@[ext 1200]
theorem algHom_ext {F G : SymmetricAlgebra R M →ₐ[R] A}
    (h : F ∘ₗ ι R M = (G ∘ₗ ι R M : M →ₗ[R] A)) : F = G := by
  ext x
  congrm $h x

@[simp]
lemma lift_ι : lift (ι R M) = .id R (SymmetricAlgebra R M) := by
  apply algHom_ext
  rw [lift_comp_ι]
  ext
  simp

/-- The left-inverse of `algebraMap`. -/
def algebraMapInv : SymmetricAlgebra R M →ₐ[R] R :=
  lift (0 : M →ₗ[R] R)

theorem algebraMapInv_ι (x : M) : algebraMapInv (ι R M x) = 0 := lift_ι_apply 0 x

variable (M)

theorem algebraMap_leftInverse :
    Function.LeftInverse algebraMapInv (algebraMap R <| SymmetricAlgebra R M) := fun x => by
  simp [algebraMapInv]

@[simp]
theorem algebraMap_inj (x y : R) :
    algebraMap R (SymmetricAlgebra R M) x = algebraMap R (SymmetricAlgebra R M) y ↔ x = y :=
  (algebraMap_leftInverse M).injective.eq_iff

@[simp]
theorem algebraMap_eq_zero_iff (x : R) : algebraMap R (SymmetricAlgebra R M) x = 0 ↔ x = 0 :=
  map_eq_zero_iff (algebraMap _ _) (algebraMap_leftInverse _).injective

@[simp]
theorem algebraMap_eq_one_iff (x : R) : algebraMap R (SymmetricAlgebra R M) x = 1 ↔ x = 1 :=
  map_eq_one_iff (algebraMap _ _) (algebraMap_leftInverse _).injective

/-- A `SymmetricAlgebra` over a nontrivial semiring is nontrivial. -/
instance [Nontrivial R] : Nontrivial (SymmetricAlgebra R M) :=
  (algebraMap_leftInverse M).injective.nontrivial

variable {M}

/-- The canonical map from `SymmetricAlgebra R M` into `TrivSqZeroExt R M` that sends
`SymmetricAlgebra.ι` to `TrivSqZeroExt.inr`. -/
def toTrivSqZeroExt [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    SymmetricAlgebra R M →ₐ[R] TrivSqZeroExt R M :=
  lift (TrivSqZeroExt.inrHom R M)

@[simp]
theorem toTrivSqZeroExt_ι [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (x : M) :
    toTrivSqZeroExt (ι R M x) = TrivSqZeroExt.inr x :=
  lift_ι_apply _ _

/-- The left-inverse of `ι`.

As an implementation detail, we implement this using `TrivSqZeroExt` which has a suitable
algebra structure. -/
def ιInv : SymmetricAlgebra R M →ₗ[R] M := by
  letI : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  haveI : IsCentralScalar R M := ⟨fun r m ↦ rfl⟩
  exact TrivSqZeroExt.sndHom R M ∘ₗ toTrivSqZeroExt.toLinearMap

theorem ι_leftInverse : Function.LeftInverse ιInv (ι R M) := fun x ↦ by
  simp [ιInv]

@[simp]
theorem ιInv_ι (x : M) : ιInv (ι R M x) = x := ι_leftInverse x

variable (R) in
@[simp]
theorem ι_inj (x y : M) : ι R M x = ι R M y ↔ x = y :=
  ι_leftInverse.injective.eq_iff

@[simp]
theorem ι_eq_zero_iff (x : M) : ι R M x = 0 ↔ x = 0 := by rw [← ι_inj R x 0, map_zero]

/-! Functoriality of the symmetric algebra. -/

variable {N N' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']

/-- The morphism of symmetric algebras induced by a linear map. -/
def map (f : M →ₗ[R] N) : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N :=
  lift (ι R N ∘ₗ f)

@[simp]
theorem map_comp_ι (f : M →ₗ[R] N) : (map f).toLinearMap ∘ₗ ι R M = ι R N ∘ₗ f :=
  lift_comp_ι _

@[simp]
theorem map_ι (f : M →ₗ[R] N) (m : M) : map f (ι R M m) = ι R N (f m) :=
  lift_ι_apply _ _

@[simp]
theorem map_id : map LinearMap.id = AlgHom.id R (SymmetricAlgebra R M) := by
  simp [map]

@[simp]
theorem lift_comp_map (f : M →ₗ[R] N) (g : N →ₗ[R] A) : (lift g).comp (map f) = lift (g ∘ₗ f) := by
  ext; simp

@[simp]
theorem map_comp_map (f : M →ₗ[R] N) (g : N →ₗ[R] N') : (map g).comp (map f) = map (g ∘ₗ f) :=
  lift_comp_map f (ι R N' ∘ₗ g)

@[simp]
theorem ι_range_map_map (f : M →ₗ[R] N) :
    (LinearMap.range (ι R M)).map (map f).toLinearMap = (LinearMap.range f).map (ι R N) := by
  simp only [← LinearMap.range_comp, map_comp_ι]

theorem algebraMapInv_comp_map (f : M →ₗ[R] N) : algebraMapInv.comp (map f) = algebraMapInv := by
  simp [algebraMapInv]

theorem toTrivSqZeroExt_comp_map [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Module Rᵐᵒᵖ N]
    [IsCentralScalar R N] (f : M →ₗ[R] N) :
    toTrivSqZeroExt.comp (map f) = (TrivSqZeroExt.map f).comp toTrivSqZeroExt :=
  algHom_ext <| LinearMap.ext fun x ↦ by simp

theorem ιInv_comp_map (f : M →ₗ[R] N) : ιInv ∘ₗ (map f).toLinearMap = f ∘ₗ ιInv := by
  let : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R M := ⟨fun r m ↦ rfl⟩
  let : Module Rᵐᵒᵖ N := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R N := ⟨fun r m ↦ rfl⟩
  unfold ιInv
  rw [LinearMap.comp_assoc, ← AlgHom.comp_toLinearMap, toTrivSqZeroExt_comp_map,
    AlgHom.comp_toLinearMap, ← LinearMap.comp_assoc, TrivSqZeroExt.sndHom_comp_map]
  rfl

theorem ιInv_map (f : M →ₗ[R] N) (x : SymmetricAlgebra R M) : ιInv (map f x) = f (ιInv x) :=
  congr($(ιInv_comp_map f) x)

open Function in
/-- For linear maps `f : M →ₗ[R] N` and `g : N →ₗ[R] M`, `SymmetricAlgebra.map g` is a retraction
of `SymmetricAlgebra.map f` iff `g` is a retraction of `f`. -/
@[simp]
theorem leftInverse_map_iff {f : M →ₗ[R] N} {g : N →ₗ[R] M} :
    LeftInverse (map g) (map f) ↔ LeftInverse g f :=
  ⟨fun h x ↦ by simpa using h (ι R M x),
    fun h x ↦ by simp [← AlgHom.comp_apply, show g ∘ₗ f = .id from LinearMap.ext h]⟩

/-- A linear map that admits a linear retraction induces an injective morphism of symmetric
algebras. -/
theorem map_injective {f : M →ₗ[R] N} (hf : ∃ g : N →ₗ[R] M, g ∘ₗ f = .id) :
    Function.Injective (map f) :=
  let ⟨_, hg⟩ := hf
  (leftInverse_map_iff.2 (DFunLike.congr_fun hg)).injective

/-- A surjective linear map induces a surjective morphism of symmetric algebras. -/
theorem map_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (map f) :=
  SymmetricAlgebra.induction R N (motive := (· ∈ (map f).range)) (algebraMap_mem _)
    (hf.forall.2 fun x ↦ ⟨ι R M x, map_ι f x⟩) (fun _ _ ↦ mul_mem) (fun _ _ ↦ add_mem)

/-- A linear map is surjective if and only if the morphism of symmetric algebras that it induces
is surjective. -/
@[simp]
theorem map_surjective_iff {f : M →ₗ[R] N} :
    Function.Surjective (map f) ↔ Function.Surjective f :=
  ⟨fun h y ↦ let ⟨x, hx⟩ := h (ι R N y); ⟨ιInv x, by rw [← ιInv_map, hx, ιInv_ι]⟩,
    map_surjective⟩

/-- The isomorphism of symmetric algebras induced by a linear equivalence. -/
def equivOfLinearEquiv (e : M ≃ₗ[R] N) : SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R N :=
  .ofAlgHom (map e) (map e.symm) (by simp) (by simp)

@[simp]
theorem equivOfLinearEquiv_toAlgHom (e : M ≃ₗ[R] N) :
    (equivOfLinearEquiv e : _ →ₐ[R] _) = map (e : M →ₗ[R] N) := rfl

theorem equivOfLinearEquiv_apply (e : M ≃ₗ[R] N) (x : SymmetricAlgebra R M) :
    equivOfLinearEquiv e x = map e x := rfl

@[simp]
theorem equivOfLinearEquiv_ι (e : M ≃ₗ[R] N) (m : M) :
    equivOfLinearEquiv e (ι R M m) = ι R N (e m) := map_ι _ m

@[simp]
theorem equivOfLinearEquiv_symm (e : M ≃ₗ[R] N) :
    (equivOfLinearEquiv e).symm = equivOfLinearEquiv e.symm := rfl

@[simp]
theorem equivOfLinearEquiv_refl :
    equivOfLinearEquiv (.refl R M) = .refl (A₁ := SymmetricAlgebra R M) :=
  AlgEquiv.coe_toAlgHom_injective map_id

@[simp]
theorem equivOfLinearEquiv_trans (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] N') :
    (equivOfLinearEquiv e).trans (equivOfLinearEquiv e') = equivOfLinearEquiv (e.trans e') :=
  AlgEquiv.coe_toAlgHom_injective (map_comp_map _ _)

end SymmetricAlgebra

variable {A : Type*} [CommSemiring A] [Algebra R A] (f : M →ₗ[R] A)
variable {R} {M}

/-- Given a morphism `f : M →ₗ[R] A`, `IsSymmetricAlgebra f` is a proposition saying that the
algebra homomorphism from `SymmetricAlgebra R M` to `A` is bijective. -/
def IsSymmetricAlgebra (f : M →ₗ[R] A) : Prop :=
  Function.Bijective (SymmetricAlgebra.lift f)

theorem SymmetricAlgebra.isSymmetricAlgebra_ι : IsSymmetricAlgebra (ι R M) := by
  rw [IsSymmetricAlgebra, lift_ι]
  exact Function.Involutive.bijective (congrFun rfl)

namespace IsSymmetricAlgebra

variable {f : M →ₗ[R] A} (h : IsSymmetricAlgebra f)

section equiv

/-- For `f : M →ₗ[R] A`, construct the algebra isomorphism `SymmetricAlgebra R M ≃ₐ[R] A`
from `IsSymmetricAlgebra f`. -/
noncomputable def equiv : SymmetricAlgebra R M ≃ₐ[R] A :=
  .ofBijective (SymmetricAlgebra.lift f) h

@[simp]
lemma equiv_apply (a : SymmetricAlgebra R M) : h.equiv a = SymmetricAlgebra.lift f a := rfl

@[simp]
lemma equiv_toAlgHom : h.equiv = SymmetricAlgebra.lift f := rfl

@[simp]
lemma equiv_symm_apply (a : M) : h.equiv.symm (f a) = SymmetricAlgebra.ι R M a :=
  h.equiv.injective (by simp)

@[simp]
lemma equiv_symm_comp : h.equiv.toLinearEquiv.symm ∘ₗ f = SymmetricAlgebra.ι R M :=
  LinearMap.ext fun x ↦ equiv_symm_apply h x

lemma of_equiv (e : SymmetricAlgebra R M ≃ₐ[R] A)
    (he : (e : SymmetricAlgebra R M →ₗ[R] A) ∘ₗ SymmetricAlgebra.ι R M = f) :
    IsSymmetricAlgebra f := by
  suffices h : e = SymmetricAlgebra.lift f by
    change Function.Bijective _
    exact h ▸ e.bijective
  ext x
  simpa using congr($he x)

lemma comp_equiv (e : SymmetricAlgebra R M ≃ₐ[R] A) :
    IsSymmetricAlgebra (e.toLinearMap ∘ₗ (SymmetricAlgebra.ι R M)) := .of_equiv e rfl

end equiv

section UniversalProperty

variable {A' : Type*} [CommSemiring A'] [Algebra R A'] (g : M →ₗ[R] A')

/-- Given a morphism `g : M →ₗ[R] A'`, lift this to a morphism of type `A →ₐ[R] A'` (where `A`
satisfies the universal property of the symmetric algebra of `M`) -/
noncomputable def lift : A →ₐ[R] A' := (SymmetricAlgebra.lift g).comp h.equiv.symm

@[simp]
lemma lift_eq (a : M) : h.lift g (f a) = g a := by simp [lift]

@[simp]
lemma lift_comp_linearMap : h.lift g ∘ₗ f = g := LinearMap.ext <| lift_eq h g

lemma algHom_ext (h : IsSymmetricAlgebra f) {F G : A →ₐ[R] A'}
    (hFG : F ∘ₗ f = (G ∘ₗ f : M →ₗ[R] A')) : F = G := by
  suffices F.comp h.equiv.toAlgHom = G.comp h.equiv.toAlgHom by
    rw [DFunLike.ext'_iff] at this ⊢
    exact h.equiv.surjective.injective_comp_right this
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ ?_)
  simpa using congr($hFG x)

variable {g} in
lemma lift_unique {F : A →ₐ[R] A'} (hF : F ∘ₗ f = g) : F = h.lift g :=
  h.algHom_ext (by simpa)

end UniversalProperty

include h in
@[elab_as_elim]
theorem induction {motive : A → Prop}
    (algebraMap : ∀ r, motive ((algebraMap R A) r)) (ι : ∀ x, motive (f x))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (a : A) : motive a := by
  rw [← h.equiv.right_inv a]
  generalize h.equiv.invFun a = y
  change motive (SymmetricAlgebra.lift f y)
  induction y using SymmetricAlgebra.induction with
  | algebraMap r => simpa using algebraMap r
  | ι y => simpa using ι y
  | mul _ _ hx hy => simpa using mul _ _ hx hy
  | add _ _ hx hy => simpa using add _ _ hx hy

end IsSymmetricAlgebra
