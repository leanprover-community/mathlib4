/-
Copyright (c) 2025 Amelia Livingston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Amelia Livingston, Jiaxi Mo
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.RepresentationTheory.Rep.Res

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Coinduced representations

Given a commutative ring `k`, a monoid homomorphism `φ : G →* H`, and a `k`-linear
`G`-representation `A`, this file introduces the coinduced representation $`Coind_G^H(A)` of `A` as
an `H`-representation.

By `coind φ A` we mean the submodule of functions `H → A` such that for all `g : G`, `h : H`,
`f (φ g * h) = ρ g (f h)`. We define a representation of `H` on this submodule by sending `h : H`
and `f : coind φ A` to the function `H → A` sending `h₁` to `f (h₁ * h)`.

Alternatively, we could define $`Coind_G^H(A)` as the morphisms `Hom(k[H], A)` in the category
`Rep k G`, which we equip with the `H`-representation sending `h : H` and `f : k[H] ⟶ A` to the
representation morphism sending `r · h₁` to `r • f (h₁ * h)`. We include this definition as
`coind' φ A` and prove the two representations are isomorphic.

We also prove that the restriction functor `Rep k H ⥤ Rep k G` along `φ` is left adjoint to the
coinduction functor and hence that the coinduction functor preserves limits.

## Main definitions

* `Representation.coind φ ρ` : the coinduction of `ρ` along `φ` defined as the `k`-submodule of
  `G`-equivariant functions `H → A`, with `H`-action given by `(h • f) h₁ := f (h₁ * h)` for
  `f : H → A`, `h, h₁ : H`.
* `Representation.coind' φ A` : the coinduction of `A` along `φ` defined as the set of
  `G`-representation morphisms `k[H] ⟶ A`, with `H`-action given by
  `(h • f) (r • h₁) := r • f(h₁ * h)` for `f : k[H] ⟶ A`, `h, h₁ : H`, `r : k`.
* `Rep.resCoindAdjunction k φ`: given a monoid homomorphism `φ : G →* H`, this is the adjunction
  between the restriction functor `Rep k H ⥤ Rep k G` along `φ` and the coinduction functor
  along `φ`.
-/

@[expose] public section

universe t u' u v' v w' w

namespace Representation

variable {k G H : Type*} [Semiring k] [Monoid G] [Monoid H] {φ : G →* H} {A B : Type*}
  [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B] {σ : Representation k G A}
  {ρ : Representation k G B} {τ : Representation k H A}

variable (σ φ) in
/--
If `ρ : Representation k G A` and `φ : G →* H` then `coindV φ ρ` is the sub-`k`-module of
functions `H → A` underlying the coinduction of `ρ` along `φ`, i.e., the functions `f : H → A`
such that `f (φ g * h) = (ρ g) (f h)` for all `g : G` and `h : H`.
-/
@[simps]
def coindV : Submodule k (H → A) where
  carrier := {f : H → A | ∀ (g : G) (h : H), f (φ g * h) = σ g (f h) }
  add_mem' _ _ _ _ := by simp_all
  zero_mem' := by simp
  smul_mem' _ _ _ := by simp_all

instance : CoeFun (coindV φ σ) (fun _ => H → A) := ⟨Subtype.val⟩

@[simp]
lemma mem_coindV {f : H → A} : f ∈ coindV φ σ ↔ ∀ (g : G) (h : H), f (φ g * h) = σ g (f h) :=
  Iff.rfl

variable (ρ φ) in
/--
If `ρ : Representation k G A` and `φ : G →* H` then `coind φ ρ` is the representation
coinduced by `ρ` along `φ`, defined as the following action of `H` on the submodule `coindV φ ρ`
of `G`-equivariant functions from `H` to `A`: we let `h : H` send the function `f : H → A`
to the function sending `h₁` to `f (h₁ * h)`.

See also `Rep.coind` and `Representation.coind'` for variants involving the category `Rep k G`.
-/
@[simps -isSimp]
def coind : Representation k H (coindV φ ρ) where
  toFun h := (LinearMap.funLeft _ _ (· * h)).restrict fun x hx => mem_coindV.mpr <| by
    simp [mem_coindV.mp hx, mul_assoc]
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

@[simp]
lemma coe_coind_apply (h x : H) (f : coindV φ ρ) :
    (coind φ ρ h f) x = f (x * h) := rfl

/-- Given an intertwining map `f : Hom_G(res φ τ, ρ)`, the formula
`v ↦ (h ↦ f (τ h v))` gives an intertwining map `Hom_G(τ, coind φ ρ)`. -/
def coind.lift (f : IntertwiningMap (τ.comp φ) ρ) :
    τ.IntertwiningMap (coind φ ρ) :=
  ⟨(LinearMap.pi fun h => f.toLinearMap ∘ₗ τ h).codRestrict (coindV φ ρ) fun b =>
    ρ.mem_coindV.mpr <| by simp [← f.isIntertwining], fun h => by ext; simp⟩

@[simp]
lemma coind.coe_lift_apply (f : IntertwiningMap (τ.comp φ) ρ) (a : A) (h : H) :
    coind.lift f a h = f (τ h a) := rfl

/-- Given an intertwining map `f : Hom_G(τ, coind φ ρ)`, evaluation at one
`v ↦ f v 1` gives an intertwining map `Hom_G(res φ τ, ρ)`. -/
def coind.evalOne (f : τ.IntertwiningMap (coind φ ρ)) :
    IntertwiningMap (τ.comp φ) ρ :=
  ⟨LinearMap.proj 1 ∘ₗ (coindV φ ρ).subtype ∘ₗ f.toLinearMap, fun g => by
    ext x; simpa [f.isIntertwining] using (f x).property g 1⟩

@[simp]
lemma coind.evalOne_apply (f : τ.IntertwiningMap (coind φ ρ)) (a : A) :
    coind.evalOne f a = f a 1 := rfl

/-- The canonical intertwining map into the coinduction of its restriction. -/
def coind.unit (φ : G →* H) (σ : Representation k H A) :
    IntertwiningMap σ (coind φ (σ.comp φ)) := coind.lift (IntertwiningMap.id (σ.comp φ))

@[simp]
lemma coind.coe_unit_apply (a : A) (h : H) : coind.unit φ τ a h = τ h a := by simp [coind.unit]

/-- Evaluation at one, as an intertwining map from the coinduction of its restriction to itself. -/
def coind.counit (φ : G →* H) (ρ : Representation k G A) :
    IntertwiningMap ((coind φ ρ).comp φ) ρ := coind.evalOne (IntertwiningMap.id (coind φ ρ))

@[simp]
lemma coind.counit_apply (f : coindV φ ρ) : coind.counit φ ρ f = f 1 := by simp [coind.counit]

/-- Given a monoid homomorphism `φ : G →* H` and an intertwining map `f : σ ⟶ ρ`, there is a
  natural intertwining map `coind φ σ ⟶ coind φ ρ` given by postcomposition by `f`. -/
def coindMap (φ : G →* H) (f : σ.IntertwiningMap ρ) : (coind φ σ).IntertwiningMap (coind φ ρ) where
  toLinearMap := (f.toLinearMap.compLeft H).restrict fun x hx => mem_coindV.mpr <| by
    simp [mem_coindV.mp hx, ← f.isIntertwining]
  isIntertwining' _ := by ext; simp

lemma coe_coindMap_apply (f : σ.IntertwiningMap ρ) (x : coindV φ σ) :
    (coindMap φ f) x = (f.toLinearMap.compLeft H) x := rfl

@[deprecated (since := "2026-09-20")] alias coindMap_coe_apply := coe_coindMap_apply

@[simp]
lemma coe_coindMap_apply_apply (f : σ.IntertwiningMap ρ) (x : coindV φ σ) (h : H) :
    ((coindMap φ f) x) h = f (x h) := rfl

variable {k : Type*} [CommSemiring k] [Module k A] [Module k B] in
/-- Given a monoid homomorphism `φ : G →* H`, an `H`-representation `B`, and a `G`-representation
`A`, there is a `k`-linear equivalence between the `G`-representation morphisms `res φ B ⟶ A` and
the `H`-representation morphisms `B ⟶ coind φ A`. -/
@[simps]
def resCoindHomEquiv {ρ : Representation k G B} {τ : Representation k H A} :
    IntertwiningMap (τ.comp φ) ρ ≃ₗ[k] τ.IntertwiningMap (coind φ ρ) where
  toFun := coind.lift
  invFun := coind.evalOne
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp [IntertwiningMap.isIntertwining]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Representation

namespace Rep

open CategoryTheory Finsupp

variable {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Monoid G] [Monoid H]
  (φ : G →* H) (A : Rep k G)

section Coind

/--
If `φ : G →* H` and  `A : Rep k G` then `coind φ A` is the coinduction of `A` along `φ`,
defined by letting `H` act on the `G`-equivariant functions `H → A` by `(h • f) h₁ := f (h₁ * h)`.
-/
abbrev coind : Rep k H := Rep.of (Representation.coind φ A.ρ)

/-- Given a monoid morphism `φ : G →* H` and a morphism of `G`-representations `f : A ⟶ B`, there
is a natural `H`-representation morphism `coind φ A ⟶ coind φ B`, given by postcomposition by
`f`. -/
abbrev coindMap {A B : Rep k G} (f : A ⟶ B) : coind φ A ⟶ coind φ B :=
  ofHom <| Representation.coindMap φ f.hom

variable (k) in
/-- Given a monoid homomorphism `φ : G →* H`, this is the functor sending a `G`-representation `A`
to the coinduced `H`-representation `coind φ A`, with action on maps given by postcomposition. -/
@[implicit_reducible, simps obj map]
def coindFunctor : Rep.{t} k G ⥤ Rep k H where
  obj A := coind φ A
  map f := coindMap φ f

instance {G : Type v'} [Group G] (S : Subgroup G) :
    (coindFunctor k S.subtype).PreservesEpimorphisms where
  preserves {X Y} f := (epi_iff_surjective _).2 fun y => by
    let := QuotientGroup.rightRel S
    choose! s hs using (Rep.epi_iff_surjective f).1 ‹_›
    choose! i hi using Quotient.mk'_surjective (α := G)
    let γ (g : G) : S := ⟨g * (i (Quotient.mk' g))⁻¹,
      (QuotientGroup.rightRel_apply.1 (Quotient.eq'.1 (hi (Quotient.mk' g))))⟩
    have hmk (s : S) (g : G) : Quotient.mk' (s.val * g) = Quotient.mk' g :=
      Quotient.eq'.2 (QuotientGroup.rightRel_apply.2 (by simp))
    have hγ (s : S) (g : G) : γ (s.val * g) = s * γ g := by ext; simp [mul_assoc, γ, hmk]
    let x (g : G) : X := X.ρ (γ g) (s (y.val (i (Quotient.mk' g))))
    refine ⟨⟨x, fun _ _ => ?_⟩, Subtype.ext <| funext fun g => ?_⟩
    · simp [x, ← mul_apply_eq_comp, ← map_mul, hmk, hγ]
    · simp [x, hom_comm_apply, hs, ← y.property (γ g), γ]

end Coind
section Coind'

/--
If `φ : G →* H` and `A : Rep k G` then `coind' φ A`, the coinduction of `A` along `φ`,
is defined as an `H`-action on `Hom_{k[G]}(k[H], A)`. If `f : k[H] → A` is `G`-equivariant
then `(h • f) (r • h₁) := r • f (h₁ * h)`, where `r : k`.
-/
@[simps]
noncomputable def _root_.Representation.coind' :
    Representation k H (res φ (leftRegular k H) ⟶ A) where
  toFun h :=
  { toFun f := (resFunctor φ).map ((leftRegularHomEquiv (leftRegular k H)).symm.toLinearMap
      (.single h 1)) ≫ f
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by
    ext
    simp [homEquiv]
  map_mul' _ _ := by
    ext
    simp [homEquiv, mul_assoc]

/--
If `φ : G →* H` and `A : Rep k G` then `coind' φ A`, the coinduction of `A` along `φ`,
is defined as an `H`-action on `Hom_{k[G]}(k[H], A)`. If `f : k[H] → A` is `G`-equivariant
then `(h • f) (r • h₁) := r • f (h₁ * h)`, where `r : k`.
-/
noncomputable abbrev coind' : Rep k H := Rep.of (Representation.coind' φ A)

variable {A} in
@[ext]
lemma coind'_ext {f g : coind' φ A} (hfg : ∀ h, f.hom.toLinearMap (.single h 1) =
    g.hom.toLinearMap (.single h 1)) : f = g :=
  Rep.hom_ext <| by ext h; simpa using hfg h

/-- Given a monoid morphism `φ : G →* H` and a morphism of `G`-representations `f : A ⟶ B`, there
is a natural `H`-representation morphism `coind' φ A ⟶ coind' φ B`, given by postcomposition
by `f`. -/
noncomputable def coindMap' {A B : Rep k G} (f : A ⟶ B) : coind' φ A ⟶ coind' φ B := Rep.ofHom
  { __ := Linear.rightComp k _ f
    isIntertwining' h := by ext; simp }

variable (k) in
/-- Given a monoid homomorphism `φ : G →* H`, this is the functor sending a `G`-representation `A`
to the coinduced `H`-representation `coind' φ A`, with action on maps given by postcomposition. -/
@[implicit_reducible, simps obj map]
noncomputable def coindFunctor' : Rep k G ⥤ Rep k H where
  obj A := coind' φ A
  map f := coindMap' φ f

end Coind'
noncomputable section CoindIso

/-- If `φ : G →* H` and `A : Rep k G` then the `k`-submodule of functions `f : H → A`
such that for all `g : G`, `h : H`, `f (φ g * h) = A.ρ g (f h)`, is `k`-linearly equivalent
to the `G`-representation morphisms `k[H] ⟶ A`. -/
@[simps]
noncomputable def coindVEquiv :
    A.ρ.coindV φ ≃ₗ[k] (res φ (leftRegular k H) ⟶ A) where
  toFun f := Rep.ofHom ⟨linearCombination _ f.val ∘ₗ (MonoidAlgebra.coeffLinearEquiv _).toLinearMap,
    fun g ↦ by dsimp; ext; simp [f.property g]⟩
  map_add' _ _ := coind'_ext φ <| by simp [Rep.add_hom]
  map_smul' _ _ := coind'_ext φ <| by simp [smul_hom]
  invFun f := ⟨fun h ↦ f.hom.toLinearMap (.single h 1), fun g h ↦ by
    simpa using (hom_comm_apply f g (.single h 1))⟩
  left_inv x := by simp
  right_inv x := coind'_ext φ fun _ => by simp

/-- `coind φ A` and `coind' φ A` are isomorphic representations, with the underlying
`k`-linear equivalence given by `coindVEquiv`. -/
noncomputable def coindIso : coind φ A ≅ coind' φ A :=
  Rep.mkIso <| .mk (coindVEquiv φ A) fun h => by ext; simp [homEquiv]

/-- Given a monoid homomorphism `φ : G →* H`, the coinduction functors `Rep k G ⥤ Rep k H` given by
`coindFunctor k φ` and `coindFunctor' k φ` are naturally isomorphic, with isomorphism on objects
given by `coindIso φ`. -/
@[simps!]
noncomputable def coindFunctorIso : coindFunctor k φ ≅ coindFunctor' k φ :=
  NatIso.ofComponents (coindIso φ) fun _ => by
    ext
    exact coind'_ext _ fun _ ↦ by simp [coindIso, coindMap']

end CoindIso

section Adjunction

open Representation

/-- The morphism induced by the adjunction between `res φ` and `coind φ` sending a morphism
  `f : res φ B ⟶ A` to the morphism `B ⟶ coind φ A` given by the underlying linear map sending
  `b : B.V` to the function sending `h : H` to `f ((B.ρ h) b)`. -/
@[deprecated "use `coind.lift` or `resCoindHomEquiv` instead" (since := "2026-09-27")]
def resCoindToHom (B : Rep k H) (A : Rep k G) (f : res φ B ⟶ A) : B ⟶ (coind φ A) :=
  Rep.ofHom (coind.lift f.hom)

@[deprecated "use `coind.lift` or `resCoindHomEquiv` instead" (since := "2026-09-27")]
lemma resCoindToHom_hom_apply_coe (B : Rep k H) (A : Rep k G) (f : res φ B ⟶ A) (c : B.V) (i : H) :
    (resCoindToHom φ B A f).hom c i = (Hom.hom f) ((B.ρ i) c) := rfl

attribute [pp_with_univ] Rep coind

/-- Given a monoid homomorphism `φ : G →* H`, an `H`-representation `B`, and a `G`-representation
`A`, there is a `k`-linear equivalence between the `G`-representation morphisms `res φ B ⟶ A` and
the `H`-representation morphisms `B ⟶ coind φ A`.

Note `Rep.resCoindHomEquiv.{t, u, v, w}` has the property that
even with all inputs explicitly given, the first universe cannot be synthesized.
-/
@[pp_with_univ]
def resCoindHomEquiv (B : Rep.{max w t} k H) (A : Rep.{max w t} k G) :
    (res φ B ⟶ A) ≃ₗ[k] (B ⟶ coind φ A) :=
  (homLinearEquiv _ _).trans <| A.ρ.resCoindHomEquiv.trans (homLinearEquiv B (coind φ A)).symm

@[deprecated "use `resCoindHomEquiv_apply_hom` instead" (since := "2026-09-27")]
lemma resCoindHomEquiv_apply (B : Rep.{max w t} k H) (A : Rep.{max w t} k G)
    (f : res φ B ⟶ A) :
    resCoindHomEquiv φ B A f = ofHom (Representation.coind.lift f.hom) := rfl

@[deprecated "use `resCoindHomEquiv_symm_apply_hom` instead" (since := "2026-09-27")]
lemma resCoindHomEquiv_symm_apply (B : Rep.{max w t} k H) (A : Rep.{max w t} k G)
    (f : B ⟶ coind φ A) :
    (resCoindHomEquiv φ B A).symm f = ofHom (Representation.coind.evalOne f.hom) := rfl

@[simp]
lemma resCoindHomEquiv_apply_hom (B : Rep.{max w t} k H) (A : Rep.{max w t} k G)
    (f : res φ B ⟶ A) :
    (resCoindHomEquiv φ B A f).hom = Representation.coind.lift f.hom := rfl

@[simp]
lemma resCoindHomEquiv_symm_apply_hom (B : Rep.{max w t} k H) (A : Rep.{max w t} k G)
    (f : B ⟶ coind φ A) :
    ((resCoindHomEquiv φ B A).symm f).hom = Representation.coind.evalOne f.hom := rfl

variable (k) in
/-- Given a monoid homomorphism `φ : G →* H`, the coinduction functor `Rep k G ⥤ Rep k H` is right
adjoint to the restriction functor along `φ`. -/
def resCoindAdjunction : resFunctor.{max w t} φ ⊣ coindFunctor k φ :=
  Adjunction.mkOfHomEquiv {
    homEquiv X Y := (resCoindHomEquiv φ X Y).toEquiv
    homEquiv_naturality_left_symm := by intros; rfl
    homEquiv_naturality_right := by intros; ext; rfl }

@[simp]
lemma resCoindAdjunction_homEquiv :
    (resCoindAdjunction k φ).homEquiv = fun B A => (resCoindHomEquiv φ B A).toEquiv :=
  Adjunction.mkOfHomEquiv_homEquiv _

@[simp]
lemma resCoindAdjunction_unit_app_hom_toLinearMap (B : Rep.{max w t} k H) :
    ((resCoindAdjunction k φ).unit.app B).hom.toLinearMap = (coind.unit φ B.ρ).toLinearMap := rfl

@[simp]
lemma resCoindAdjunction_counit_app_hom_toLinearMap (A : Rep.{max w t} k G) :
    ((resCoindAdjunction k φ).counit.app A).hom.toLinearMap = (coind.counit φ _).toLinearMap := rfl

instance : (coindFunctor.{max w t} k φ).IsRightAdjoint :=
  (resCoindAdjunction k φ).isRightAdjoint

instance : (resFunctor.{max w t} (k := k) φ).IsLeftAdjoint :=
  (resCoindAdjunction k φ).isLeftAdjoint

instance {G : Type w} [Group G] (S : Subgroup G) :
    (resFunctor.{max w t} (k := k) S.subtype).PreservesProjectiveObjects :=
  (resFunctor S.subtype).preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (resCoindAdjunction k S.subtype)

end Adjunction
end Rep
