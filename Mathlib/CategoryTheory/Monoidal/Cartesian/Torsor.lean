/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

/-!
# Torsors in a cartesian monoidal category

A module object `X` over a monoid object `M` is a torsor for the topology
`J` if `M` acts simply transitively on `X` and `X ⟶ 𝟙_ C` is a `J`-cover. The latter holds if and
only if `X` is trivial on some `J`-cover, see `ModObj.isTorsor_iff_exists_coversTop`.

Here `M` and `X` are objects of the site `C` itself and not sheaves on `C`. For `C = Over S` with
`S` a scheme, this is the notion of
[Stacks, Tag 049A](https://stacks.math.columbia.edu/tag/049A).

Torsors in the category of `J`-sheaves, as in
[Stacks, Tag 03AH](https://stacks.math.columbia.edu/tag/03AH) or
{cite "giraud1971"}[Giraud 1971], are obtained by applying the definition to the category of sheaves
of types, equipped with the canonical topology. If `J` is subcanonical, `X` is a torsor for `J` if
and only if the sheaf represented by `X` is a torsor in this sense.

## TODO

- Show the comparison with torsors in the category of sheaves.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.ModObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {M : C} [MonObj M] {X Y : C} [ModObj M Y] [ModObj M X]
  {G : C} [GrpObj G] [ModObj G X]

attribute [local instance] ModObj.regular

open Limits

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

variable (J : GrothendieckTopology C)

/-- An additive homogeneous module object is trivial over `U : C`, if there exists a morphism
`U ⟶ X`. This is equivalent to `M ⊗ U` and `X ⊗ U` being isomorphic, see
`AddModObj.isTrivialOver_iff_nonempty_iso`. -/
@[mk_iff]
class _root_.CategoryTheory.AddModObj.IsTrivialOver (M : C) [AddMonObj M] (X : C) [AddModObj M X]
    (U : C) [AddModObj.IsHomogeneous M X] where
  nonempty_hom : Nonempty (U ⟶ X)

/-- A homogeneous module object is trivial over `U : C`, if there exists a morphism `U ⟶ X`.
This is equivalent to `M ⊗ U` and `X ⊗ U` being isomorphic, see
`ModObj.isTrivialOver_iff_nonempty_iso`. -/
@[mk_iff, to_additive existing]
class IsTrivialOver (M : C) [MonObj M] (X : C) [ModObj M X] (U : C) [IsHomogeneous M X] where
  nonempty_hom : Nonempty (U ⟶ X)

@[to_additive]
lemma isTrivialOver_iff_isSplitEpi [IsHomogeneous M X] (U : C) :
    IsTrivialOver M X U ↔ IsSplitEpi (snd X U) :=
  ⟨fun h ↦ ⟨⟨⟨lift h.nonempty_hom.some (𝟙 _), by simp⟩⟩⟩, fun ⟨h⟩ ↦ ⟨⟨h.some.section_ ≫ fst _ _⟩⟩⟩

/-- An additive module object `X` over an additive monoid object `M` is an additive torsor for the
Grothendieck topology `J`, if `M` acts simply transitively on `X` and `X ⟶ 𝟙_ C` is a `J`-cover.
Note that `M` and `X` are objects of `C` and not sheaves on `C`. -/
class _root_.CategoryTheory.AddModObj.IsAddTorsor (J : GrothendieckTopology C) (M : C) [AddMonObj M]
    (X : C) [AddModObj M X] : Prop where
  isHomogeneous : AddModObj.IsHomogeneous M X := by infer_instance
  generate_mem : Sieve.generate (Presieve.singleton (toUnit X)) ∈ J (𝟙_ C)

/-- A module object `X` over a monoid object `M` is a torsor for the Grothendieck topology `J`,
if `M` acts simply transitively on `X` and `X ⟶ 𝟙_ C` is a `J`-cover.
Note that `M` and `X` are objects of `C` and not sheaves on `C`. -/
@[to_additive existing]
class IsTorsor (J : GrothendieckTopology C) (M : C) [MonObj M] (X : C) [ModObj M X] : Prop where
  isHomogeneous : IsHomogeneous M X := by infer_instance
  generate_mem : Sieve.generate (Presieve.singleton (toUnit X)) ∈ J (𝟙_ C)

variable {J} in
@[to_additive]
lemma IsTorsor.of_coversTop [IsHomogeneous M X] {I : Type*} {U : I → C} (hU : J.CoversTop U)
    (h : ∀ i, IsTrivialOver M X (U i)) : IsTorsor J M X where
  generate_mem := by
    refine J.superset_covering ?_ (hU (𝟙_ C))
    rintro V f ⟨i, ⟨g⟩⟩
    exact ⟨X, g ≫ (h i).nonempty_hom.some, toUnit X, ⟨⟩, toUnit_unique _ _⟩

@[to_additive]
lemma isTorsor_iff_exists_coversTop [IsHomogeneous M X] :
    IsTorsor J M X ↔
      ∃ (I : Type w) (U : I → C), J.CoversTop U ∧ ∀ i, IsTrivialOver M X (U i) := by
  refine ⟨fun h ↦ ⟨PUnit, fun _ ↦ X, ?_, fun _ ↦ ⟨⟨𝟙 X⟩⟩⟩, fun ⟨_, _, hU, h⟩ ↦ .of_coversTop hU h⟩
  rw [J.coversTop_iff_of_isTerminal _ isTerminalTensorUnit]
  refine J.superset_covering ?_ h.generate_mem
  rintro V f ⟨_, g, _, ⟨⟩, _⟩
  exact ⟨⟨⟩, ⟨g⟩⟩

@[to_additive]
instance : IsTorsor J G G where
  generate_mem := by
    have : IsSplitEpi (toUnit G) := ⟨⟨η, toUnit_unique _ _⟩⟩
    rw [Sieve.generate_of_contains_isSplitEpi (toUnit G) ⟨⟩]
    exact J.top_mem _

variable (M) in
/-- A morphism `s : U ⟶ X` trivializes a homogeneous module object over `U`, i.e.,
`X ⊗ U` is isomorphic to `M ⊗ U`.
This corresponds to `X` being the trivial torsor when restricted to `Over U`. -/
@[to_additive /-- A morphism `s : U ⟶ X` trivializes an additive homogeneous module object over
`U`, i.e., `X ⊗ U` is isomorphic to `M ⊗ U`. This corresponds to `X` being the trivial torsor when
restricted to `Over U`. -/]
noncomputable def isoTensorOfHom {U : C} (s : U ⟶ X) [IsHomogeneous M X] : M ⊗ U ≅ X ⊗ U where
  hom := lift (𝟙 _ ⊗ₘ s) (snd _ _) ≫ γ[M, X] ▷ U
  inv := lift (𝟙 _ ⊗ₘ s) (snd _ _) ≫ inv (leftSMul M X) ▷ U ≫ fst _ _ ▷ U
  hom_inv_id := by
    have : (lift (𝟙 M ⊗ₘ s) (snd M U) ≫ γ[M, X] ▷ U) ≫ lift (𝟙 X ⊗ₘ s) (snd X U) =
        lift (𝟙 M ⊗ₘ s) (snd _ _) ≫ leftSMul M X ▷ U := by
      ext <;> simp
    rw [Category.assoc, reassoc_of% this]
    simp
  inv_hom_id := by
    have h1 :
        lift (𝟙 X ⊗ₘ s) (snd X U) ≫ inv (leftSMul M X) ▷ U ≫ fst M X ▷ U ≫
          lift (𝟙 M ⊗ₘ s) (snd M U) =
          lift (𝟙 X ⊗ₘ s) (snd X U) ≫ inv (leftSMul M X) ▷ U := by
      ext <;> simp
    have h2 : inv (leftSMul M X) ≫ γ[M, X] = fst X X := by simp
    simp only [Category.assoc, reassoc_of% h1]
    simp [h2]

@[to_additive (attr := reassoc (attr := simp))]
lemma isoTensorOfHom_hom_fst {U : C} (s : U ⟶ X) [IsHomogeneous M X] :
    (isoTensorOfHom M s).hom ≫ fst _ _ = _ ◁ s ≫ γ[M, X] := by
  simp [isoTensorOfHom]

@[to_additive (attr := reassoc (attr := simp))]
lemma isoTensorOfHom_hom_snd {U : C} (s : U ⟶ X) [IsHomogeneous M X] :
    (isoTensorOfHom M s).hom ≫ snd _ _ = snd _ _ := by
  simp [isoTensorOfHom]

@[to_additive (attr := reassoc (attr := simp))]
lemma isoTensorOfHom_inv_snd {U : C} (s : U ⟶ X) [IsHomogeneous M X] :
    (isoTensorOfHom M s).inv ≫ snd _ _ = snd _ _ := by
  simp [isoTensorOfHom]

/-- `isoTensorOfHom` is a module object homomorphism in `Over U`. To avoid passing
to `Over U`, we state this as an equality of morphisms in `C`. -/
@[to_additive (attr := reassoc)
/-- `isoTensorOfHom` is an additive module object homomorphism in `Over U`. To avoid passing
to `Over U`, we state this as an equality of morphisms in `C`. -/]
lemma smul_isoTensorOfHom_hom {U : C} (s : U ⟶ X) [IsHomogeneous M X] :
    μ ▷ U ≫ (isoTensorOfHom M s).hom =
      (α_ _ _ _).hom ≫ M ◁ (isoTensorOfHom M s).hom ≫ (α_ _ _ _).inv ≫ γ[M, X] ▷ U := by
  ext
  · have : M ◁ M ◁ s ≫ M ◁ γ[M, X] =
        M ◁ lift (M ◁ s ≫ γ[M, X]) (snd M U) ≫ (α_ M X U).inv ≫ fst (M ⊗ X) U := by
      ext <;> simp
    simp [isoTensorOfHom, ← whisker_exchange_assoc, reassoc_of% this]
  · simp

variable (M) in
/-- If `X` is homogeneous over `M`, any morphism `𝟙_ C ⟶ X` induces an isomorphism `M ≅ X`. This
is compatible with the module structure. -/
@[to_additive
/-- If `X` is homogeneous over `M`, any morphism `𝟙_ C ⟶ X` induces an isomorphism `M ≅ X`. This
is compatible with the additive module structure. -/]
noncomputable def isoOfHom (s : 𝟙_ C ⟶ X) [IsHomogeneous M X] : M ≅ X :=
  (ρ_ _).symm ≪≫ isoTensorOfHom M s ≪≫ ρ_ _

@[to_additive]
instance (s : 𝟙_ C ⟶ X) [IsHomogeneous M X] :
    IsModHom M (isoOfHom M s).hom where
  smul_hom := by
    have : μ ≫ (ρ_ M).inv = (ρ_ _).inv ≫ μ ▷ 𝟙_ C := by simp
    dsimp [isoOfHom]
    simp only [reassoc_of% this, smul_isoTensorOfHom_hom_assoc]
    simp

@[to_additive]
lemma isTrivialOver_iff_nonempty_iso [IsHomogeneous M X] (U : C) :
    IsTrivialOver M X U ↔ Nonempty (M ⊗ U ≅ X ⊗ U) :=
  ⟨fun h ↦ ⟨isoTensorOfHom _ h.nonempty_hom.some⟩,
    fun ⟨u⟩ ↦ ⟨⟨lift (toUnit _ ≫ η) (𝟙 _) ≫ u.hom ≫ fst _ _⟩⟩⟩

end CategoryTheory.ModObj
