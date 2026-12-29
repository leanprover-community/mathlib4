/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, Richard Hill
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RepresentationTheory.Continuous.Basic

/-!
# Topological representations

This file defines the category `TopRep k G` of topological representations of a monoid `G` over a
topological ring `k`, and shows that it is equivalent to the category `Action (TopModuleCat k) G`.

For a topological group `G` we define the invariants functor `TopRep.invariantsFunctor`, the
coinduction functor `TopRep.coind₁Functor`, the restriction functor `TopRep.resFunctor` along a
group homomorphism `φ : H →* G` (acting on morphisms by `TopRep.resMap φ`), the morphism
`TopRep.invariantsResMap φ f` between invariant submodules induced by a morphism
`f : res φ X ⟶ Y`, and the natural transformation `TopRep.invariantsResNatTrans φ` given by the
restriction maps `TopRep.invariantsRes φ`.

For a normal subgroup `N` of a group `G` we define the functor
`TopRep.relInvariantsFunctor k N : TopRep k G ⥤ TopRep k (G ⧸ N)` taking a representation to its
`N`-invariants, and the natural transformation `TopRep.inflι k N` whose components are the
inclusions of the `N`-invariants, regarded as `G`-representations by restriction along the quotient
map `G → G ⧸ N`.

The category `TopRep k G` has colimits, constructed from colimits of the underlying
topological modules.
-/

@[expose] public section

universe w u v

/-- The category of topological representations of a monoid `G` over a topological ring `k`, and
their morphisms. -/
structure TopRep (k : Type u) (G : Type v) [Ring k] [TopologicalSpace k] [Monoid G] where
  _mkInternal ::
  /-- the underlying type of an object in `TopRep k G` -/
  V : Type w
  [hV1 : AddCommGroup V]
  [hV2 : Module k V]
  [hV3 : TopologicalSpace V]
  [hV4 : IsTopologicalAddGroup V]
  [hV5 : ContinuousSMul k V]
  /-- the underlying continuous representation of an object in `TopRep k G` -/
  ρ : ContRepresentation k G V

namespace TopRep

variable {k : Type u} {G : Type v} {X Y : Type w} [TopologicalSpace k] [Ring k]
  [Monoid G] [AddCommGroup X] [Module k X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul k X] [AddCommGroup Y] [Module k Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul k Y] {ρ : ContRepresentation k G X}
  {σ : ContRepresentation k G Y}

open ContRepresentation CategoryTheory

attribute [instance] hV1 hV2 hV3 hV4 hV5

initialize_simps_projections TopRep (-hV1, -hV2)

instance : CoeSort (TopRep k G) (Type w) := ⟨TopRep.V⟩

attribute [coe] V

variable (ρ) in
/-- The object in the category of topological representations associated to a type equipped with a
continuous representation. This is the preferred way to construct a term of `TopRep k G`. -/
abbrev of : TopRep k G := ⟨X, ρ⟩

variable (X ρ) in
lemma of_V : (of ρ).V = X := by with_reducible rfl

variable (X ρ) in
lemma of_ρ : (of ρ).ρ = ρ := by with_reducible rfl

/-- The type of morphisms in `TopRep k G`. -/
@[ext]
structure Hom (A B : TopRep k G) where
  _mkInternal ::
  /-- The underlying `G`-equivariant linear map. -/
  hom' : A.ρ →ⁱL B.ρ

variable (A B C : TopRep.{w} k G)

instance : Category (TopRep.{w} k G) where
  Hom A B := Hom A B
  id A := ⟨.id (π₁ := A.ρ)⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory (TopRep.{w} k G) (fun A B ↦ A.ρ →ⁱL B.ρ) where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

variable {A B} in
/-- Turn a morphism in `TopRep` back into an `IntertwiningMap`. -/
abbrev Hom.hom (f : Hom A B) := ConcreteCategory.hom (C := TopRep k G) f

variable {A B} in
/-- Typecheck an `IntertwiningMap` as a morphism in `TopRep`. -/
abbrev ofHom (f : ρ →ⁱL σ) : of ρ ⟶ of σ :=
  ConcreteCategory.ofHom (C := TopRep.{w} k G) f

@[simp] lemma hom_ofHom (f : ρ →ⁱL σ) : (ofHom f).hom = f := rfl

@[simp] lemma ofHom_hom (f : A ⟶ B) : ofHom f.hom = f := rfl

@[simp]
lemma ofHom_comp {Z : Type w} [AddCommGroup Z] [Module k Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul k Z] {τ : ContRepresentation k G Z}
    (f : ρ →ⁱL σ) (g : σ →ⁱL τ) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

variable {A B} in
/-- The morphism of topological modules underlying a morphism in `TopRep k G`. -/
abbrev Hom.toTopModuleCatHom (f : Hom A B) :
    TopModuleCat.of k A ⟶ TopModuleCat.of k B :=
  TopModuleCat.ofHom f.hom.toContinuousLinearMap

/-
The results below duplicate the `ConcreteCategory` simp lemmas, but we can keep them for `dsimp`.
-/
@[simp] lemma hom_id : (𝟙 A : A ⟶ A).hom = .id (π₁ := A.ρ) := rfl

/- Provided for rewriting. -/
lemma id_apply (a : A) : (𝟙 A : A ⟶ A) a = a := rfl

@[simp] lemma hom_comp (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/- Provided for rewriting. -/
variable {A B C} in
lemma comp_apply (f : A ⟶ B) (g : B ⟶ C) (a : A) : (f ≫ g) a = g (f a) := rfl

variable {A B} in
@[ext] lemma hom_ext {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g := Hom.ext hf

variable {A B} in
lemma hom_comm_apply (f : A ⟶ B) (g : G) (a : A) : f.hom (A.ρ g a) = B.ρ g (f.hom a) := by
  simpa using! congr($(f.hom.isIntertwining' g) a)

instance : AddCommGroup (A ⟶ B) := fast_instance% ConcreteCategory.homEquiv.addCommGroup

@[simp] lemma hom_zero : (0 : A ⟶ B).hom = 0 := rfl

lemma hom_add (f g : A ⟶ B) : (f + g).hom = f.hom + g.hom := rfl

lemma hom_sub (f g : A ⟶ B) : (f - g).hom = f.hom - g.hom := rfl

lemma ofHom_add (f g : ρ →ⁱL σ) : ofHom (f + g) = ofHom f + ofHom g := rfl

lemma ofHom_sub (f g : ρ →ⁱL σ) : ofHom (f - g) = ofHom f - ofHom g := rfl

lemma comp_add (f : A ⟶ B) (g h : B ⟶ C) : f ≫ (g + h) = f ≫ g + f ≫ h := by
  ext : 1; simp [hom_add, ContIntertwiningMap.add_comp]

@[deprecated (since := "2026-11-23")] alias comp_add' := TopRep.comp_add

lemma add_comp (f g : A ⟶ B) (h : B ⟶ C) : (f + g) ≫ h = f ≫ h + g ≫ h := by
  ext : 1; simp [hom_add, ContIntertwiningMap.comp_add]

@[deprecated (since := "2026-11-23")] alias add_comp' := TopRep.add_comp

instance : Preadditive (TopRep k G) where
  homGroup := inferInstance
  add_comp := TopRep.add_comp
  comp_add := TopRep.comp_add

section Linear

variable {k : Type u} {G : Type v} {X Y : Type w} [TopologicalSpace k] [CommRing k]
  [Monoid G] [AddCommGroup X] [Module k X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul k X] [AddCommGroup Y] [Module k Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul k Y] {ρ : ContRepresentation k G X}
  {σ : ContRepresentation k G Y} {A B C : TopRep k G}

instance : Module k (A ⟶ B) := fast_instance%
  { ConcreteCategory.homEquiv (X := A) with
    map_add' := hom_add A B : (A ⟶ B) ≃+ (A.ρ →ⁱL B.ρ) }.module k

lemma hom_smul (r : k) (f : A ⟶ B) : (r • f).hom = r • f.hom := rfl

lemma ofHom_smul (r : k) (f : ρ →ⁱL σ) : ofHom (r • f) = r • ofHom f := rfl

variable (A B C) in
lemma smul_comp (r : k) (f : A ⟶ B) (g : B ⟶ C) : (r • f) ≫ g = r • (f ≫ g) := by
  ext; simp [hom_smul, ContIntertwiningMap.comp_smul]

@[deprecated (since := "2026-11-23")] alias smul_comp' := TopRep.smul_comp

variable (A B C) in
lemma comp_smul (f : A ⟶ B) (r : k) (g : B ⟶ C) : f ≫ (r • g) = r • (f ≫ g) := by
  ext; simp [hom_smul, ContIntertwiningMap.smul_comp]

@[deprecated (since := "2026-11-23")] alias comp_smul' := TopRep.comp_smul

instance : CategoryTheory.Linear k (TopRep k G) where
  homModule := inferInstance
  smul_comp := smul_comp
  comp_smul := comp_smul

end Linear

section equivAction

/-- The functor sending a topological representation to the corresponding object in
`Action (TopModuleCat k) G`. -/
def toActionTopModFunc : TopRep k G ⥤ Action (TopModuleCat k) G where
  obj X := ⟨.of k X.V, (TopModuleCat.endRingEquiv (.of k X.V)).symm.toMonoidHom.comp X.ρ⟩
  map f := ⟨f.toTopModuleCatHom, fun g => by
    ext1; simp [TopModuleCat.endRingEquiv, f.hom.isIntertwining' g]⟩

/-- The functor sending an object in `Action (TopModuleCat k) G` to the corresponding topological
representation. -/
def fromActionTopModFunc : Action (TopModuleCat.{w} k) G ⥤ TopRep k G where
  obj X := .of <| .ofMonoidHom <| (TopModuleCat.endRingEquiv X.V).toMonoidHom.comp X.ρ
  map {X Y} f := ofHom ⟨f.hom.hom, fun g ↦ by
    simpa [← toMonoidHom_apply] using congr(TopModuleCat.Hom.hom $(f.comm g))⟩

/-- The unit isomorphism of the equivalence `TopRepIsoActionTop`. -/
def toActionFromAction (X : TopRep.{w} k G) :
    fromActionTopModFunc.obj (toActionTopModFunc.obj X) ≅ X where
  hom := ofHom ⟨ContinuousLinearMap.id k X.V, fun _ ↦ rfl⟩
  inv := ofHom ⟨ContinuousLinearMap.id k X.V, fun _ ↦ rfl⟩

/-- The counit isomorphism of the equivalence `TopRepIsoActionTop`. -/
def fromActionToAction (X : Action (TopModuleCat.{w} k) G) :
    toActionTopModFunc.obj (fromActionTopModFunc.obj X) ≅ X where
  hom := ⟨𝟙 _, fun _ ↦ rfl⟩
  inv := ⟨𝟙 _, fun _ ↦ rfl⟩

/-- The equivalence of categories between `TopRep k G` and `Action (TopModuleCat k) G`. -/
def TopRepEquivActionTop : TopRep.{w} k G ≌ Action (TopModuleCat.{w} k) G where
  functor := toActionTopModFunc
  inverse := fromActionTopModFunc
  unitIso := NatIso.ofComponents toActionFromAction
  counitIso := NatIso.ofComponents fromActionToAction

instance : (toActionTopModFunc (k := k) (G := G)).IsEquivalence :=
  TopRepEquivActionTop (k := k) (G := G).isEquivalence_functor

instance : (fromActionTopModFunc (k := k) (G := G)).IsEquivalence :=
  TopRepEquivActionTop (k := k) (G := G).isEquivalence_inverse

end equivAction

variable {G : Type v} [Group G]

/-- The `G`-invariant topologicalsubmodule of a topological representation. -/
abbrev invariants (X : TopRep k G) : TopModuleCat k := .of k X.ρ.invariants

/-- The map between invariant submodules induced by a morphism of topological representations. -/
@[implicit_reducible]
def invariantsMap {X Y : TopRep k G} (f : X ⟶ Y) : X.invariants ⟶ Y.invariants :=
  TopModuleCat.ofHom f.hom.mapInvariants

@[simp]
lemma invariantsMap_hom {X Y : TopRep k G} (f : X ⟶ Y) :
    (invariantsMap f).hom = f.hom.mapInvariants := rfl

variable (k G) in
/-- The functor taking an `R`-linear `G`-representation to its `G`-invariant submodule. -/
abbrev invariantsFunctor : TopRep k G ⥤ TopModuleCat k where
  obj A := .of k A.ρ.invariants
  map f := invariantsMap f

@[simp]
lemma invariantsMap_id (X : TopRep k G) : invariantsMap (𝟙 X) = 𝟙 X.invariants := rfl

@[simp]
lemma invariantsMap_comp {X Y Z : TopRep k G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    invariantsMap (f ≫ g) = invariantsMap f ≫ invariantsMap g := rfl

instance : (invariantsFunctor k G).Additive where

instance {k : Type u} [CommRing k] [TopologicalSpace k] : (invariantsFunctor k G).Linear k where

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The top rep induced by the coinduced representation. -/
abbrev coind₁ (A : TopRep k G) : TopRep k G := of A.ρ.coind₁

variable (k G) in
/-- The functor taking a representation `rep` to the representation `C(G, rep)`.
The `G` action is defined by `g • f := x ↦ g • f (g⁻¹ * x)`. -/
abbrev coind₁Functor : TopRep k G ⥤ TopRep k G where
  obj := coind₁
  map φ := ofHom <| ContRepresentation.coind₁Map φ.hom

instance : (TopRep.coind₁Functor k G).Additive where

instance {k : Type u} [CommRing k] [TopologicalSpace k] : (coind₁Functor k G).Linear k where

/-- The constant function `rep ⟶ C(G, rep)` as a natural transformation. -/
@[implicit_reducible, simps]
def coind₁ι : 𝟭 (TopRep k G) ⟶ coind₁Functor k G where
  app rep := ofHom rep.ρ.coind₁ι

/-- The restriction of a topological representation along a monoid homomorphism. -/
abbrev res {H : Type*} [Monoid H] (φ : H →* G) (A : TopRep k G) : TopRep k H := of (A.ρ.restrict φ)

/-- The morphism `res φ A ⟶ res φ B` of topological `H`-representations induced by a morphism
`f : A ⟶ B` of topological `G`-representations and a monoid homomorphism `φ : H →* G`. This is the
action of `TopRep.resFunctor φ` on morphisms. -/
@[implicit_reducible]
def resMap {H : Type*} [Monoid H] (φ : H →* G) {A B : TopRep k G} (f : A ⟶ B) :
    res φ A ⟶ res φ B :=
  ofHom <| f.hom.restrict φ

/-- The functor taking a topological `G`-representation to a topological `H`-representation
along a monoid homomorphism `φ : H →* G`. -/
abbrev resFunctor {H : Type*} [Monoid H] (φ : H →* G) :
    TopRep k G ⥤ TopRep k H where
  obj := res φ
  map f := resMap φ f

instance {H : Type*} [Monoid H] (φ : H →* G) : (resFunctor (k := k) φ).Additive where

section invariantsResMap

variable {G H : Type*} [Group G]

@[simp]
lemma resMap_hom [Monoid H] (φ : H →* G) {A B : TopRep k G} (f : A ⟶ B) :
    (resMap φ f).hom = f.hom.restrict φ := rfl

@[simp]
lemma resMap_id [Monoid H] (φ : H →* G) (A : TopRep k G) : resMap φ (𝟙 A) = 𝟙 (res φ A) := rfl

@[simp]
lemma resMap_comp [Monoid H] (φ : H →* G) {A B C : TopRep k G} (f : A ⟶ B) (g : B ⟶ C) :
    resMap φ (f ≫ g) = resMap φ f ≫ resMap φ g := rfl

lemma resFunctor_map_hom [Monoid H] (φ : H →* G) {A B : TopRep k G} (f : A ⟶ B) :
    ((resFunctor φ).map f).hom = f.hom.restrict φ := rfl

variable [Group H]

/-- The morphism between invariant submodules induced by a morphism `res φ X ⟶ Y` of
topological `H`-representations, where `φ : H →* G` is a group homomorphism. -/
def invariantsResMap (φ : H →* G) {X : TopRep k G} {Y : TopRep k H} (f : res φ X ⟶ Y) :
    X.invariants ⟶ Y.invariants :=
  TopModuleCat.ofHom (f.hom.mapInvariantsOfRes φ)

lemma invariantsResMap_comp {X : TopRep k G} {Y Y' : TopRep k H} (φ : H →* G)
    (f : res φ X ⟶ Y) (g : Y ⟶ Y') :
    invariantsResMap φ (f ≫ g) = invariantsResMap φ f ≫ (invariantsFunctor k H).map g := rfl

lemma invariantsResMap_map_comp {X X' : TopRep k G} {Y : TopRep k H} (φ : H →* G)
    (f : X ⟶ X') (g : res φ X' ⟶ Y) :
    invariantsResMap φ ((resFunctor φ).map f ≫ g) =
      (invariantsFunctor k G).map f ≫ invariantsResMap φ g := rfl

/-- The restriction map `X.invariants ⟶ (X.res φ).invariants` between invariant submodules
along a group homomorphism `φ : H →* G`. -/
def invariantsRes (φ : H →* G) (X : TopRep k G) :
    X.invariants ⟶ (X.res φ).invariants :=
  TopModuleCat.ofHom (ContIntertwiningMap.mapInvariantsOfRes φ ContIntertwiningMap.id)

/-- The restriction maps `TopRep.invariantsRes φ` as a natural transformation
`invariantsFunctor k G ⟶ resFunctor φ ⋙ invariantsFunctor k H`. -/
@[simps]
def invariantsResNatTrans (φ : H →* G) :
    invariantsFunctor k G ⟶ resFunctor φ ⋙ invariantsFunctor k H where
  app := invariantsRes φ
  naturality _ _ _ := rfl

/-- `invariantsResMap φ f` is the restriction map `invariantsRes φ` followed by the functorial
map on invariants. -/
lemma invariantsResMap_eq (φ : H →* G) {X : TopRep k G} {Y : TopRep k H} (f : res φ X ⟶ Y) :
    invariantsResMap φ f = X.invariantsRes φ ≫ (invariantsFunctor k H).map f := rfl

/-- `invariantsRes` is the special case of `invariantsResMap` where the coefficient map is the
identity. -/
lemma invariantsResMap_id (φ : H →* G) {X : TopRep k G} :
    invariantsResMap φ (𝟙 (res φ X)) = X.invariantsRes φ := rfl

/-- Restricting along the identity homomorphism through the identity morphism is the identity. -/
@[simp]
lemma invariantsResMap_id_id (X : TopRep k G) :
    invariantsResMap (MonoidHom.id G) (𝟙 X) = 𝟙 X.invariants := rfl

/-- Restricting invariants along `φ.comp ψ` through `resMap ψ f ≫ g` is restricting
along `φ` through `f`, then along `ψ` through `g`. -/
lemma invariantsResMap_comp_map_comp {K : Type*} [Group K] (φ : H →* G) (ψ : K →* H)
    {X : TopRep k G} {Y : TopRep k H} {Z : TopRep k K} (f : res φ X ⟶ Y) (g : res ψ Y ⟶ Z) :
    invariantsResMap (φ.comp ψ) (resMap ψ f ≫ g) =
      invariantsResMap φ f ≫ invariantsResMap ψ g := rfl

end invariantsResMap

section relInvariants

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- The `G ⧸ N`-representation induced by a `G`-representation `A` on its `N`-invariants. -/
abbrev relInvariants (A : TopRep k G) : TopRep k (G ⧸ N) := TopRep.of (A.ρ.relInvariantsInfl N)

variable (k) in
/-- The functor `TopRep k G ⥤ TopRep k (G ⧸ N)` sending a topological representation of `G` to
the induced representation of `G ⧸ N` on its `N`-invariants. -/
@[implicit_reducible, simps]
def relInvariantsFunctor : TopRep k G ⥤ TopRep k (G ⧸ N) where
  obj A := A.relInvariants N
  map f := TopRep.ofHom (f.hom.mapRelInvariantsInfl N)

/-- The inclusion into `π` of the `N`-invariants of `π`, regarded as a `G`-representation by
restriction along the quotient map `G → G ⧸ N`. This is the component at `π` of `inflι`. -/
def inflιapp (π : TopRep k G) : res (QuotientGroup.mk' N) (π.relInvariants N) ⟶ π :=
  TopRep.ofHom {__ := Submodule.subtypeL _, isIntertwining' _ := rfl}

variable {N} in
@[simp] lemma inflιapp_apply {π : TopRep k G} (v : π.relInvariants N) :
    (inflιapp N π).hom v = v.val := rfl

variable (k) in
/-- The natural transformation whose component at a topological representation `π` of `G` is the
inclusion of the `N`-invariants of `π`, regarded as a `G`-representation by restriction along the
quotient map `G → G ⧸ N`. -/
def inflι : relInvariantsFunctor k N ⋙ resFunctor (QuotientGroup.mk' N) ⟶ 𝟭 (TopRep k G) where
  app := inflιapp N

end relInvariants

open CategoryTheory

variable (k : Type u) (G : Type v) [Ring k] [TopologicalSpace k] [Monoid G]

/-- The forgetful functor from topological representations to topological modules. -/
@[implicit_reducible, simps obj map]
def forgetTopModule : TopRep k G ⥤ TopModuleCat k where
  obj A := TopModuleCat.of k A
  map f := f.toTopModuleCatHom

instance : HasForget₂ (TopRep k G) (TopModuleCat k) where
    forget₂ := forgetTopModule k G

@[simp] lemma forget₂_obj (A : TopRep k G) :
    (forget₂ (TopRep k G) (TopModuleCat k)).obj A = TopModuleCat.of k A := rfl

@[simp] lemma forget₂_map {A B : TopRep k G} (f : A ⟶ B) :
    (forget₂ (TopRep k G) (TopModuleCat k)).map f = f.toTopModuleCatHom := rfl


open Limits

variable {J : Type w} [Category J] (F : J ⥤ TopRep.{w} k G)

/-- The action of an element of `G` on the underlying diagram of topological modules. -/
@[simps] def diagramAction (g : G) : F ⋙ (forget₂ (TopRep k G) (TopModuleCat k)) ⟶
    F ⋙ (forget₂ (TopRep k G) (TopModuleCat k)) where
  app j := TopModuleCat.ofHom ((F.obj j).ρ g)
  naturality i j f := by ext; simpa using ((F.map f).hom.isIntertwining g _).symm

@[simp] lemma diagramAction_one : diagramAction k G F 1 = 𝟙 _ := by
  ext; simp [ContinuousLinearMap.one_def]

@[simp] lemma diagramAction_mul (g h : G) :
    diagramAction k G F (g * h) = diagramAction k G F h ≫ diagramAction k G F g := by
  ext; simp [map_mul]

noncomputable section

/-- The endomorphism induced on the colimit by the action of an element of `G`. -/
def colimitAction (g : G) : colimit (F ⋙ (forget₂ (TopRep k G) (TopModuleCat k))) ⟶
    colimit (F ⋙ (forget₂ (TopRep k G) (TopModuleCat k))) :=
  colim.map (diagramAction k G F g)

@[simp] lemma colimitAction_one : colimitAction k G F 1 = 𝟙 _ := by
  simp [-colim_map, colimitAction, colim.map_id]

lemma colimitAction_mul (g h : G) : colimitAction k G F (g * h) =
    colimitAction k G F h ≫ colimitAction k G F g := by
  simp [-colim_map, colimitAction, diagramAction_mul]

@[reassoc] lemma colimit_ι_action (j : J) (g : G) :
    colimit.ι (F ⋙ (forget₂ (TopRep k G) (TopModuleCat k))) j ≫ colimitAction k G F g =
      (diagramAction k G F g).app j ≫
        colimit.ι (F ⋙ (forget₂ (TopRep k G) (TopModuleCat k))) j := by
  simp [colimitAction]

/-- The continuous representation on the colimit of the underlying diagram. -/
def colimitRepresentation :
    ContRepresentation k G
      (colimit (F := F ⋙ (forget₂ (TopRep k G) (TopModuleCat k))) : TopModuleCat k) where
  toMonoidHom.toFun g := (colimitAction k G F g).hom
  toMonoidHom.map_one' := by simp [ContinuousLinearMap.one_def]
  toMonoidHom.map_mul' g h := by simp [colimitAction_mul, ContinuousLinearMap.mul_def]

lemma colimitRepresentation_apply (g : G) :
    colimitRepresentation k G F g = (colimitAction k G F g).hom := by
  simp [← ContRepresentation.toMonoidHom_apply, colimitRepresentation]

@[simp] lemma colimitRepresentation_apply_apply (g : G)
    (x : (colimit (F := F ⋙ (forget₂ (TopRep k G) (TopModuleCat k))) : TopModuleCat k)) :
    colimitRepresentation k G F g x = (colim.map (diagramAction k G F g)) x := rfl

/-- The candidate colimit object of a diagram in `TopRep`. -/
@[reducible] def colimitObj : TopRep k G := TopRep.of (colimitRepresentation k G F)

/-- The canonical map from a diagram object to the candidate colimit. -/
def colimitι (j : J) : F.obj j ⟶ colimitObj k G F :=
  TopRep.ofHom ⟨(colimit.ι (F ⋙ (forget₂ (TopRep k G) (TopModuleCat k))) j).hom, fun g => by
    simpa [colimitRepresentation_apply] using
      congr($(colimit_ι_action k G F j g).hom).symm⟩

@[simp] lemma colimitι_apply (j : J) (x : F.obj j) :
    (colimitι k G F j).hom x =
      colimit.ι (F ⋙ (forget₂ (TopRep k G) (TopModuleCat k))) j x := rfl

/-- The cocone induced by the colimit of the underlying topological modules. -/
@[implicit_reducible] def colimitCocone : Cocone F where
  pt := colimitObj k G F
  ι.app j := colimitι k G F j
  ι.naturality i j f := by
    ext x
    simpa [colimitι_apply k G F] using
      congr($(colimit.w (F ⋙ (forget₂ (TopRep k G) (TopModuleCat k))) f) x)

lemma colimitDesc_action (s : Cocone F) (g : G) :
    colimitAction k G F g ≫
      colimit.desc _ (((forget₂ (TopRep k G) (TopModuleCat k))).mapCocone s) =
      colimit.desc _ (((forget₂ (TopRep k G) (TopModuleCat k))).mapCocone s) ≫
        TopModuleCat.ofHom (s.pt.ρ g) := colimit.hom_ext fun j ↦ by
  ext
  simp [colimit_ι_action_assoc, colimit.ι_desc, colimit.ι_desc_assoc,
    (s.ι.app j).hom.isIntertwining]

/-- The morphism from the candidate colimit to any cocone point. -/
def colimitDesc (s : Cocone F) : colimitObj k G F ⟶ s.pt :=
  TopRep.ofHom
    ⟨(colimit.desc _ (((forget₂ (TopRep k G) (TopModuleCat k))).mapCocone s)).hom,
    fun g => by
      simpa [colimitRepresentation_apply] using
        congr($(colimitDesc_action k G F s g).hom)⟩

@[simp] lemma colimitDesc_apply (s : Cocone F) (x : colimitObj k G F) :
    (colimitDesc k G F s).hom x =
      colimit.desc (F ⋙ (forget₂ (TopRep k G) (TopModuleCat k)))
        (((forget₂ (TopRep k G) (TopModuleCat k))).mapCocone s) x := rfl

@[simp] lemma colimitι_desc (s : Cocone F) (j : J) :
    colimitι k G F j ≫ colimitDesc k G F s = s.ι.app j := by
  ext x
  simp [colimitι_apply k G F, colimitDesc_apply k G F]

@[simp] lemma forgetTopModule_map_colimitι (j : J) :
    (colimitι k G F j).toTopModuleCatHom =
      colimit.ι (F ⋙ (forget₂ (TopRep k G) (TopModuleCat k))) j := rfl

@[simp] lemma forgetTopModule_map_colimitDesc (s : Cocone F) :
    (colimitDesc k G F s).toTopModuleCatHom =
      colimit.desc (F ⋙ (forget₂ (TopRep k G) (TopModuleCat k)))
        (((forget₂ (TopRep k G) (TopModuleCat k))).mapCocone s) := rfl

@[simp] lemma colimitCocone_ι_app (j : J) :
    (colimitCocone k G F).ι.app j = colimitι k G F j := rfl

/-- The constructed cocone is colimiting. -/
def colimitCoconeIsColimit : IsColimit (colimitCocone k G F) where
  desc s := colimitDesc k G F s
  fac s j := by rw [colimitCocone_ι_app, colimitι_desc]
  uniq s m hm := ((forget₂ (TopRep k G) (TopModuleCat k))).map_injective.eq_iff.1 <|
    colimit.hom_ext fun j ↦ by
      simpa [Functor.map_comp _] using congr(((forget₂ (TopRep k G) (TopModuleCat k))).map $(hm j))

instance : HasColimit F := ⟨_, colimitCoconeIsColimit k G F⟩

instance : HasColimitsOfShape J (TopRep.{w} k G) where

instance : HasColimitsOfSize.{w, w} (TopRep.{w} k G) where

end

end TopRep
