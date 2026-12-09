/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, Richard Hill
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Functoriality of continuous cohomology

We make homogeneous cochains and continuous cohomology `Hⁿ(G, -)` into functors on topological
`G`-representations. Given a continuous group homomorphism `φ : H →ₜ* G`, we construct the
restriction natural transformation `Hⁿ(G, -) ⟶ Hⁿ(H, res φ -)`, induced by precomposing
homogeneous cochains with `φ`.
For a topological `G`-representation `X`, a topological `H`-representation `Y` and a morphism
`f : res φ X ⟶ Y`, composing restriction with the map induced by `f` gives a map on continuous
cohomology `Hⁿ(G, X) ⟶ Hⁿ(H, Y)`.

## Main definitions

* `ContinuousCohomology.homogeneousCochainsFunctor k G`: homogeneous cochains as a functor
  on topological `G`-representations.
* `continuousCohomologyFunctor k G n`: continuous cohomology `Hⁿ(G, -)` as a functor.
* `ContinuousCohomology.homogeneousCochainsResNatTrans k φ`: restriction on homogeneous cochains,
  precomposing with `φ` in each group variable.
* `ContinuousCohomology.resNatTrans k φ n`: restriction `Hⁿ(G, X) ⟶ Hⁿ(H, res φ X)`.
* `ContinuousCohomology.resMap φ f n`: the map `Hⁿ(G, X) ⟶ Hⁿ(H, Y)` obtained by restriction
  along `φ` followed by the map induced by `f`.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Functor HomologicalComplex

namespace ContinuousCohomology

open TopRep ContRepresentation

variable {k : Type u} {G H K : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {X X' X'' : TopRep k G} {Y : TopRep k H} {Z : TopRep k K}

/-- The morphisms between the levels of the standard resolutions of `X` and `X'` induced by a
morphism `f : X ⟶ X'`, given by applying `coind₁Functor` repeatedly. -/
abbrev resolutionMap (f : X ⟶ X') :
    (i : ℕ) → (resolutionX X i) ⟶ (resolutionX X' i)
  | 0 => f
  | i + 1 => ((coind₁Functor k G).map (resolutionMap f i))

lemma resolutionMap_zero (f : X ⟶ X') : resolutionMap f 0 = f := rfl

lemma resolutionMap_succ (f : X ⟶ X') (n : ℕ) :
    resolutionMap f (n + 1) = (coind₁Functor k G).map (resolutionMap f n) := rfl

/-- The maps `resolutionMap f` commute with the differentials of the resolutions. -/
lemma resolutionMap_comp_d (f : X ⟶ X') (i : ℕ) :
    resolutionMap f i ≫ d X' i = (d X i) ≫ resolutionMap f (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [d_succ, d_succ, resolutionMap_succ f (i + 1), Preadditive.comp_sub, Preadditive.sub_comp]
    congr 1
    rw [resolutionMap_succ f i, ←map_comp, ←map_comp, ih]

lemma resolutionMap_id (i : ℕ) : resolutionMap (𝟙 X) i = 𝟙 (resolutionX X i) := by
  induction i with
  | zero => rw [resolutionMap_zero]
  | succ _ ih => rw [resolutionMap_succ, ih, map_id]

lemma resolutionMap_comp (f : X ⟶ X') (f' : X' ⟶ X'') (i : ℕ) :
    resolutionMap (f ≫ f') i = (resolutionMap f i) ≫ resolutionMap f' i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [resolutionMap_succ, resolutionMap_succ, resolutionMap_succ, ih, map_comp]

variable (k G)
/-- The shifted standard resolution `resolution'` as a functor
`TopRep k G ⥤ CochainComplex (TopRep k G) ℕ`, acting on morphisms by `resolutionMap`.
The shifting removes the initial term `X` from the resolution of `X`, so that the zeroth term
is `C(G,X)`. -/
@[simps obj map_f, implicit_reducible]
def resolution'Functor : TopRep k G ⥤ CochainComplex (TopRep k G) ℕ where
  obj           := resolution'
  map {X Y} f   := {
    f n   := resolutionMap f (n + 1)
    comm' := by simp +contextual [resolution'd_eq, resolutionMap_comp_d f _]
  }
  map_id _      := HomologicalComplex.hom_ext _ _ <| fun _ ↦ resolutionMap_id _
  map_comp _ _  := HomologicalComplex.hom_ext _ _ <| fun _ ↦ resolutionMap_comp _ _ _

/-- The complex of homogeneous cochains `homogeneousCochains X` as a functor
`TopRep k G ⥤ CochainComplex (TopModuleCat k) ℕ`. -/
@[implicit_reducible, simps! -isSimp obj map obj_X obj_d map_f]
def homogeneousCochainsFunctor : TopRep k G ⥤ CochainComplex (TopModuleCat k) ℕ :=
    resolution'Functor k G ⋙ (invariantsFunctor k G).mapHomologicalComplex (.up ℕ)

-- lemma homogeneousCochainsFunctor_obj :
    -- (homogeneousCochainsFunctor k G).obj = homogeneousCochains := rfl

/-- Continuous cohomology `Hⁿ(G, -)` as a functor `TopRep k G ⥤ TopModuleCat k`. -/
noncomputable abbrev _root_.continuousCohomologyFunctor (n : ℕ) : TopRep k G ⥤ TopModuleCat k :=
    homogeneousCochainsFunctor k G ⋙ homologyFunctor _ _ n

/-- `Hₜ n X` is the `n`-th continuous cohomology of a topological representation `X`. -/
scoped notation "Hₜ" => continuousCohomology
/-- `HₜFunct k G n` is the functor sending a topological `G`-representation `X` over `k` to its
`n`-th continuous cohomology `Hⁿ(G, X)`. -/
scoped notation "HₜFunct" => continuousCohomologyFunctor

lemma continuousCohomologyFunctor_obj (n : ℕ) : (HₜFunct k G n).obj = Hₜ n := rfl

variable {k G}
variable (X) in
/-- Restriction along `φ : H →ₜ* G` on the standard resolution of `X`, given in degree `i`
by precomposing with `φ` in each of the `i` group variables (the identity in degree zero). -/
abbrev _root_.TopRep.resolutionXRes (φ : H →ₜ* G) :
    (i : ℕ) → (res (φ : H →* G) (resolutionX X i)) ⟶ (resolutionX (res (φ : H →* G) X) i)
  | 0 => 𝟙 _
  | i + 1 => ofHom (coind₁ResMap φ (resolutionXRes φ i).hom)

lemma _root_.TopRep.resolutionXRes_zero (φ : H →ₜ* G) : X.resolutionXRes φ 0 = 𝟙 _ := rfl

lemma _root_.TopRep.resolutionXRes_succ (φ : H →ₜ* G) (i : ℕ) :
    resolutionXRes X φ (i + 1) = ofHom (coind₁ResMap φ (resolutionXRes _ φ i).hom) := rfl

@[simp]
lemma _root_.TopRep.resolutionXRes_id (X : TopRep k G) (i : ℕ) :
    resolutionXRes X (.id G) i = 𝟙 (resolutionX X i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionXRes_succ, ih]
    ext; rfl

lemma _root_.TopRep.resolutionXRes_comp (φ : H →ₜ* G) (ψ : K →ₜ* H) (i : ℕ) :
    resolutionXRes X (φ.comp ψ) i =
      (resFunctor (ψ : K →* H)).map (resolutionXRes X φ i) ≫ resolutionXRes _ ψ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionXRes_succ, resolutionXRes_succ, resolutionXRes_succ, ih]
    ext; rfl

/-- The maps `resolutionXRes X φ` commute with the differentials of the resolutions. -/
lemma _root_.TopRep.resolutionXRes_comp_d (φ : H →ₜ* G) (i : ℕ) :
    resolutionXRes X φ i ≫ d _ i =
      (resFunctor (φ : H →* G)).map (d X i) ≫ resolutionXRes X φ (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    ext : 1
    replace ih := congr($(ih).hom)
    simp only [TopRep.hom_comp, TopRep.hom_ofHom, hom_d_succ,
      ContIntertwiningMap.restrict_sub, ContIntertwiningMap.sub_comp,
      ContIntertwiningMap.comp_sub, coind₁Map_comp_coind₁ResMap,
      coind₁ResMap_comp_coind₁Map_restrict] at ih ⊢
    rw [ih, ←coind₁ResMap_comp_coind₁ι_restrict]

/-- The maps `resolutionXRes X φ` are natural in `X`. -/
lemma _root_.TopRep.resolutionXRes_naturality (φ : H →ₜ* G) (f : X ⟶ X') (i : ℕ) :
    (resFunctor (φ : H →* G)).map (resolutionMap f i) ≫ resolutionXRes X' φ i =
      resolutionXRes X φ i ≫ resolutionMap ((resFunctor (φ : H →* G)).map f) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionXRes_succ, resolutionXRes_succ, resolutionMap_succ, resolutionMap_succ]
    ext F x
    congrm($(ih).hom (F (φ x)))

/-- The cochain map from the restriction along `φ : H →ₜ* G` of the shifted standard resolution
of `X` to that of `res φ X`, with degree-`n` component `resolutionXRes X φ (n + 1)`. -/
abbrev resolution'Res (φ : H →ₜ* G) :
    ((resFunctor (φ : H →* G)).mapHomologicalComplex (.up ℕ)).obj (resolution' X)
    ⟶ resolution' (res (φ : H →* G) X) where
  f n := resolutionXRes X φ (n + 1)
  comm' := by
    intro _ _ rfl
    simp only [mapHomologicalComplex_obj_d, CochainComplex.of_d, resolution'd_eq]
    exact resolutionXRes_comp_d φ _

/-- The map of cochain complexes `resolution'Res φ` as a natural transformation. -/
def resolution'ResNatTrans (φ : H →ₜ* G) :
    resolution'Functor k G ⋙ (resFunctor (φ : H →* G)).mapHomologicalComplex (.up ℕ)
    ⟶ (resFunctor (φ : H →* G)) ⋙ resolution'Functor k H where
  app X := resolution'Res φ
  naturality X Y f := hom_ext _ _ fun i ↦ by
    rw [Functor.comp_map, comp_f, mapHomologicalComplex_map_f, resolutionXRes_naturality]
    simp

lemma resolution'ResNatTrans_app_f (φ : H →ₜ* G) (X : TopRep k G) (n : ℕ) :
    ((resolution'ResNatTrans φ).app X).f n = resolutionXRes X φ (n + 1) := rfl

/-- Restriction from the degree-`n` homogeneous cochains of `X` to those of `res φ X`,
precomposing an invariant function with `φ` in each of its `n + 1` group variables. -/
def homogeneousCochainsXRes (φ : H →ₜ* G) (X : TopRep k G) (n : ℕ) :
    X.homogeneousCochains.X n ⟶ (X.res (φ : H →* G)).homogeneousCochains.X n :=
  (X.resolutionX _).invariantsRes (φ : H →* G) ≫ (invariantsFunctor k H).map (resolutionXRes X φ _)

lemma homogeneousCochainsXRes_zero (φ : H →ₜ* G) (X : TopRep k G) :
    homogeneousCochainsXRes φ X 0 =
    X.coind₁.invariantsRes (φ : H →* G) ≫
      (invariantsFunctor k H).map (ofHom (coind₁ResMap φ .id)) := rfl

lemma homogeneousCochainsXRes_succ (φ : H →ₜ* G) (X : TopRep k G) (n : ℕ) :
    homogeneousCochainsXRes φ X (n + 1) =
    (X.resolution'X n).coind₁.invariantsRes (φ : H →* G) ≫ (invariantsFunctor k H).map
    (ofHom (coind₁ResMap φ (X.resolutionXRes φ (n + 1)).hom)) := rfl

variable (k) in
/-- The natural transformation on homogeneous cochain complexes induced by restriction along a
continuous group homomorphism `φ : H →ₜ* G`, with levels `homogeneousCochainsXRes φ`. -/
def homogeneousCochainsResNatTrans (φ : H →ₜ* G) : homogeneousCochainsFunctor k G
    ⟶ (resFunctor (φ : H →* G)) ⋙ homogeneousCochainsFunctor k H :=
  (𝟙 (resolution'Functor k G)
    ◫ ((invariantsResNatTrans (φ : H →* G) (k := k)).mapHomologicalComplex _
    ≫ (mapHomologicalComplexCompIso (.refl _) _).inv))
  ≫ (associator _ _ _).inv
  ≫ (resolution'ResNatTrans φ ◫ (𝟙 _))
  ≫ (associator _ _ _).hom

lemma homogeneousCochainsResNatTrans_app_f (φ : H →ₜ* G) (X : TopRep k G) (n : ℕ) :
    ((homogeneousCochainsResNatTrans k φ).app X).f n = homogeneousCochainsXRes φ X n := by
  simp [homogeneousCochainsResNatTrans, homogeneousCochainsXRes, resolution'ResNatTrans_app_f]

@[simp]
lemma homogeneousCochainsResNatTrans_id_app (X : TopRep k G) :
    (homogeneousCochainsResNatTrans k (.id G)).app X = 𝟙 _ := by
  ext i : 1
  rw [homogeneousCochainsResNatTrans_app_f]
  simp only [homogeneousCochainsXRes]
  rw [resolutionXRes_id]
  rfl

@[reassoc]
lemma homogeneousCochainsResNatTrans_comp_app (φ : H →ₜ* G) (ψ : K →ₜ* H) (X : TopRep k G) :
    (homogeneousCochainsResNatTrans k (φ.comp ψ)).app X =
      (homogeneousCochainsResNatTrans k φ).app X ≫
        (homogeneousCochainsResNatTrans k ψ).app (res (φ : H →* G) X) := by
  ext i : 1
  simp only [comp_f, homogeneousCochainsResNatTrans_app_f, homogeneousCochainsXRes]
  rw [resolutionXRes_comp]
  rfl

variable (k) in
/-- The restriction natural transformation `Hⁿ(G, -) ⟶ resFunctor φ ⋙ Hⁿ(H, -)` on continuous
cohomology induced by a continuous group homomorphism `φ : H →ₜ* G`. -/
noncomputable abbrev resNatTrans (φ : H →ₜ* G) (n : ℕ) :
    HₜFunct k G n ⟶ resFunctor (φ : H →* G) ⋙ HₜFunct k H n :=
  homogeneousCochainsResNatTrans k φ ◫ 𝟙 _

lemma resNatTrans_app (φ : H →ₜ* G) (n : ℕ) (X : TopRep k G) :
    (resNatTrans k φ n).app X = homologyMap ((homogeneousCochainsResNatTrans k φ).app X) n := by
  rw [resNatTrans, hcomp_id, whiskerRight_app, homologyFunctor_map]

set_option allowUnsafeReducibility true in
attribute [local irreducible] continuousCohomologyFunctor in
lemma resNatTrans_id_app (X : TopRep k G) (n : ℕ) :
    (resNatTrans k (.id G) n).app X = 𝟙 ((HₜFunct k G n).obj X) := by
  rw [resNatTrans_app, homogeneousCochainsResNatTrans_id_app]
  with_unfolding_all exact homologyMap_id _ _

set_option allowUnsafeReducibility true in
attribute [local irreducible] continuousCohomologyFunctor in
@[reassoc]
lemma resNatTrans_comp_app (φ : H →ₜ* G) (ψ : K →ₜ* H) (X : TopRep k G) (n : ℕ) :
    (resNatTrans k (φ.comp ψ) n).app X =
      (resNatTrans k φ n).app X ≫ (resNatTrans k ψ n).app (res (φ : H →* G) X) := by
  simp only [resNatTrans, hcomp_id, whiskerRight_app]
  let Hn := homologyFunctor (TopModuleCat k) (.up ℕ) n
  with_unfolding_all exact
    (Hn.congr_map (homogeneousCochainsResNatTrans_comp_app φ ψ X)).trans (Hn.map_comp _ _)

/-- The cochain map `homogeneousCochains X ⟶ homogeneousCochains Y` induced by a continuous group
homomorphism `φ : H →ₜ* G` and a morphism of topological `H`-representations `f : res φ X ⟶ Y`:
restriction along `φ` followed by the map induced by `f`. -/
noncomputable def cochainsResMap (φ : H →ₜ* G) (f : res (φ : H →* G) X ⟶ Y) :
    X.homogeneousCochains ⟶ Y.homogeneousCochains :=
  (homogeneousCochainsResNatTrans k φ).app X ≫ (homogeneousCochainsFunctor k H).map f

lemma cochainsResMap_f (φ : H →ₜ* G) (f : res (φ : H →* G) X ⟶ Y) (i : ℕ) :
    (cochainsResMap φ f).f i =
      homogeneousCochainsXRes φ X i ≫ (invariantsFunctor k H).map (resolutionMap f (i + 1)) := by
  simp [cochainsResMap, homogeneousCochainsResNatTrans_app_f, homogeneousCochainsFunctor_map_f]

lemma cochainsResMap_f_hom (φ : H →ₜ* G) (f : res (φ : H →* G) X ⟶ Y) (i : ℕ) :
    ((cochainsResMap φ f).f i).hom =
      ((invariantsFunctor k H).map (resolutionMap f (i + 1))).hom.comp
        (homogeneousCochainsXRes φ X i).hom := by
  simp [cochainsResMap_f]

-- example : res (ContinuousMonoidHom.id G) X = X := by with_implicit rfl

omit [IsTopologicalGroup G] in
@[simp]
lemma myLemma : @MonoidHom.ofClass G G (G →ₜ* G) _ _
  ContinuousMonoidHom.instFunLike _ (ContinuousMonoidHom.id G) = MonoidHom.id G := rfl

@[simp]
lemma cochainsResMap_id (X : TopRep k G) : cochainsResMap (.id G) (𝟙 X) = 𝟙 _ := by
  simp only [cochainsResMap, myLemma, homogeneousCochainsFunctor_obj,
    homogeneousCochainsResNatTrans_id_app, Category.id_comp]
  erw? [map_id]
  sorry
  -- erw [map_id]
  -- simp only [cochainsResMap, myLemma, comp_obj, resolution'Functor_obj,
  --   homogeneousCochainsResNatTrans_id_app, Category.id_comp]
  -- ext1 i
  -- rw [homogeneousCochainsFunctor_map_f]
  -- erw? [(homogeneousCochainsFunctor k G).map_id]
  -- simp only [homogeneousCochainsFunctor_obj]
  -- with_reducible congr

  -- conv_lhs =>
  --   enter [2]; tactic => simp [resolution'Functor]; erw? [map_id]
  --exact (homogeneousCochainsFunctor k G).map_id X
-- homogeneousCochainsFunctor_obj
@[reassoc]
lemma cochainsResMap_comp (φ : H →ₜ* G) (ψ : K →ₜ* H)
    (f : res (φ : H →* G) X ⟶ Y) (g : res (ψ : K →* H) Y ⟶ Z) :
    cochainsResMap (φ.comp ψ) ((resFunctor (ψ : K →* H)).map f ≫ g) =
      cochainsResMap φ f ≫ cochainsResMap ψ g := by
  calc
    _ = ((homogeneousCochainsResNatTrans k φ).app X ≫
          (homogeneousCochainsResNatTrans k ψ).app (res (φ : H →* G) X)) ≫
        (homogeneousCochainsFunctor k K).map ((resFunctor (ψ : K →* H)).map f) ≫
          (homogeneousCochainsFunctor k K).map g := by
      rw [cochainsResMap, homogeneousCochainsResNatTrans_comp_app, ←map_comp]
      rfl
    _ = _ := by
      rw [Category.assoc, ← Category.assoc _ ((homogeneousCochainsFunctor k K).map _),
        ← Functor.comp_map, ← NatTrans.naturality]
      exact (congrArg _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm

/-- The map `Hⁿ(G, X) ⟶ Hⁿ(H, Y)` on continuous cohomology induced by a continuous group
homomorphism `φ : H →ₜ* G` and a morphism of topological `H`-representations
`f : res φ X ⟶ Y`, defined as the map on homology induced by `cochainsResMap φ f`.
The name refers to the fact that this map is the composition of the restriction map
`(resNatTrans k φ n).app X` and the coefficient map `(HₜFunct k H n).map f`
(see `resMap_eq_comp`). -/
-- TODO : bring the names of the analogous maps for `groupCohomology` in line with this.
noncomputable def resMap (φ : H →ₜ* G) (f : res (φ : H →* G) X ⟶ Y) (n : ℕ) : Hₜ n X ⟶ Hₜ n Y :=
  homologyMap (cochainsResMap φ f) n

lemma resMap_eq (φ : H →ₜ* G) (f : res (φ : H →* G) X ⟶ Y) (n : ℕ) :
    resMap φ f n = homologyMap (cochainsResMap φ f) n := rfl

/-- `resMap φ f n` is the restriction map `(resNatTrans k φ n).app X` followed by the coefficient
map `(HₜFunct k H n).map f`. -/
lemma resMap_eq_comp (φ : H →ₜ* G) (f : res (φ : H →* G) X ⟶ Y) (n : ℕ) :
    resMap φ f n = (resNatTrans k φ n).app X ≫ (HₜFunct k H n).map f := by
  rw [resMap_eq, resNatTrans_app]
  exact homologyMap_comp _ _ _

@[simp]
lemma resMap_id (X : TopRep k G) (n : ℕ) : resMap (.id G) (𝟙 X) n = 𝟙 _ := by
  simp [resMap]

@[reassoc]
lemma resMap_comp (φ : H →ₜ* G) (ψ : K →ₜ* H)
    (f : res (φ : H →* G) X ⟶ Y) (g : res (ψ : K →* H) Y ⟶ Z) (n : ℕ) :
    resMap (φ.comp ψ) ((resFunctor (ψ : K →* H)).map f ≫ g) n =
      resMap φ f n ≫ resMap ψ g n := by
  rw [resMap_eq, resMap_eq, resMap_eq, cochainsResMap_comp, homologyMap_comp]

/-- The map `Zⁿ(G, X) ⟶ Zⁿ(H, Y)` on cocycles induced by a continuous group homomorphism
`φ : H →ₜ* G` and a morphism of topological `H`-representations `f : res φ X ⟶ Y`. -/
noncomputable abbrev cocyclesResMap (φ : H →ₜ* G) (f : res (φ : H →* G) X ⟶ Y) (n : ℕ) :
    cocycles X n ⟶ cocycles Y n :=
  HomologicalComplex.cyclesMap (cochainsResMap φ f) n

@[simp]
lemma cocyclesResMap_id (X : TopRep k G) (n : ℕ) : cocyclesResMap (.id G) (𝟙 X) n = 𝟙 _ := by
  simp [cocyclesResMap]

@[reassoc]
lemma cocyclesResMap_comp (φ : H →ₜ* G) (ψ : K →ₜ* H)
    (f : res (φ : H →* G) X ⟶ Y) (g : res (ψ : K →* H) Y ⟶ Z) (n : ℕ) :
    cocyclesResMap (φ.comp ψ) ((resFunctor (ψ : K →* H)).map f ≫ g) n =
      cocyclesResMap φ f n ≫ cocyclesResMap ψ g n := by
  dsimp only [cocyclesResMap]
  rw [cochainsResMap_comp, cyclesMap_comp]

@[reassoc]
theorem π_resMap (φ : H →ₜ* G) (f : res (φ : H →* G) X ⟶ Y) (n : ℕ) :
    π X n ≫ resMap φ f n = cocyclesResMap φ f n ≫ π Y n :=
  homologyπ_naturality _ _

@[deprecated (since := "2026-11-20")] alias cochainsMap := cochainsResMap
@[deprecated (since := "2026-11-20")] alias cochainsMap_f := cochainsResMap_f
@[deprecated (since := "2026-11-20")] alias cochainsMap_f_hom := cochainsResMap_f_hom
@[deprecated (since := "2026-11-20")] alias cochainsMap_id := cochainsResMap_id
@[deprecated (since := "2026-11-20")] alias cochainsMap_comp := cochainsResMap_comp
@[deprecated (since := "2026-11-20")] alias cochainsMap_comp_assoc := cochainsResMap_comp_assoc
@[deprecated (since := "2026-11-20")] alias cocyclesMap := cocyclesResMap
@[deprecated (since := "2026-11-20")] alias cocyclesMap_id := cocyclesResMap_id
@[deprecated (since := "2026-11-20")] alias cocyclesMap_comp := cocyclesResMap_comp
@[deprecated (since := "2026-11-20")] alias cocyclesMap_comp_assoc := cocyclesResMap_comp_assoc
@[deprecated (since := "2026-11-20")] alias map := resMap
@[deprecated (since := "2026-11-20")] alias π_map := π_resMap
@[deprecated (since := "2026-11-20")] alias π_map_assoc := π_resMap_assoc
@[deprecated (since := "2026-11-20")] alias map_id := resMap_id
@[deprecated (since := "2026-11-20")] alias map_comp := resMap_comp
@[deprecated (since := "2026-11-20")] alias map_comp_assoc := resMap_comp_assoc

end ContinuousCohomology
