/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yunzhou Xie, Yaël Dillies
-/
module

public import Mathlib.Algebra.Homology.Embedding.Connect
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# Tate Cohomology

This file defines the Tate cohomology of finite groups by taking homology of the Tate complex. We
define the Tate complex by connecting the inhomogeneous chain complex with the inhomogeneous
cochain complex using the norm map.

## Key definitions

* `Rep.tateNorm`: the map induced by the norm map from the zeroth term of the inhomogeneous chain
  complex to the zeroth term of the inhomogeneous cochain complex.
* `tateComplex`: the Tate complex defined by connecting the inhomogeneous chain complex and
  cochain complex using the Tate norm.
* `tateComplexFunctor`: the functor taking a representation of `G` to its Tate complex.
* `tateCohomologyFunctor`: the functor taking a representation of `G` to its `n`-th Tate
  cohomology group.
* `isoGroupCohomology`: the isomorphism between the `n`-th Tate cohomology and
  `n`-th group cohomology for `n : ℕ` non-zero.
* `isoGroupHomology`: the isomorphism between the `-n-1`-th Tate cohomology and `n`-th group
  homology for `n : ℕ` non-zero.

## Main Results

* `δ_naturality`: the naturality of the connecting homomorphism in the long exact sequence of Tate
  cohomology.

## Tags

Tate cohomology, homological algebra

This file comes from a collaborative work in 2025 ClassFieldTheory workshop, see
{url}`https://github.com/kbuzzard/ClassFieldTheory/` for more information.
-/

@[expose] public section

universe u v

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] (M : Rep R G) {X Y : Rep R G}

open CategoryTheory groupCohomology groupHomology

/-- This is the map from the coinvariants of `M : Rep R G` to the invariants, induced by the map
`m ↦ ∑ g : G, M.ρ g m`. -/
noncomputable def Rep.tateNorm : (inhomogeneousChains M).X 0 ⟶ (inhomogeneousCochains M).X 0 :=
  (chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom ≫ (cochainsIso₀ M).inv

/-- The Tate norm composed with `cochainsIso₀` is `chainsIso₀` composed with the norm map. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma Rep.tateNorm_comp_cochainsIso₀_hom :
    M.tateNorm ≫ (cochainsIso₀ M).hom = (chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom := by
  simp [tateNorm]

lemma Rep.tateNorm_eq :
    M.tateNorm = ModuleCat.ofHom (Finsupp.lsum R fun _ ↦ LinearMap.pi fun _ ↦ M.ρ.norm) := by
  ext
  simp [tateNorm, chainsIso₀, cochainsIso₀, Unique.eq_default]

@[reassoc (attr := simp), elementwise]
lemma Rep.norm_comp_d_eq_zero : M.norm.asHom.toModuleCatHom ≫ d₀₁ M = 0 := by
  ext
  simp [Pi.zero_apply _]

lemma Rep.tateNorm_comp_d : tateNorm M ≫ (inhomogeneousCochains M).d 0 1 = 0 := by
  simp [tateNorm, eq_d₀₁_comp_inv M]

@[simp]
lemma Rep.comp_eq_zero : d₁₀ M ≫ M.norm.asHom.toModuleCatHom = 0 := by
  ext
  simp [d₁₀_single M]

lemma Rep.d_comp_tateNorm : (inhomogeneousChains M).d 1 0 ≫ M.tateNorm = 0 := by
  simp only [tateNorm, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero]
  simp [← comp_d₁₀_eq _]

/-- The Tate norm connecting complexes of inhomogeneous chains and cochains. -/
@[simps]
noncomputable def tateComplexConnectData :
    CochainComplex.ConnectData (inhomogeneousChains M) (inhomogeneousCochains M) where
  d₀ := M.tateNorm
  comp_d₀ := Rep.d_comp_tateNorm _
  d₀_comp := Rep.tateNorm_comp_d _

/-- The Tate complex defined by connecting inhomogeneous chains and cochains with the Tate norm. -/
noncomputable abbrev tateComplex : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.ConnectData.cochainComplex (tateComplexConnectData M)

lemma tateComplex_d_neg_one : (tateComplex M).d (-1) 0 = M.tateNorm := rfl

lemma tateComplex_d_ofNat (n : ℕ) :
    (tateComplex M).d n (n + 1) = (inhomogeneousCochains M).d n (n + 1) := rfl

lemma tateComplex_d_neg (n : ℕ) :
    (tateComplex M).d (-(n + 2 : ℤ)) (-(n + 1 : ℤ)) = (inhomogeneousChains M).d (n + 1) n := rfl

/-- The chain map on the Tate complex induced by a morphism of representations. -/
@[reducible]
noncomputable def tateComplex.map (φ : X ⟶ Y) : tateComplex X ⟶ tateComplex Y := by
  refine CochainComplex.ConnectData.map _ _ (chainsMap (.id G) φ) (cochainsMap (.id G) φ) ?_
  ext
  simp [Rep.tateNorm_eq, Representation.norm, Rep.hom_comm_apply]

@[simp]
lemma tateComplex.map_zero : tateComplex.map (0 : X ⟶ Y) = 0 := by cat_disch

lemma tateComplex.map_add (f g : X ⟶ Y) : tateComplex.map (f + g) =
    tateComplex.map f + tateComplex.map g := by
  ext (i | i) : 1
  · rfl
  · ext1
    simp only [CochainComplex.ConnectData.map_f, chainsMap_id_f_hom_eq_mapRange, Rep.add_hom,
      Representation.IntertwiningMap.add_toLinearMap, HomologicalComplex.add_f_apply,
      ModuleCat.hom_add]
    ext; simp

variable (R G) in
/-- The functor taking a representation of `G` to its Tate complex. -/
@[implicit_reducible, simps]
noncomputable def tateComplexFunctor : Rep R G ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj M := tateComplex M
  map := tateComplex.map
  map_comp f g := by
    simp [tateComplex.map, CochainComplex.ConnectData.map_comp_map, ← chainsMap_comp]
    rfl

/-- The functor taking a representation of `G` to its `n`-th Tate cohomology group. -/
@[implicit_reducible]
noncomputable def tateCohomologyFunctor (n : ℤ) : Rep R G ⥤ ModuleCat.{u} R :=
  tateComplexFunctor R G ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- The shortcut path of taking Tate cohomology which aligns with
`groupCohomology` and `groupHomology`. -/
noncomputable abbrev tateCohomology (n : ℤ) : ModuleCat.{u} R := (tateCohomologyFunctor n).obj M

namespace TateCohomology

section Exact

instance : (tateComplexFunctor R G).PreservesZeroMorphisms where
  map_zero X Y := by simp

/-- The natural isomorphism between the `n`-th index of the Tate complex and inhomogeneous
  `n`-cochains for `0 ≤ n`. -/
noncomputable def tateComplex.evalNonneg (n : ℕ) :
    tateComplexFunctor R G ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) n ≅
    cochainsFunctor R G ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) n :=
  .refl _

/-- The natural isomorphism between the `n`-th index of the Tate complex and inhomogeneous
  `n`-chains for `n < 0`. -/
noncomputable def tateComplex.evalNeg (n : ℕ) :
    tateComplexFunctor R G ⋙ HomologicalComplex.eval (ModuleCat.{u} R)
    (ComplexShape.up ℤ) (.negSucc n) ≅ chainsFunctor R G ⋙
    HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) n :=
  .refl _

lemma map_tateComplexFunctor_shortExact {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    (S.map (tateComplexFunctor R G)).ShortExact := by
  simp only [HomologicalComplex.shortExact_iff_degreewise_shortExact , ← ShortComplex.map_comp]
  rintro (- | -)
  · exact ShortComplex.shortExact_of_iso (ShortComplex.mapNatIso _ (tateComplex.evalNonneg _).symm)
      <| map_cochainsFunctor_eval_shortExact hS _
  · exact ShortComplex.shortExact_of_iso (ShortComplex.mapNatIso _ (tateComplex.evalNeg _).symm)
      <| map_chainsFunctor_eval_shortExact hS _

instance : (tateComplexFunctor R G).Additive where
  map_add := tateComplex.map_add ..

/-- The next two statements say that `tateComplexFunctor` is an exact functor from `Rep R G` to
  `CochainComplex (ModuleCat R) ℤ`. -/
instance preservesFiniteLimits_tateComplexFunctor :
    Limits.PreservesFiniteLimits (tateComplexFunctor R G) :=
  (((tateComplexFunctor R G).exact_tfae.out 1 4 rfl rfl).mp
    fun _ ↦ map_tateComplexFunctor_shortExact).1

instance preservesFiniteColimits_tateComplexFunctor :
    Limits.PreservesFiniteColimits (tateComplexFunctor R G) :=
  (((tateComplexFunctor R G).exact_tfae.out 1 4 rfl rfl).mp
    fun _ ↦ map_tateComplexFunctor_shortExact).2

end Exact

/-- The connecting homomorphism in group cohomology induced by a short exact sequence
  of `G`-modules. -/
noncomputable abbrev δ {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ) :
    tateCohomology S.X₃ n ⟶ tateCohomology S.X₁ (n + 1) :=
  (map_tateComplexFunctor_shortExact hS).δ n (n + 1) rfl

/-- This and `δ_map` are the preliminary results for the long exact sequence in Tate cohomology
  induced by a short exact sequence of `G`-reps. -/
lemma map_δ {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ) :
    (tateCohomologyFunctor n).map S.g ≫ δ hS n = 0 :=
  (map_tateComplexFunctor_shortExact hS).comp_δ _ _ _

lemma δ_map {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ) :
    δ hS n ≫ (tateCohomologyFunctor (n + 1)).map S.f = 0 :=
  (map_tateComplexFunctor_shortExact hS).δ_comp _ _ _

lemma exact₃ {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk _ _ (map_δ hS n)).Exact :=
  (map_tateComplexFunctor_shortExact hS).homology_exact₃ ..

lemma exact₁ {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk _ _ (δ_map hS n)).Exact :=
  (map_tateComplexFunctor_shortExact hS).homology_exact₁ ..

lemma δ_naturality {X1 X2 : ShortComplex (Rep R G)}
    (hX1 : X1.ShortExact) (hX2 : X2.ShortExact) (F : X1 ⟶ X2) (i : ℤ) :
    TateCohomology.δ hX1 i ≫ (tateCohomologyFunctor (i + 1)).map F.τ₁ =
    (tateCohomologyFunctor i).map F.τ₃ ≫ TateCohomology.δ hX2 i :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((tateComplexFunctor R G).mapShortComplex.map F)
    (map_tateComplexFunctor_shortExact hX1) (map_tateComplexFunctor_shortExact hX2) i (i + 1) rfl

/-- The isomorphism between the `n`-th Tate cohomology and `n`-th group cohomology for `n : ℕ`
non-zero. -/
noncomputable def isoGroupCohomology (n : ℕ) [NeZero n] :
    tateCohomologyFunctor n ≅ groupCohomology.functor.{u} R G n :=
  NatIso.ofComponents (fun M ↦ (tateComplexConnectData M).homologyIsoPos _ _ rfl) fun {X Y} f ↦ by
    simp [tateCohomologyFunctor, CochainComplex.ConnectData.homologyMap_map_of_eq_succ (n := n)]

/-- The isomorphism between the `-n-1`-th Tate cohomology and `n`-th group homology for `n : ℕ`
non-zero. -/
noncomputable def isoGroupHomology (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    tateCohomologyFunctor m ≅ groupHomology.functor R G n :=
  NatIso.ofComponents (fun M ↦ (tateComplexConnectData M).homologyIsoNeg _ _ hmn) fun {X Y} f ↦ by
    simp [tateCohomologyFunctor,
      CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ (hmn := hmn)]

end TateCohomology
