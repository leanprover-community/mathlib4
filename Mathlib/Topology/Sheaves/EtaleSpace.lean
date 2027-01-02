/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Etale space of a presheaf

Given a presheaf `F` on a topological space `X`,
its _etale space_ is the space of pairs `(base, germ)`,
where `base` is a point of `X`, and `germ` is an element of the stalk of `F` at `base`.

This space is equipped with the following topology.
For each open set `U` and a section `s` of `F` over `U`,
the set of germs of `s` at points `x ∈ U` is an open set in the etale space.

## Main results

* `TopCat.Presheaf.EtaleSpace.eventually_nhds`. If `s` is a section of `F` over `U`
  with germ at `g.base` equal to `g.germ`,
  then a neighborhood of `g` consists of germs of `s` at points `x ∈ U`.

* `TopCat.Presheaf.EtaleSpace.isCoveringMap_base`.
  Let `F` be a presheaf with the following property.

  For each `x`, there exists an open neighborhood `U ∋ x` such that for each `y ∈ U`,
  the map `Presheaf.germ F U y hyU` from sections of `F` over `U` to the stalk at `y`
  is bijective.

  Then the projection from the etale space of `F` to the base is a covering map.
-/

@[expose] public section

open Function Set CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology AlgebraicGeometry

namespace TopCat.Presheaf

universe v u w
variable {X : TopCat.{v}} {C : Type u} [Category.{v} C] {CC : C → Type v} {FC : C → C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] [Limits.HasColimits.{v} C]

/-- Etale space of a presheaf. -/
structure EtaleSpace (F : Presheaf C X) where
  /-- The base point. -/
  base : X
  /-- A germ at `base` (formally, an element of the stalk of `F` at `base`). -/
  germ : ToType (F.stalk base)

namespace EtaleSpace

instance (F : Presheaf C X) : TopologicalSpace F.EtaleSpace :=
  .generateFrom
    {{g | ∃ h, g.germ = F.germ U g.base h f} | (U : Opens X) (f : ToType (F.obj <| op U))}

variable {F G : Presheaf C X}

/-- If `s` is a section of a presheaf `F` over `U` with germ at `g.base` equal to `g.germ`,
then a neighborhood of `g` consists of germs of `s` at points `x ∈ U`. -/
protected theorem eventually_nhds (g : EtaleSpace F) {U : Opens X} (h : g.base ∈ U)
    (s : ToType (F.obj (op U))) (hs : F.germ U g.base h s = g.germ) :
    ∀ᶠ g' : EtaleSpace F in 𝓝 g, ∃ hgU : g'.base ∈ U, g'.germ = F.germ U g'.base hgU s := by
  simp only [nhds_generateFrom, Filter.Eventually, mem_ofPred_eq, iInf_and, iInf_exists]
  refine mem_iInf_of_mem _ <| mem_iInf_of_mem ?_ <| mem_iInf_of_mem U <| mem_iInf_of_mem s <|
    mem_iInf_of_mem rfl <| mem_principal_self _
  simp [*]

/-- A morphism of presheaves induces a map between their etale spaces. -/
@[simps]
protected noncomputable def map (η : F ⟶ G) (s : EtaleSpace F) : EtaleSpace G where
  base := s.base
  germ := (stalkFunctor C s.base).map η s.germ

@[simp]
theorem map_mk (η : F ⟶ G) (x : X) (g : ToType (F.stalk x)) :
    EtaleSpace.map η ⟨x, g⟩ = ⟨x, (stalkFunctor C x).map η g⟩ :=
  rfl

@[simp]
theorem map_id : EtaleSpace.map (𝟙 F) = id := by
  ext ⟨x, g⟩
  simp

@[simp]
theorem map_comp {F G H : Presheaf C X} (η : F ⟶ G) (θ : G ⟶ H) :
    EtaleSpace.map (η ≫ θ) = EtaleSpace.map θ ∘ EtaleSpace.map η := by
  ext ⟨x, g⟩
  simp

variable [Limits.PreservesFilteredColimits (forget C)]

variable (F) in
@[fun_prop]
theorem continuous_base : Continuous (base (F := F)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, (nhds_basis_opens _).tendsto_right_iff]
  rintro U ⟨hxU, hUo⟩
  lift U to Opens X using hUo
  rcases F.exists_le_germ_eq x.germ hxU with ⟨V, hVU, hxV, f, hf⟩
  refine x.eventually_nhds hxV f hf |>.mono ?_
  aesop

theorem exists_section_of_tendsto {α : Type*} {l : Filter α} {g : α → F.EtaleSpace}
    {g₀ : F.EtaleSpace} (h : Tendsto g l (𝓝 g₀)) :
    ∃ (U : Opens X), g₀.base ∈ U ∧ ∃ (f : ToType (F.obj (op U))),
      ∀ᶠ a in l, ∃ ha : (g a).base ∈ U, (g a).germ = F.germ U (g a).base ha f := by
  rcases F.exists_germ_eq g₀.germ with ⟨U, hU, s, hs⟩
  use U, hU, s
  exact h.eventually <| g₀.eventually_nhds hU s hs

@[fun_prop]
theorem continuous_map (η : F ⟶ G) : Continuous (EtaleSpace.map η) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, nhds_generateFrom (α := G.EtaleSpace),
    tendsto_iInf, mem_ofPred_eq, tendsto_principal]
  rintro ⟨x, g⟩ - ⟨hg, U, sG, rfl⟩
  simp only [map_mk, mem_ofPred_eq] at hg
  rcases hg with ⟨hxU, hg⟩
  rcases F.exists_germ_eq g with ⟨V, hxV, sF, rfl⟩
  rw [stalkFunctor_map_germ_apply] at hg
  -- `sG` and the image of `sF` agree on a neighborhood `W` of `x`
  obtain ⟨W, hxW, iWV, iWU, hW⟩ := G.germ_eq x hxV hxU _ _ hg
  filter_upwards [EtaleSpace.eventually_nhds _ hxW (F.map iWV.op sF)
    (F.germ_res_apply iWV x hxW sF)]
  rintro ⟨y, g⟩ ⟨hyW, hg⟩
  replace hg : g = F.germ W y hyW (F.map iWV.op sF) := hg
  have key : (stalkFunctor C y).map η g = G.germ U y (iWU.le hyW) sG := by
    rw [hg, F.germ_res_apply, stalkFunctor_map_germ_apply, ← G.germ_res_apply iWV y hyW, hW,
      G.germ_res_apply]
  exact ⟨iWU.le hyW, key⟩

/--
Let `F` be a `C`-valued presheaf on `X`.
Let `U` be an open set on `X` such that for each `x ∈ U`, the `germ` map is bijective, i.e.,
every germ can be extended to a unique section over `U`.

Then for each `x ∈ U`, the preimage of `U` under `EtaleSpace.base`
is homeomorphic to the product of `U` and the stalk of `F` at `x` with discrete topology.
-/
@[simps apply_fst]
noncomputable def homeomorph (U : Opens X)
    (hF_bij : ∀ (x : X) (hx : x ∈ U), Bijective (F.germ U x hx))
    (x : X) (hx : x ∈ U) :
    (base (F := F) ⁻¹' U) ≃ₜ U × WithDiscreteTopology (ToType (F.stalk x)) where
  toFun s := (⟨s.val.base, s.property⟩,
    .toTopology ⊥ <| F.germ U x hx <| surjInv (hF_bij s.val.base s.property).surjective s.val.germ)
  invFun
  | (⟨y, hy⟩, .toTopology _ g) => ⟨⟨y, F.germ U y hy <| surjInv (hF_bij x hx).surjective g⟩, hy⟩
  left_inv := by
    rintro ⟨⟨base, s⟩, hs⟩
    simp only
    congr 2
    rw [leftInverse_surjInv (hF_bij _ _), surjInv_eq (hF_bij _ _).surjective]
  right_inv := by
    rintro ⟨⟨y, hy⟩, ⟨g⟩⟩
    simp only
    congr
    rw [leftInverse_surjInv (hF_bij _ _), surjInv_eq (hF_bij _ _).surjective]
  continuous_toFun := by
    refine .prodMk (by fun_prop) ?_
    simp_rw [continuous_iff_continuousAt, ContinuousAt, nhds_discrete, tendsto_pure, nhds_subtype,
      eventually_comap]
    rintro ⟨g, hg⟩
    rcases hF_bij _ hg |>.surjective g.germ with ⟨f, hf⟩
    filter_upwards [g.eventually_nhds hg f hf]
    rintro _ ⟨hgU, hgf⟩ g' rfl
    congr 1
    rw [hgf, ← hf, leftInverse_surjInv (hF_bij _ _), leftInverse_surjInv (hF_bij _ _)]
  continuous_invFun := by
    simp_rw [continuous_iff_continuousAt, continuousAt_prod_of_discrete_right]
    rintro ⟨y, ⟨g⟩⟩
    simp only [ContinuousAt, nhds_subtype_eq_comap, tendsto_comap_iff, comp_def,
      nhds_generateFrom, tendsto_iInf, mem_ofPred_eq, tendsto_principal]
    rintro _ ⟨hmem, V, f, rfl⟩
    simp only [mem_ofPred_eq] at hmem
    rcases hmem with ⟨hyV, hgf⟩
    rcases F.germ_eq _ _ _ _ _ hgf with ⟨W, hyW, ιWU, ιWV, hW⟩
    filter_upwards [W.isOpen.preimage continuous_subtypeVal |>.mem_nhds hyW] with z hz
    use ιWV.le hz
    rw [← F.germ_res_apply ιWU z hz, hW, F.germ_res_apply]

/--
Let `F` be a presheaf with the following property.

For each `x`, there exists an open neighborhood `U ∋ x` such that for each `y ∈ U`,
the map `Presheaf.germ F U y hyU` from sections of `F` over `U` to the stalk at `y`
is bijective.

Then the projection from the etale space of `F` to the base is a covering map.
-/
theorem isCoveringMap_base
    (hF_bij : ∀ x, ∃ (U : Opens X), x ∈ U ∧ ∀ y (hyU : y ∈ U), Bijective (F.germ U y hyU)) :
    IsCoveringMap (base (F := F)) := by
  refine fun x ↦ .to_isEvenlyCovered_preimage (I := WithDiscreteTopology (ToType (F.stalk x))) ?_
  use inferInstance
  rcases hF_bij x with ⟨U, hxU, hU_bij⟩
  use U, hxU, U.isOpen, U.isOpen.preimage (continuous_base F), homeomorph U hU_bij x hxU
  simp

end EtaleSpace

/-- Etale space construction as a functor from presheaves to topological spaces. -/
@[simps]
noncomputable def etaleSpaceFunctor [Limits.PreservesFilteredColimits (forget C)] :
    Presheaf C X ⥤ TopCat.{v} where
  obj F := TopCat.of (EtaleSpace F)
  map η := TopCat.ofHom ⟨EtaleSpace.map η, EtaleSpace.continuous_map η⟩
  map_id F := by ext ⟨x, g⟩; simp
  map_comp η θ := by ext ⟨x, g⟩; simp

end TopCat.Presheaf
