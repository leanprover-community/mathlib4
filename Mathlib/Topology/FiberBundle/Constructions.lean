/-
Copyright (c) 2022 Nicolò Cavalleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolò Cavalleri, Sébastien Gouëzel, Heather Macbeth, Floris van Doorn
-/
module

public import Mathlib.Topology.FiberBundle.Basic

/-!
# Standard constructions on fiber bundles

This file contains several standard constructions on fiber bundles:

* `Bundle.Trivial.fiberBundle 𝕜 B F`: the trivial fiber bundle with model fiber `F` over the base
  `B`
* `FiberBundle.prod`: for fiber bundles `E₁` and `E₂` over a common base, a fiber bundle structure
  on their fiberwise product `E₁ ×ᵇ E₂` (the notation stands for `fun x ↦ E₁ x × E₂ x`).
* `FiberBundle.pullback`: for a fiber bundle `E` over `B`, a fiber bundle structure on its
  pullback `f *ᵖ E` by a map `f : B' → B` (the notation is a type synonym for `E ∘ f`).

## Tags

fiber bundle, fibre bundle, fiberwise product, pullback
-/

@[expose] public section

open Bundle Set TopologicalSpace Topology

/-! ### The trivial bundle -/

namespace Bundle

namespace Trivial

variable (B : Type*) (F : Type*) [TopologicalSpace B] [TopologicalSpace F]

/-- The global pretrivialization of the trivial bundle. -/
def pretrivialization : Pretrivialization F (π F (Bundle.Trivial B F)) where
  toPartialEquiv := (TotalSpace.toProd B F).toPartialEquiv
  open_target := isOpen_univ
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- The trivial bundle, as a fiber prebundle. -/
def fiberPrebundle : FiberPrebundle F (Bundle.Trivial B F) where
  pretrivializationAt _ := pretrivialization B F
  mem_base_pretrivializationAt := mem_univ
  continuous_trivChange _ _ := continuousOn_id
  totalSpaceMk_isInducing _ := isInducing_const_prod.2 .id

instance topologicalSpace : TopologicalSpace (TotalSpace F (Trivial B F)) :=
  (fiberPrebundle B F).totalSpaceTopology

theorem isInducing_toProd : IsInducing (TotalSpace.toProd B F) := by
  refine isInducing_iff_nhds.2 fun x ↦ ?_
  exact (((fiberPrebundle B F).trivializationAt x.proj).toOpenPartialHomeomorph
    |>.nhds_eq_comap_inf_principal (mem_univ x)).trans <| by
      change _ ⊓ Filter.principal univ = _
      rw [Filter.principal_univ, inf_top_eq]
      rfl

/-- The topology on the total space of the trivial bundle is induced by the projections to the base
and to the fiber. -/
theorem topologicalSpace_eq_inf : topologicalSpace B F =
    induced TotalSpace.proj ‹_› ⊓ induced (TotalSpace.trivialSnd B F) ‹_› := by
  rw [(isInducing_toProd B F).eq_induced, instTopologicalSpaceProd, induced_inf, induced_compose,
    induced_compose]
  rfl

/-- Homeomorphism between the total space of the trivial bundle and the Cartesian product. -/
@[simps!]
def homeomorphProd : TotalSpace F (Trivial B F) ≃ₜ B × F :=
  (TotalSpace.toProd _ _).toHomeomorphOfIsInducing (isInducing_toProd B F)

/-- Local trivialization for trivial bundle. -/
@[simps! baseSet apply source target]
def trivialization : Trivialization F (π F (Bundle.Trivial B F)) where
  toOpenPartialHomeomorph := (homeomorphProd B F).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simp] lemma trivialization_symm_apply [Zero F] (b : B) (f : F) :
    (trivialization B F).symm b f = f := by
  simp [trivialization, homeomorphProd, TotalSpace.toProd, Trivialization.symm,
    Pretrivialization.symm, Trivialization.toPretrivialization]

@[simp] lemma toOpenPartialHomeomorph_trivialization_symm_apply (v : B × F) :
    (trivialization B F).toOpenPartialHomeomorph.symm v = ⟨v.1, v.2⟩ := rfl

/-- Fiber bundle instance on the trivial bundle. -/
@[simps] instance fiberBundle : FiberBundle F (Bundle.Trivial B F) where
  trivializationAt' _ := trivialization B F
  mem_baseSet_trivializationAt' := mem_univ
  totalSpaceMk_isInducing' _ := (homeomorphProd B F).symm.isInducing.comp
    (isInducing_const_prod.2 .id)

@[deprecated "Preferred trivializations of the trivial bundle are equal to `trivialization B F`
  by definition." (since := "2026-12-27")]
theorem eq_trivialization (e : Trivialization F (π F (Bundle.Trivial B F)))
    [i : MemTrivializationAtlas e] : e = trivialization B F :=
  i.out.elim fun _ h ↦ h.symm

end Trivial

end Bundle

/-! ### Fibrewise product of two bundles -/

section Prod

variable {B : Type*}

variable [TopologicalSpace B] {F₁ : Type*} [TopologicalSpace F₁] {E₁ : B → Type*}
  [∀ x, Nonempty (E₁ x)] {F₂ : Type*} [TopologicalSpace F₂] {E₂ : B → Type*} [∀ x, Nonempty (E₂ x)]

namespace Bundle.Pretrivialization

/-- Given pretrivializations `e₁`, `e₂` for bundles `E₁`, `E₂` over a base `B`, the induced
pretrivialization for the fiberwise product of `E₁` and `E₂`, whose base set is
`e₁.baseSet ∩ e₂.baseSet`. -/
noncomputable def prod (e₁ : Pretrivialization F₁ (π F₁ E₁)) (e₂ : Pretrivialization F₂ (π F₂ E₂)) :
    Pretrivialization (F₁ × F₂) (π (F₁ × F₂) (E₁ ×ᵇ E₂)) where
  toFun p := ⟨p.proj, (e₁ ⟨p.proj, p.snd.1⟩).2, (e₂ ⟨p.proj, p.snd.2⟩).2⟩
  invFun p := ⟨p.1, e₁.symm p.1 p.2.1, e₂.symm p.1 p.2.2⟩
  source := π (F₁ × F₂) (E₁ ×ᵇ E₂) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)
  target := (e₁.baseSet ∩ e₂.baseSet) ×ˢ univ
  map_source' _ h := ⟨h, mem_univ _⟩
  map_target' _ h := h.1
  left_inv' := by
    rintro ⟨x, v₁, v₂⟩ ⟨h₁ : x ∈ e₁.baseSet, h₂ : x ∈ e₂.baseSet⟩
    simp [h₁, h₂]
  right_inv' := by
    rintro ⟨x, w₁, w₂⟩ ⟨⟨h₁ : x ∈ e₁.baseSet, h₂ : x ∈ e₂.baseSet⟩, -⟩
    simp [h₁, h₂]
  open_target := (e₁.open_baseSet.inter e₂.open_baseSet).prod isOpen_univ
  baseSet := e₁.baseSet ∩ e₂.baseSet
  open_baseSet := e₁.open_baseSet.inter e₂.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem continuousOn_prod_comp_symm {e₁ e₁' : Pretrivialization F₁ (π F₁ E₁)}
    {e₂ e₂' : Pretrivialization F₂ (π F₂ E₂)}
    (h₁ : ContinuousOn (e₁ ∘ e₁'.toPartialEquiv.symm)
      (e₁'.target ∩ e₁'.toPartialEquiv.symm ⁻¹' e₁.source))
    (h₂ : ContinuousOn (e₂ ∘ e₂'.toPartialEquiv.symm)
      (e₂'.target ∩ e₂'.toPartialEquiv.symm ⁻¹' e₂.source)) :
    ContinuousOn (e₁.prod e₂ ∘ (e₁'.prod e₂').toPartialEquiv.symm)
      ((e₁'.prod e₂').target ∩ (e₁'.prod e₂').toPartialEquiv.symm ⁻¹' (e₁.prod e₂).source) := by
  rw [target_inter_preimage_symm_source_eq] at h₁ h₂ ⊢
  have H₁ : ContinuousOn (fun p : B × F₁ × F₂ ↦ (e₁ (e₁'.toPartialEquiv.symm (p.1, p.2.1))).2)
      (((e₁.prod e₂).baseSet ∩ (e₁'.prod e₂').baseSet) ×ˢ univ) :=
    continuous_snd.comp_continuousOn <| h₁.comp (f := fun p : B × F₁ × F₂ ↦ (p.1, p.2.1))
      (by fun_prop) fun p hp ↦ ⟨⟨hp.1.1.1, hp.1.2.1⟩, mem_univ _⟩
  have H₂ : ContinuousOn (fun p : B × F₁ × F₂ ↦ (e₂ (e₂'.toPartialEquiv.symm (p.1, p.2.2))).2)
      (((e₁.prod e₂).baseSet ∩ (e₁'.prod e₂').baseSet) ×ˢ univ) :=
    continuous_snd.comp_continuousOn <| h₂.comp (f := fun p : B × F₁ × F₂ ↦ (p.1, p.2.2))
      (by fun_prop) fun p hp ↦ ⟨⟨hp.1.1.2, hp.1.2.2⟩, mem_univ _⟩
  refine (continuousOn_fst.prodMk (H₁.prodMk H₂)).congr fun p hp ↦ ?_
  change (p.1, (e₁ ⟨p.1, e₁'.symm p.1 p.2.1⟩).2, (e₂ ⟨p.1, e₂'.symm p.1 p.2.2⟩).2) = _
  rw [e₁'.mk_symm hp.1.2.1, e₂'.mk_symm hp.1.2.2]

end Bundle.Pretrivialization

variable (F₁ E₁ F₂ E₂)
variable [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂]

/-- The fiberwise product of two fiber bundles, as a fiber prebundle. -/
noncomputable def FiberBundle.Prod.fiberPrebundle : FiberPrebundle (F₁ × F₂) (E₁ ×ᵇ E₂) where
  pretrivializationAt b :=
    (trivializationAt F₁ E₁ b).toPretrivialization.prod
      (trivializationAt F₂ E₂ b).toPretrivialization
  mem_base_pretrivializationAt b :=
    ⟨mem_baseSet_trivializationAt F₁ E₁ b, mem_baseSet_trivializationAt F₂ E₂ b⟩
  continuous_trivChange b₀ b₁ := Pretrivialization.continuousOn_prod_comp_symm
    ((trivializationAt F₁ E₁ b₁).toOpenPartialHomeomorph.symm.trans
      (trivializationAt F₁ E₁ b₀).toOpenPartialHomeomorph).continuousOn
    ((trivializationAt F₂ E₂ b₁).toOpenPartialHomeomorph.symm.trans
      (trivializationAt F₂ E₂ b₀).toOpenPartialHomeomorph).continuousOn
  totalSpaceMk_isInducing b := isInducing_const_prod.2 <|
    (FiberBundle.homeomorphAt F₁ E₁ b).isInducing.prodMap
      (FiberBundle.homeomorphAt F₂ E₂ b).isInducing

/-- The topology on the total space of the fiberwise product of two fiber bundles `E₁`, `E₂`.
It is induced from the diagonal embedding into `TotalSpace F₁ E₁ × TotalSpace F₂ E₂`,
see `FiberBundle.Prod.isInducing_diag`. -/
noncomputable instance FiberBundle.Prod.topologicalSpace :
    TopologicalSpace (TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) :=
  (FiberBundle.Prod.fiberPrebundle F₁ E₁ F₂ E₂).totalSpaceTopology

/-- The diagonal map from the total space of the fiberwise product of two fiber bundles
`E₁`, `E₂` into `TotalSpace F₁ E₁ × TotalSpace F₂ E₂` is an inducing map. -/
theorem FiberBundle.Prod.isInducing_diag :
    IsInducing (fun p ↦ (⟨p.proj, p.snd.1⟩, ⟨p.proj, p.snd.2⟩) :
      TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) → TotalSpace F₁ E₁ × TotalSpace F₂ E₂) := by
  refine isInducing_iff_nhds.2 fun x ↦ ?_
  have hx₁ := mem_baseSet_trivializationAt F₁ E₁ x.proj
  have hx₂ := mem_baseSet_trivializationAt F₂ E₂ x.proj
  rw [nhds_prod_eq, Filter.prod_eq_inf, Filter.comap_inf, Filter.comap_comap, Filter.comap_comap,
    (trivializationAt F₁ E₁ x.proj).nhds_eq_inf_comap ((Trivialization.mem_source _).2 hx₁),
    (trivializationAt F₂ E₂ x.proj).nhds_eq_inf_comap ((Trivialization.mem_source _).2 hx₂),
    ((fiberPrebundle F₁ E₁ F₂ E₂).trivializationAt x.proj).nhds_eq_inf_comap
      ((Trivialization.mem_source _).2 ⟨hx₁, hx₂⟩)]
  change _ ⊓ Filter.comap _ (𝓝 (_, _)) = _
  simp only [nhds_prod_eq, Filter.prod_eq_inf, Filter.comap_inf, Filter.comap_comap]
  exact inf_inf_distrib_left _ _ _

open FiberBundle

namespace Bundle.Trivialization

variable {F₁ E₁ F₂ E₂}
variable (e₁ : Trivialization F₁ (π F₁ E₁)) (e₂ : Trivialization F₂ (π F₂ E₂))

/-- Given trivializations `e₁`, `e₂` for fiber bundles `E₁`, `E₂` over a base `B`, the forward
function for the construction `Trivialization.prod`, the induced
trivialization for the fiberwise product of `E₁` and `E₂`. -/
def Prod.toFun' : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) → B × F₁ × F₂ :=
  fun p ↦ ⟨p.proj, (e₁ ⟨p.proj, p.snd.1⟩).2, (e₂ ⟨p.proj, p.snd.2⟩).2⟩

variable {e₁ e₂}

theorem Prod.continuous_to_fun : ContinuousOn (Prod.toFun' e₁ e₂)
    (π (F₁ × F₂) (E₁ ×ᵇ E₂) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)) := by
  let f₁ : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) → TotalSpace F₁ E₁ × TotalSpace F₂ E₂ :=
    fun p ↦ ((⟨p.proj, p.snd.1⟩ : TotalSpace F₁ E₁), (⟨p.proj, p.snd.2⟩ : TotalSpace F₂ E₂))
  let f₂ : TotalSpace F₁ E₁ × TotalSpace F₂ E₂ → (B × F₁) × B × F₂ := fun p ↦ ⟨e₁ p.1, e₂ p.2⟩
  let f₃ : (B × F₁) × B × F₂ → B × F₁ × F₂ := fun p ↦ ⟨p.1.1, p.1.2, p.2.2⟩
  have hf₁ : Continuous f₁ := (Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous
  have hf₂ : ContinuousOn f₂ (e₁.source ×ˢ e₂.source) :=
    e₁.toOpenPartialHomeomorph.continuousOn.prodMap e₂.toOpenPartialHomeomorph.continuousOn
  have hf₃ : Continuous f₃ := by fun_prop
  refine ((hf₃.comp_continuousOn hf₂).comp hf₁.continuousOn ?_).congr ?_
  · rw [e₁.source_eq, e₂.source_eq]
    exact mapsTo_preimage _ _
  rintro ⟨b, v₁, v₂⟩ ⟨hb₁, -⟩
  simp only [f₁, f₂, f₃, Prod.toFun', Prod.mk_inj, Function.comp_apply, and_true]
  rw [e₁.coe_fst]
  rw [e₁.source_eq, mem_preimage]
  exact hb₁

variable (e₁ e₂)

/-- Given trivializations `e₁`, `e₂` for fiber bundles `E₁`, `E₂` over a base `B`, the inverse
function for the construction `Trivialization.prod`, the induced
trivialization for the fiberwise product of `E₁` and `E₂`. -/
noncomputable def Prod.invFun' (p : B × F₁ × F₂) : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) :=
  ⟨p.1, e₁.symm p.1 p.2.1, e₂.symm p.1 p.2.2⟩

variable {e₁ e₂}

omit [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂] in
theorem Prod.left_inv {x : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)}
    (h : x ∈ π (F₁ × F₂) (E₁ ×ᵇ E₂) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)) :
    Prod.invFun' e₁ e₂ (Prod.toFun' e₁ e₂ x) = x :=
  (e₁.toPretrivialization.prod e₂.toPretrivialization).left_inv h

omit [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂] in
theorem Prod.right_inv {x : B × F₁ × F₂}
    (h : x ∈ (e₁.baseSet ∩ e₂.baseSet) ×ˢ (univ : Set (F₁ × F₂))) :
    Prod.toFun' e₁ e₂ (Prod.invFun' e₁ e₂ x) = x :=
  (e₁.toPretrivialization.prod e₂.toPretrivialization).right_inv h

theorem Prod.continuous_inv_fun :
    ContinuousOn (Prod.invFun' e₁ e₂) ((e₁.baseSet ∩ e₂.baseSet) ×ˢ univ) := by
  rw [(Prod.isInducing_diag F₁ E₁ F₂ E₂).continuousOn_iff]
  have H₁ : Continuous fun p : B × F₁ × F₂ ↦ ((p.1, p.2.1), (p.1, p.2.2)) := by fun_prop
  refine (e₁.continuousOn_symm.prodMap e₂.continuousOn_symm).comp H₁.continuousOn ?_
  exact fun x h ↦ ⟨⟨h.1.1, mem_univ _⟩, ⟨h.1.2, mem_univ _⟩⟩

variable (e₁ e₂)

/-- Given trivializations `e₁`, `e₂` for bundle types `E₁`, `E₂` over a base `B`, the induced
trivialization for the fiberwise product of `E₁` and `E₂`, whose base set is
`e₁.baseSet ∩ e₂.baseSet`. -/
@[simps!]
noncomputable def prod : Trivialization (F₁ × F₂) (π (F₁ × F₂) (E₁ ×ᵇ E₂)) where
  toFun := Prod.toFun' e₁ e₂
  invFun := Prod.invFun' e₁ e₂
  source := π (F₁ × F₂) (E₁ ×ᵇ E₂) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)
  target := (e₁.baseSet ∩ e₂.baseSet) ×ˢ Set.univ
  map_source' _ h := ⟨h, Set.mem_univ _⟩
  map_target' _ h := h.1
  left_inv' _ := Prod.left_inv
  right_inv' _ := Prod.right_inv
  open_source := by
    convert
      (e₁.open_source.prod e₂.open_source).preimage
        (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous
    ext x
    simp only [Trivialization.source_eq, mfld_simps]
  open_target := (e₁.open_baseSet.inter e₂.open_baseSet).prod isOpen_univ
  continuousOn_toFun := Prod.continuous_to_fun
  continuousOn_invFun := Prod.continuous_inv_fun
  baseSet := e₁.baseSet ∩ e₂.baseSet
  open_baseSet := e₁.open_baseSet.inter e₂.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem prod_symm_apply (x : B) (w₁ : F₁) (w₂ : F₂) :
    (prod e₁ e₂).toPartialEquiv.symm (x, w₁, w₂) = ⟨x, e₁.symm x w₁, e₂.symm x w₂⟩ := rfl

end Bundle.Trivialization

/-- The product of two fiber bundles is a fiber bundle. -/
@[simps] noncomputable instance FiberBundle.prod : FiberBundle (F₁ × F₂) (E₁ ×ᵇ E₂) where
  totalSpaceMk_isInducing' b := by
    rw [← (Prod.isInducing_diag F₁ E₁ F₂ E₂).of_comp_iff]
    exact (totalSpaceMk_isInducing F₁ E₁ b).prodMap (totalSpaceMk_isInducing F₂ E₂ b)
  trivializationAt' b := (trivializationAt F₁ E₁ b).prod (trivializationAt F₂ E₂ b)
  mem_baseSet_trivializationAt' b :=
    ⟨mem_baseSet_trivializationAt F₁ E₁ b, mem_baseSet_trivializationAt F₂ E₂ b⟩

end Prod

/-! ### Pullbacks of fiber bundles -/

open Bundle

section

universe u v w₁ w₂ U

variable {B : Type u} (F : Type v) (E : B → Type w₁) {B' : Type w₂}

instance [∀ x : B, TopologicalSpace (E x)] (f : B' → B) : ∀ x : B', TopologicalSpace ((f *ᵖ E) x) :=
  inferInstanceAs (∀ x, TopologicalSpace (E (f x)))

variable [TopologicalSpace B'] [TopologicalSpace B] [TopologicalSpace F] [∀ x, Nonempty (E x)]
  {K : Type U} [FunLike K B' B] [ContinuousMapClass K B' B]

namespace Bundle.Pretrivialization

variable {F E}

/-- A pretrivialization can be pulled back to a pretrivialization on the pullback bundle. -/
noncomputable def pullback (e : Pretrivialization F (π F E)) (f : K) :
    Pretrivialization F (π F ((f : B' → B) *ᵖ E)) where
  toFun z := (z.proj, (e (Pullback.lift f z)).2)
  invFun y := TotalSpace.mk' F y.1 (e.symm (f y.1) y.2)
  source := Pullback.lift f ⁻¹' e.source
  baseSet := f ⁻¹' e.baseSet
  target := (f ⁻¹' e.baseSet) ×ˢ univ
  map_source' _ h := ⟨e.mem_source.1 h, mem_univ _⟩
  map_target' _ h := e.mem_source.2 h.1
  left_inv' := fun ⟨x, v⟩ h ↦
    congrArg (TotalSpace.mk' F x) (e.symm_apply_apply_mk (b := f x) (e.mem_source.1 h) v)
  right_inv' p h := Prod.ext rfl congr($(e.apply_mk_symm h.1 p.2).2)
  open_target := ((map_continuous f).isOpen_preimage _ e.open_baseSet).prod isOpen_univ
  open_baseSet := (map_continuous f).isOpen_preimage _ e.open_baseSet
  source_eq := by
    rw [e.source_eq]
    rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem continuousOn_pullback_comp_symm {e e' : Pretrivialization F (π F E)}
    (h : ContinuousOn (e ∘ e'.toPartialEquiv.symm)
      (e'.target ∩ e'.toPartialEquiv.symm ⁻¹' e.source)) (f : K) :
    ContinuousOn (e.pullback f ∘ (e'.pullback f).toPartialEquiv.symm)
      ((e'.pullback f).target ∩ (e'.pullback f).toPartialEquiv.symm ⁻¹' (e.pullback f).source) := by
  rw [target_inter_preimage_symm_source_eq] at h ⊢
  refine (continuousOn_fst.prodMk <| continuous_snd.comp_continuousOn <|
    h.comp ((map_continuous f).prodMap continuous_id).continuousOn fun p hp ↦ hp).congr
      fun p hp ↦ ?_
  change (p.1, (e ⟨f p.1, e'.symm (f p.1) p.2⟩).2) = _
  rw [e'.mk_symm hp.1.2]
  rfl

end Bundle.Pretrivialization

variable [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]

/-- The pullback of a fiber bundle under a continuous map, as a fiber prebundle. -/
noncomputable def Pullback.fiberPrebundle (f : K) : FiberPrebundle F ((f : B' → B) *ᵖ E) where
  pretrivializationAt x := (trivializationAt F E (f x)).toPretrivialization.pullback f
  mem_base_pretrivializationAt x := mem_baseSet_trivializationAt F E (f x)
  continuous_trivChange x₀ x₁ := Pretrivialization.continuousOn_pullback_comp_symm
    (e := (trivializationAt F E (f x₀)).toPretrivialization)
    (e' := (trivializationAt F E (f x₁)).toPretrivialization)
    ((trivializationAt F E (f x₁)).toOpenPartialHomeomorph.symm.trans
      (trivializationAt F E (f x₀)).toOpenPartialHomeomorph).continuousOn f
  totalSpaceMk_isInducing x :=
    isInducing_const_prod.2 (FiberBundle.homeomorphAt F E (f x)).isInducing

/-- The topology on the total space of a pullback bundle. It is the coarsest topology for which both
the projections to the base and the map to the original bundle are continuous,
see `Pullback.TotalSpace.topologicalSpace_eq_inf`. -/
noncomputable instance Pullback.TotalSpace.topologicalSpace (f : K) :
    TopologicalSpace (TotalSpace F ((f : B' → B) *ᵖ E)) :=
  (Pullback.fiberPrebundle F E f).totalSpaceTopology

theorem inducing_pullbackTotalSpaceEmbedding (f : K) :
    IsInducing (@pullbackTotalSpaceEmbedding B F E B' f) := by
  refine isInducing_iff_nhds.2 fun x ↦ ?_
  have hx := mem_baseSet_trivializationAt F E (f x.proj)
  have hf : Filter.comap (π F ((f : B' → B) *ᵖ E)) (𝓝 x.proj) ≤
      Filter.comap (f ∘ π F ((f : B' → B) *ᵖ E)) (𝓝 (f x.proj)) := by
    rw [← Filter.comap_comap]
    exact Filter.comap_mono (map_continuous f).continuousAt.le_comap
  rw [pullbackTotalSpaceEmbedding, nhds_prod_eq, Filter.prod_eq_inf, Filter.comap_inf,
    Filter.comap_comap, Filter.comap_comap,
    (trivializationAt F E (f x.proj)).nhds_eq_inf_comap ((Trivialization.mem_source _).2 hx),
    ((Pullback.fiberPrebundle F E f).trivializationAt x.proj).nhds_eq_inf_comap
      ((Trivialization.mem_source _).2 hx),
    Filter.comap_inf, Filter.comap_comap, Filter.comap_comap, ← inf_assoc]
  exact congrArg (· ⊓ _) (inf_eq_left.2 hf).symm

/-- The topology on the total space of a pullback bundle is the coarsest topology for which both
the projections to the base and the map to the original bundle are continuous. -/
theorem Pullback.TotalSpace.topologicalSpace_eq_inf (f : K) :
    Pullback.TotalSpace.topologicalSpace F E f =
      induced TotalSpace.proj ‹_› ⊓ induced (Pullback.lift f) ‹_› := by
  rw [(inducing_pullbackTotalSpaceEmbedding F E f).eq_induced, instTopologicalSpaceProd,
    induced_inf, induced_compose, induced_compose]
  rfl

theorem Pullback.continuous_proj (f : K) : Continuous (π F ((f : B' → B) *ᵖ E)) :=
  continuous_fst.comp (inducing_pullbackTotalSpaceEmbedding F E f).continuous

theorem Pullback.continuous_lift (f : K) : Continuous (@Pullback.lift B F E B' f) :=
  continuous_snd.comp (inducing_pullbackTotalSpaceEmbedding F E f).continuous

theorem Pullback.continuous_totalSpaceMk {f : K} {x : B'} :
    Continuous (@TotalSpace.mk _ F ((f : B' → B) *ᵖ E) x) :=
  (Pullback.fiberPrebundle F E f).continuous_totalSpaceMk x

variable {E F}

set_option backward.isDefEq.respectTransparency false in
/-- A fiber bundle trivialization can be pulled back to a trivialization on the pullback bundle. -/
@[simps]
noncomputable def Bundle.Trivialization.pullback (e : Trivialization F (π F E)) (f : K) :
    Trivialization F (π F ((f : B' → B) *ᵖ E)) where
  toFun z := (z.proj, (e (Pullback.lift f z)).2)
  invFun y := TotalSpace.mk' F y.1 (e.symm (f y.1) y.2)
  source := Pullback.lift f ⁻¹' e.source
  baseSet := f ⁻¹' e.baseSet
  target := (f ⁻¹' e.baseSet) ×ˢ univ
  map_source' x h := by
    simp_rw [e.source_eq, mem_preimage, Pullback.lift_proj] at h
    simp_rw [prodMk_mem_set_prod_eq, mem_univ, and_true, mem_preimage, h]
  map_target' y h := by
    rw [mem_prod, mem_preimage] at h
    simp_rw [e.source_eq, mem_preimage, Pullback.lift_proj, h.1]
  left_inv' x h := by
    simp_rw [mem_preimage, e.mem_source, Pullback.lift_proj] at h
    simp_rw [Pullback.lift, e.symm_apply_apply_mk h]
  right_inv' x h := by
    simp_rw [mem_prod, mem_preimage, mem_univ, and_true] at h
    simp_rw [Pullback.lift_mk, e.apply_mk_symm h]
  open_source := by
    simp_rw [e.source_eq, ← preimage_comp]
    exact e.open_baseSet.preimage ((map_continuous f).comp <| Pullback.continuous_proj F E f)
  open_target := ((map_continuous f).isOpen_preimage _ e.open_baseSet).prod isOpen_univ
  open_baseSet := (map_continuous f).isOpen_preimage _ e.open_baseSet
  continuousOn_toFun :=
    (Pullback.continuous_proj F E f).continuousOn.prodMk
      (continuous_snd.comp_continuousOn <|
        e.continuousOn.comp (Pullback.continuous_lift F E f).continuousOn Subset.rfl)
  continuousOn_invFun := by
    simp_rw [(inducing_pullbackTotalSpaceEmbedding F E f).continuousOn_iff, Function.comp_def,
      pullbackTotalSpaceEmbedding]
    exact continuousOn_fst.prodMk
      (e.continuousOn_symm.comp ((map_continuous f).prodMap continuous_id).continuousOn Subset.rfl)
  source_eq := by
    rw [e.source_eq]
    rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

@[simps]
noncomputable instance FiberBundle.pullback (f : K) :
    FiberBundle F ((f : B' → B) *ᵖ E) where
  totalSpaceMk_isInducing' x :=
    (totalSpaceMk_isInducing F E (f x)).of_comp (Pullback.continuous_totalSpaceMk F E)
      (Pullback.continuous_lift F E f)
  trivializationAt' x := (trivializationAt F E (f x)).pullback f
  mem_baseSet_trivializationAt' x := mem_baseSet_trivializationAt F E (f x)

end
