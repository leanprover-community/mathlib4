/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Sébastien Gouëzel, Patrick Massot
-/
module

public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Separation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Uniform embeddings of uniform spaces.

Extension of uniform continuous functions.
-/

@[expose] public section

open Filter Function Set Uniformity Topology
open scoped SetRel

section

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w} [UniformSpace X] [UniformSpace Y] [UniformSpace Z]
  {f : X → Y}

/-!
## Uniform inducing maps
-/

lemma isUniformInducing_iff_uniformSpace {f : X → Y} :
    IsUniformInducing f ↔ ‹UniformSpace Y›.comap f = ‹UniformSpace X› := by
  rw [isUniformInducing_iff, UniformSpace.ext_iff, Filter.ext_iff]
  rfl

protected alias ⟨IsUniformInducing.comap_uniformSpace, _⟩ := isUniformInducing_iff_uniformSpace

lemma isUniformInducing_iff' {f : X → Y} :
    IsUniformInducing f ↔ UniformContinuous f ∧ comap (Prod.map f f) (𝓤 Y) ≤ 𝓤 X := by
  rw [isUniformInducing_iff, UniformContinuous, tendsto_iff_comap, le_antisymm_iff, and_comm]; rfl

protected lemma Filter.HasBasis.isUniformInducing_iff {ι ι'} {p : ι → Prop} {p' : ι' → Prop} {s s'}
    (h : (𝓤 X).HasBasis p s) (h' : (𝓤 Y).HasBasis p' s') {f : X → Y} :
    IsUniformInducing f ↔
      (∀ i, p' i → ∃ j, p j ∧ ∀ x y, (x, y) ∈ s j → (f x, f y) ∈ s' i) ∧
        (∀ j, p j → ∃ i, p' i ∧ ∀ x y, (f x, f y) ∈ s' i → (x, y) ∈ s j) := by
  simp [isUniformInducing_iff', h.uniformContinuous_iff h', (h'.comap _).le_basis_iff h, subset_def]

theorem IsUniformInducing.mk' {f : X → Y}
    (h : ∀ s, s ∈ 𝓤 X ↔ ∃ t ∈ 𝓤 Y, ∀ x y : X, (f x, f y) ∈ t → (x, y) ∈ s) : IsUniformInducing f :=
  ⟨by simp [eq_comm, Filter.ext_iff, subset_def, h]⟩

theorem IsUniformInducing.id : IsUniformInducing (@id X) :=
  ⟨by rw [← Prod.map_def, Prod.map_id, comap_id]⟩

theorem IsUniformInducing.comp {g : Y → Z} (hg : IsUniformInducing g) {f : X → Y}
    (hf : IsUniformInducing f) : IsUniformInducing (g ∘ f) :=
  ⟨by rw [← hf.comap_uniformity, ← hg.comap_uniformity, comap_comap]; rfl⟩

theorem IsUniformInducing.of_comp_iff {g : Y → Z} (hg : IsUniformInducing g) {f : X → Y} :
    IsUniformInducing (g ∘ f) ↔ IsUniformInducing f := by
  refine ⟨fun h ↦ ?_, hg.comp⟩
  rw [isUniformInducing_iff, ← hg.comap_uniformity, comap_comap, ← h.comap_uniformity,
    Function.comp_def, Function.comp_def]

theorem IsUniformInducing.basis_uniformity {f : X → Y} (hf : IsUniformInducing f) {ι : Sort*}
    {p : ι → Prop} {s : ι → Set (Y × Y)} (H : (𝓤 Y).HasBasis p s) :
    (𝓤 X).HasBasis p fun i => Prod.map f f ⁻¹' s i :=
  hf.comap_uniformity ▸ H.comap _

theorem IsUniformInducing.cauchy_map_iff {f : X → Y} (hf : IsUniformInducing f) {F : Filter X} :
    Cauchy (map f F) ↔ Cauchy F := by
  simp only [Cauchy, map_neBot_iff, prod_map_map_eq, map_le_iff_le_comap, ← hf.comap_uniformity]

theorem IsUniformInducing.of_comp {f : X → Y} {g : Y → Z} (hf : UniformContinuous f)
    (hg : UniformContinuous g) (hgf : IsUniformInducing (g ∘ f)) : IsUniformInducing f := by
  refine ⟨le_antisymm ?_ hf.le_comap⟩
  rw [← hgf.comap_uniformity, ← Prod.map_def, ← Prod.map_def, ← Prod.map_comp_map f f g g,
    ← comap_comap]
  exact comap_mono hg.le_comap

theorem IsUniformInducing.uniformContinuous {f : X → Y} (hf : IsUniformInducing f) :
    UniformContinuous f := (isUniformInducing_iff'.1 hf).1

theorem IsUniformInducing.uniformContinuous_iff {f : X → Y} {g : Y → Z} (hg : IsUniformInducing g) :
    UniformContinuous f ↔ UniformContinuous (g ∘ f) := by
  dsimp only [UniformContinuous, Tendsto]
  simp only [← hg.comap_uniformity, ← map_le_iff_le_comap, Filter.map_map, Function.comp_def]

theorem IsUniformInducing.uniformContinuousOn_iff {f : X → Y} {g : Y → Z} {S : Set X}
    (hg : IsUniformInducing g) :
    UniformContinuousOn f S ↔ UniformContinuousOn (g ∘ f) S := by
  dsimp only [UniformContinuousOn, Tendsto]
  rw [← hg.comap_uniformity, ← map_le_iff_le_comap, Filter.map_map, comp_def, comp_def]

theorem IsUniformInducing.isInducing {f : X → Y} (h : IsUniformInducing f) : IsInducing f := by
  obtain rfl := h.comap_uniformSpace
  exact .induced f

theorem IsUniformInducing.prod {X' : Type*} {Y' : Type*} [UniformSpace X'] [UniformSpace Y']
    {e₁ : X → X'} {e₂ : Y → Y'} (h₁ : IsUniformInducing e₁) (h₂ : IsUniformInducing e₂) :
    IsUniformInducing fun p : X × Y => (e₁ p.1, e₂ p.2) :=
  ⟨by simp [Function.comp_def, uniformity_prod, ← h₁.comap_uniformity, ← h₂.comap_uniformity,
    comap_inf, comap_comap]⟩

lemma IsUniformInducing.isDenseInducing (h : IsUniformInducing f) (hd : DenseRange f) :
    IsDenseInducing f where
  toIsInducing := h.isInducing
  dense := hd

lemma SeparationQuotient.isUniformInducing_mk :
    IsUniformInducing (mk : X → SeparationQuotient X) :=
  ⟨comap_mk_uniformity⟩

protected theorem IsUniformInducing.injective [T0Space X] {f : X → Y} (h : IsUniformInducing f) :
    Injective f :=
  h.isInducing.injective

/-!
## Uniform embeddings
-/

theorem isUniformEmbedding_iff' {f : X → Y} :
    IsUniformEmbedding f ↔
      Injective f ∧ UniformContinuous f ∧ comap (Prod.map f f) (𝓤 Y) ≤ 𝓤 X := by
  rw [isUniformEmbedding_iff, and_comm, isUniformInducing_iff']

theorem Filter.HasBasis.isUniformEmbedding_iff' {ι ι'} {p : ι → Prop} {p' : ι' → Prop} {s s'}
    (h : (𝓤 X).HasBasis p s) (h' : (𝓤 Y).HasBasis p' s') {f : X → Y} :
    IsUniformEmbedding f ↔ Injective f ∧
      (∀ i, p' i → ∃ j, p j ∧ ∀ x y, (x, y) ∈ s j → (f x, f y) ∈ s' i) ∧
        (∀ j, p j → ∃ i, p' i ∧ ∀ x y, (f x, f y) ∈ s' i → (x, y) ∈ s j) := by
  rw [isUniformEmbedding_iff, and_comm, h.isUniformInducing_iff h']

theorem Filter.HasBasis.isUniformEmbedding_iff {ι ι'} {p : ι → Prop} {p' : ι' → Prop} {s s'}
    (h : (𝓤 X).HasBasis p s) (h' : (𝓤 Y).HasBasis p' s') {f : X → Y} :
    IsUniformEmbedding f ↔ Injective f ∧ UniformContinuous f ∧
      (∀ j, p j → ∃ i, p' i ∧ ∀ x y, (f x, f y) ∈ s' i → (x, y) ∈ s j) := by
  simp only [h.isUniformEmbedding_iff' h', h.uniformContinuous_iff h']

theorem isUniformEmbedding_subtypeVal {p : X → Prop} :
    IsUniformEmbedding (Subtype.val : Subtype p → X) :=
  { comap_uniformity := rfl
    injective := Subtype.val_injective }

@[deprecated (since := "2026-11-10")]
alias isUniformEmbedding_subtype_val := isUniformEmbedding_subtypeVal

theorem isUniformEmbedding_set_inclusion {s t : Set X} (hst : s ⊆ t) :
    IsUniformEmbedding (inclusion hst) where
  comap_uniformity := by rw [uniformity_subtype, uniformity_subtype, comap_comap]; rfl
  injective := inclusion_injective hst

theorem IsUniformEmbedding.comp {g : Y → Z} (hg : IsUniformEmbedding g) {f : X → Y}
    (hf : IsUniformEmbedding f) : IsUniformEmbedding (g ∘ f) where
  toIsUniformInducing := hg.isUniformInducing.comp hf.isUniformInducing
  injective := hg.injective.comp hf.injective

theorem IsUniformEmbedding.of_comp_iff {g : Y → Z} (hg : IsUniformEmbedding g) {f : X → Y} :
    IsUniformEmbedding (g ∘ f) ↔ IsUniformEmbedding f := by
  simp_rw [isUniformEmbedding_iff, hg.isUniformInducing.of_comp_iff, hg.injective.of_comp_iff f]

theorem IsUniformEmbedding.of_comp {f : X → Y} {g : Y → Z} (hf : UniformContinuous f)
    (hg : UniformContinuous g) (hgf : IsUniformEmbedding (g ∘ f)) : IsUniformEmbedding f :=
  ⟨.of_comp hf hg hgf.isUniformInducing, .of_comp hgf.injective⟩

theorem Equiv.isUniformEmbedding {X Y : Type*} [UniformSpace X] [UniformSpace Y] (f : X ≃ Y)
    (h₁ : UniformContinuous f) (h₂ : UniformContinuous f.symm) : IsUniformEmbedding f :=
  isUniformEmbedding_iff'.2 ⟨f.injective, h₁, by rwa [← Equiv.prodCongr_apply, ← map_equiv_symm]⟩

theorem isUniformEmbedding_inl : IsUniformEmbedding (Sum.inl : X → X ⊕ Y) :=
  isUniformEmbedding_iff'.2 ⟨Sum.inl_injective, uniformContinuous_inl, fun s hs =>
    ⟨Prod.map Sum.inl Sum.inl '' s ∪ range (Prod.map Sum.inr Sum.inr),
      union_mem_sup (image_mem_map hs) range_mem_map,
      fun x h => by simpa [Prod.map_apply'] using h⟩⟩

theorem isUniformEmbedding_inr : IsUniformEmbedding (Sum.inr : Y → X ⊕ Y) :=
  isUniformEmbedding_iff'.2 ⟨Sum.inr_injective, uniformContinuous_inr, fun s hs =>
    ⟨range (Prod.map Sum.inl Sum.inl) ∪ Prod.map Sum.inr Sum.inr '' s,
      union_mem_sup range_mem_map (image_mem_map hs),
      fun x h => by simpa [Prod.map_apply'] using h⟩⟩

/-- If the domain of a `IsUniformInducing` map `f` is a T₀ space, then `f` is injective,
hence it is a `IsUniformEmbedding`. -/
protected theorem IsUniformInducing.isUniformEmbedding [T0Space X] {f : X → Y}
    (hf : IsUniformInducing f) : IsUniformEmbedding f :=
  ⟨hf, hf.isInducing.injective⟩

theorem isUniformEmbedding_iff_isUniformInducing [T0Space X] {f : X → Y} :
    IsUniformEmbedding f ↔ IsUniformInducing f :=
  ⟨IsUniformEmbedding.isUniformInducing, IsUniformInducing.isUniformEmbedding⟩

/-- If a map `f : X → Y` sends any two distinct points to point that are **not** related by a fixed
`s ∈ 𝓤 Y`, then `f` is uniform inducing with respect to the discrete uniformity on `X`:
the preimage of `𝓤 Y` under `Prod.map f f` is the principal filter generated by the diagonal in
`X × X`. -/
theorem comap_uniformity_of_spaced_out {X} {f : X → Y} {s : Set (Y × Y)} (hs : s ∈ 𝓤 Y)
    (hf : Pairwise fun x y => (f x, f y) ∉ s) : comap (Prod.map f f) (𝓤 Y) = 𝓟 SetRel.id := by
  refine le_antisymm ?_ (@refl_le_uniformity X (UniformSpace.comap f _))
  calc
    comap (Prod.map f f) (𝓤 Y) ≤ comap (Prod.map f f) (𝓟 s) := comap_mono (le_principal_iff.2 hs)
    _ = 𝓟 (Prod.map f f ⁻¹' s) := comap_principal
    _ ≤ 𝓟 SetRel.id := principal_mono.2 ?_
  rintro ⟨x, y⟩; simpa [not_imp_not] using @hf x y

/-- If a map `f : X → Y` sends any two distinct points to point that are **not** related by a fixed
`s ∈ 𝓤 Y`, then `f` is a uniform embedding with respect to the discrete uniformity on `X`. -/
theorem isUniformEmbedding_of_spaced_out {X} {f : X → Y} {s : Set (Y × Y)} (hs : s ∈ 𝓤 Y)
    (hf : Pairwise fun x y => (f x, f y) ∉ s) : @IsUniformEmbedding X Y ⊥ ‹_› f := by
  let _ : UniformSpace X := ⊥; have := discreteTopology_bot X
  exact IsUniformInducing.isUniformEmbedding ⟨comap_uniformity_of_spaced_out hs hf⟩

protected lemma IsUniformEmbedding.isEmbedding {f : X → Y} (h : IsUniformEmbedding f) :
    IsEmbedding f where
  toIsInducing := h.toIsUniformInducing.isInducing
  injective := h.injective

theorem IsUniformEmbedding.isDenseEmbedding {f : X → Y} (h : IsUniformEmbedding f)
    (hd : DenseRange f) : IsDenseEmbedding f :=
  { h.isEmbedding with dense := hd }

theorem isClosedEmbedding_of_spaced_out {X} [TopologicalSpace X] [DiscreteTopology X]
    [T0Space Y] {f : X → Y} {s : Set (Y × Y)} (hs : s ∈ 𝓤 Y)
    (hf : Pairwise fun x y => (f x, f y) ∉ s) : IsClosedEmbedding f := by
  rcases @DiscreteTopology.eq_bot X _ _ with rfl; let _ : UniformSpace X := ⊥
  exact
    { (isUniformEmbedding_of_spaced_out hs hf).isEmbedding with
      isClosed_range := isClosed_range_of_spaced_out hs hf }

theorem closure_image_mem_nhds_of_isUniformInducing {s : Set (X × X)} {e : X → Y} (b : Y)
    (he₁ : IsUniformInducing e) (he₂ : IsDenseInducing e) (hs : s ∈ 𝓤 X) :
    ∃ a, closure (e '' SetRel.ball s a) ∈ 𝓝 b := by
  obtain ⟨U, ⟨hU, hUo, hsymm⟩, hs⟩ :
    ∃ U, (U ∈ 𝓤 Y ∧ IsOpen U ∧ SetRel.IsSymm U) ∧ Prod.map e e ⁻¹' U ⊆ s := by
      rwa [← he₁.comap_uniformity, (uniformity_hasBasis_open_symmetric.comap _).mem_iff] at hs
  rcases he₂.dense.mem_nhds (SetRel.ball_mem_nhds b hU) with ⟨a, ha⟩
  refine ⟨a, mem_of_superset ?_
    (closure_mono <| image_mono <| SetRel.ball_mono hs a)⟩
  have ho : IsOpen (SetRel.ball U (e a)) := UniformSpace.isOpen_ball (e a) hUo
  have hab : (b, e a) ∈ U := SetRel.symm U (SetRel.mem_ball.mp ha)
  refine mem_of_superset (ho.mem_nhds <| SetRel.mem_ball.mpr hab) fun y hy => ?_
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  rcases he₂.dense.mem_nhds (inter_mem hV (ho.mem_nhds hy)) with ⟨x, hxV, hxU⟩
  exact ⟨e x, hxV, mem_image_of_mem e hxU⟩

theorem isUniformEmbedding_subtypeEmb (p : X → Prop) {e : X → Y} (ue : IsUniformEmbedding e)
    (de : IsDenseEmbedding e) : IsUniformEmbedding (IsDenseEmbedding.subtypeEmb p e) :=
  { comap_uniformity := by
      simp [comap_comap, Function.comp_def, IsDenseEmbedding.subtypeEmb, uniformity_subtype,
        ue.comap_uniformity.symm]
    injective := (de.subtype p).injective }

theorem IsUniformEmbedding.prod {X' : Type*} {Y' : Type*} [UniformSpace X'] [UniformSpace Y']
    {e₁ : X → X'} {e₂ : Y → Y'} (h₁ : IsUniformEmbedding e₁) (h₂ : IsUniformEmbedding e₂) :
    IsUniformEmbedding fun p : X × Y => (e₁ p.1, e₂ p.2) where
  toIsUniformInducing := h₁.isUniformInducing.prod h₂.isUniformInducing
  injective := h₁.injective.prodMap h₂.injective

/-- A set is complete iff its image under a uniform inducing map is complete. -/
theorem isComplete_image_iff {m : X → Y} {s : Set X} (hm : IsUniformInducing m) :
    IsComplete (m '' s) ↔ IsComplete s := by
  have fact1 : SurjOn (map m) (Iic <| 𝓟 s) (Iic <| 𝓟 <| m '' s) := surjOn_image .. |>.filter_map_Iic
  have fact2 : MapsTo (map m) (Iic <| 𝓟 s) (Iic <| 𝓟 <| m '' s) := mapsTo_image .. |>.filter_map_Iic
  simp_rw [IsComplete, imp.swap (a := Cauchy _), ← mem_Iic (b := 𝓟 _), fact1.forall fact2,
    hm.cauchy_map_iff, exists_mem_image, map_le_iff_le_comap, hm.isInducing.nhds_eq_comap]

/-- If `f : X → Y` is an `IsUniformInducing` map, the image `f '' s` of a set `s` is complete
  if and only if `s` is complete. -/
theorem IsUniformInducing.isComplete_iff {f : X → Y} {s : Set X} (hf : IsUniformInducing f) :
    IsComplete (f '' s) ↔ IsComplete s := isComplete_image_iff hf

/-- If `f : X → Y` is an `IsUniformEmbedding`, the image `f '' s` of a set `s` is complete
  if and only if `s` is complete. -/
theorem IsUniformEmbedding.isComplete_iff {f : X → Y} {s : Set X} (hf : IsUniformEmbedding f) :
    IsComplete (f '' s) ↔ IsComplete s := hf.isUniformInducing.isComplete_iff

/-- Sets of a subtype are complete iff their image under the coercion is complete. -/
theorem Subtype.isComplete_iff {p : X → Prop} {s : Set { x // p x }} :
    IsComplete s ↔ IsComplete ((↑) '' s : Set X) :=
  isUniformEmbedding_subtypeVal.isComplete_iff.symm

alias ⟨isComplete_of_complete_image, _⟩ := isComplete_image_iff

theorem completeSpace_iff_isComplete_range {f : X → Y} (hf : IsUniformInducing f) :
    CompleteSpace X ↔ IsComplete (range f) := by
  rw [completeSpace_iff_isComplete_univ, ← isComplete_image_iff hf, image_univ]

alias ⟨_, IsUniformInducing.completeSpace⟩ := completeSpace_iff_isComplete_range

lemma IsUniformInducing.isComplete_range [CompleteSpace X] (hf : IsUniformInducing f) :
    IsComplete (range f) :=
  (completeSpace_iff_isComplete_range hf).1 ‹_›

/-- If `f` is a surjective uniform inducing map,
then its domain is a complete space iff its codomain is a complete space.
See also `_root_.completeSpace_congr` for a version that assumes `f` to be an equivalence. -/
theorem IsUniformInducing.completeSpace_congr {f : X → Y} (hf : IsUniformInducing f)
    (hsurj : f.Surjective) : CompleteSpace X ↔ CompleteSpace Y := by
  rw [completeSpace_iff_isComplete_range hf, hsurj.range_eq, completeSpace_iff_isComplete_univ]

theorem SeparationQuotient.completeSpace_iff :
    CompleteSpace (SeparationQuotient X) ↔ CompleteSpace X :=
  .symm <| isUniformInducing_mk.completeSpace_congr surjective_mk

instance SeparationQuotient.instCompleteSpace [CompleteSpace X] :
    CompleteSpace (SeparationQuotient X) :=
  completeSpace_iff.2 ‹_›

/-- See also `IsUniformInducing.completeSpace_congr`
for a version that works for non-injective maps. -/
theorem completeSpace_congr {e : X ≃ Y} (he : IsUniformEmbedding e) :
    CompleteSpace X ↔ CompleteSpace Y :=
  he.completeSpace_congr e.surjective

theorem completeSpace_coe_iff_isComplete {s : Set X} : CompleteSpace s ↔ IsComplete s := by
  rw [completeSpace_iff_isComplete_range isUniformEmbedding_subtypeVal.isUniformInducing,
    Subtype.range_coe]

alias ⟨_, IsComplete.completeSpace_coe⟩ := completeSpace_coe_iff_isComplete

instance IsClosed.completeSpace_coe [CompleteSpace X] {s : Set X} [hs : IsClosed s] :
    CompleteSpace s := hs.isComplete.completeSpace_coe

theorem completeSpace_ulift_iff : CompleteSpace (ULift X) ↔ CompleteSpace X :=
  IsUniformInducing.completeSpace_congr ⟨rfl⟩ ULift.down_surjective

/-- The lift of a complete space to another universe is still complete. -/
instance ULift.instCompleteSpace [CompleteSpace X] : CompleteSpace (ULift X) :=
  completeSpace_ulift_iff.2 ‹_›

theorem completeSpace_extension {m : Y → X} (hm : IsUniformInducing m) (dense : DenseRange m)
    (h : ∀ f : Filter Y, Cauchy f → ∃ x : X, map m f ≤ 𝓝 x) : CompleteSpace X :=
  ⟨fun {f : Filter X} (hf : Cauchy f) =>
    let p : Set (X × X) → Set X → Set X := fun s t => { y : X | ∃ x : X, x ∈ t ∧ (x, y) ∈ s }
    let g := (𝓤 X).lift fun s => f.lift' (p s)
    have mp₀ : Monotone p := fun _ _ h _ _ ⟨x, xs, xa⟩ => ⟨x, xs, h xa⟩
    have mp₁ : ∀ {s}, Monotone (p s) := fun h _ ⟨y, ya, yxs⟩ => ⟨y, h ya, yxs⟩
    have : f ≤ g := le_iInf₂ fun _ hs => le_iInf₂ fun _ ht =>
      le_principal_iff.mpr <| mem_of_superset ht fun x hx => ⟨x, hx, refl_mem_uniformity hs⟩
    have : NeBot g := hf.left.mono this
    have : NeBot (comap m g) :=
      comap_neBot fun _ ht =>
        let ⟨t', ht', ht_mem⟩ := (mem_lift_sets <| monotone_lift' monotone_const mp₀).mp ht
        let ⟨_, ht'', ht'_sub⟩ := (mem_lift'_sets mp₁).mp ht_mem
        let ⟨x, hx⟩ := hf.left.nonempty_of_mem ht''
        have h₀ : NeBot (𝓝[range m] x) := dense.nhdsWithin_neBot x
        have h₁ : { y | (x, y) ∈ t' } ∈ 𝓝[range m] x :=
          @mem_inf_of_left X (𝓝 x) (𝓟 (range m)) _ <| mem_nhds_left x ht'
        have h₂ : range m ∈ 𝓝[range m] x :=
          @mem_inf_of_right X (𝓝 x) (𝓟 (range m)) _ <| Subset.refl _
        have : { y | (x, y) ∈ t' } ∩ range m ∈ 𝓝[range m] x := @inter_mem X (𝓝[range m] x) _ _ h₁ h₂
        let ⟨_, xyt', b, b_eq⟩ := h₀.nonempty_of_mem this
        ⟨b, b_eq.symm ▸ ht'_sub ⟨x, hx, xyt'⟩⟩
    have : Cauchy g :=
      ⟨‹NeBot g›, fun _ hs =>
        let ⟨s₁, hs₁, comp_s₁⟩ := comp_mem_uniformity_sets hs
        let ⟨s₂, hs₂, comp_s₂⟩ := comp_mem_uniformity_sets hs₁
        let ⟨t, ht, (prod_t : t ×ˢ t ⊆ s₂)⟩ := mem_prod_same_iff.mp (hf.right hs₂)
        have hg₁ : p (preimage Prod.swap s₁) t ∈ g :=
          mem_lift (symm_le_uniformity hs₁) <| @mem_lift' X X f _ t ht
        have hg₂ : p s₂ t ∈ g := mem_lift hs₂ <| @mem_lift' X X f _ t ht
        have hg : p (Prod.swap ⁻¹' s₁) t ×ˢ p s₂ t ∈ g ×ˢ g := @prod_mem_prod X X _ _ g g hg₁ hg₂
        (g ×ˢ g).sets_of_superset hg fun ⟨_, _⟩ ⟨⟨c₁, c₁t, hc₁⟩, ⟨c₂, c₂t, hc₂⟩⟩ =>
          have : (c₁, c₂) ∈ t ×ˢ t := ⟨c₁t, c₂t⟩
          comp_s₁ <| SetRel.prodMk_mem_comp hc₁ <| comp_s₂ <|
            SetRel.prodMk_mem_comp (prod_t this) hc₂⟩
    have : Cauchy (Filter.comap m g) := ‹Cauchy g›.comap' (le_of_eq hm.comap_uniformity) ‹_›
    let ⟨x, (hx : map m (Filter.comap m g) ≤ 𝓝 x)⟩ := h _ this
    have : ClusterPt x (map m (Filter.comap m g)) :=
      (le_nhds_iff_adhp_of_cauchy (this.map hm.uniformContinuous)).mp hx
    have : ClusterPt x g := this.mono map_comap_le
    ⟨x,
      calc
        f ≤ g := by assumption
        _ ≤ 𝓝 x := le_nhds_of_cauchy_adhp ‹Cauchy g› this
        ⟩⟩

lemma Filter.totallyBounded_map_iff {f : X → Y} {F : Filter X} (hf : IsUniformInducing f) :
    (F.map f).TotallyBounded ↔ F.TotallyBounded := by
  refine ⟨fun hs ↦ ?_, fun h ↦ h.map hf.uniformContinuous⟩
  simp_rw [(hf.basis_uniformity (basis_sets _)).filter_totallyBounded_iff]
  intro t ht
  rcases exists_subset_image_finite_and.1 (hs.exists_subset_of_mem (F.image_mem_map F.univ_mem) ht)
    with ⟨u, -, hfin, h⟩
  use u, hfin
  simp_rw [SetRel.preimage, exists_mem_image] at h
  exact h

lemma totallyBounded_image_iff {f : X → Y} {s : Set X} (hf : IsUniformInducing f) :
    TotallyBounded (f '' s) ↔ TotallyBounded s := by
  simp_rw [← totallyBounded_principal_iff, ← map_principal, totallyBounded_map_iff hf]

theorem totallyBounded_preimage {f : X → Y} {s : Set Y} (hf : IsUniformInducing f)
    (hs : TotallyBounded s) : TotallyBounded (f ⁻¹' s) :=
  (totallyBounded_image_iff hf).1 <| hs.subset <| image_preimage_subset ..

theorem Filter.totallyBounded_comap {f : X → Y} {F : Filter Y} (hf : IsUniformInducing f)
    (hF : F.TotallyBounded) : (F.comap f).TotallyBounded :=
  (totallyBounded_map_iff hf).1 <| hF.mono map_comap_le

instance CompleteSpace.sum [CompleteSpace X] [CompleteSpace Y] : CompleteSpace (X ⊕ Y) := by
  rw [completeSpace_iff_isComplete_univ, ← range_inl_union_range_inr]
  exact isUniformEmbedding_inl.isUniformInducing.isComplete_range.union
    isUniformEmbedding_inr.isUniformInducing.isComplete_range

theorem IsUniformEmbedding.discreteUniformity [DiscreteUniformity Y] {f : X → Y}
    (hf : IsUniformEmbedding f) : DiscreteUniformity X := by
  simp_rw [discreteUniformity_iff_eq_principal_setRelId, ← hf.comap_uniformity,
    DiscreteUniformity.eq_principal_setRelId, comap_principal, SetRel.id, preimage_ofPred_eq,
    hf.injective.eq_iff]

end

theorem isUniformEmbedding_comap {α : Type*} {X : Type*} {f : α → X} [u : UniformSpace X]
    (hf : Function.Injective f) : @IsUniformEmbedding α X (UniformSpace.comap f u) u f :=
  @IsUniformEmbedding.mk _ _ (UniformSpace.comap f u) _ _
    (@IsUniformInducing.mk _ _ (UniformSpace.comap f u) _ _ rfl) hf

/-- Pull back a uniform space structure by an embedding, adjusting the new uniform structure to
make sure that its topology is defeq to the original one. -/
@[instance_reducible]
def Topology.IsEmbedding.comapUniformSpace {α β} [TopologicalSpace α] [u : UniformSpace β]
    (f : α → β) (h : IsEmbedding f) : UniformSpace α :=
  (u.comap f).replaceTopology h.eq_induced

theorem Embedding.to_isUniformEmbedding {α β} [TopologicalSpace α] [u : UniformSpace β] (f : α → β)
    (h : IsEmbedding f) : @IsUniformEmbedding α β (h.comapUniformSpace f) u f :=
  let _ := h.comapUniformSpace f
  { comap_uniformity := rfl
    injective := h.injective }

section UniformExtension

variable {X : Type*} {Y : Type*} {Z : Type*} [UniformSpace X] [UniformSpace Y] [UniformSpace Z]
  {e : Y → X} (h_e : IsUniformInducing e) (h_dense : DenseRange e) {f : Y → Z}
  (h_f : UniformContinuous f)

local notation "ψ" => IsDenseInducing.extend (IsUniformInducing.isDenseInducing h_e h_dense) f

include h_e h_dense h_f in
theorem uniformly_extend_exists [CompleteSpace Z] (a : X) : ∃ c, Tendsto f (comap e (𝓝 a)) (𝓝 c) :=
  let de := h_e.isDenseInducing h_dense
  have : Cauchy (𝓝 a) := cauchy_nhds
  have : Cauchy (comap e (𝓝 a)) :=
    this.comap' (le_of_eq h_e.comap_uniformity) (de.comap_nhds_neBot _)
  have : Cauchy (map f (comap e (𝓝 a))) := this.map h_f
  CompleteSpace.complete this

theorem uniform_extend_subtype [CompleteSpace Z] {p : X → Prop} {e : X → Y} {f : X → Z} {b : Y}
    {s : Set X} (hf : UniformContinuous fun x : Subtype p => f x.val) (he : IsUniformEmbedding e)
    (hd : ∀ x : Y, x ∈ closure (range e)) (hb : closure (e '' s) ∈ 𝓝 b) (hs : IsClosed s)
    (hp : ∀ x ∈ s, p x) : ∃ c, Tendsto f (comap e (𝓝 b)) (𝓝 c) := by
  have de : IsDenseEmbedding e := he.isDenseEmbedding hd
  have de' : IsDenseEmbedding (IsDenseEmbedding.subtypeEmb p e) := de.subtype p
  have ue' : IsUniformEmbedding (IsDenseEmbedding.subtypeEmb p e) :=
    isUniformEmbedding_subtypeEmb _ he de
  have : b ∈ closure (e '' { x | p x }) :=
    (closure_mono <| monotone_image hp) (mem_of_mem_nhds hb)
  let ⟨c, hc⟩ := uniformly_extend_exists ue'.isUniformInducing de'.dense hf ⟨b, this⟩
  replace hc : Tendsto (f ∘ Subtype.val (p := p)) (((𝓝 b).comap e).comap Subtype.val) (𝓝 c) := by
    simpa only [nhds_subtype_eq_comap, comap_comap, IsDenseEmbedding.subtypeEmb_coe] using! hc
  refine ⟨c, (tendsto_comap'_iff ?_).1 hc⟩
  rw [Subtype.range_coe_subtype]
  exact ⟨_, hb, by rwa [← de.isInducing.closure_eq_preimage_closure_image, hs.closure_eq]⟩

include h_e h_f in
theorem uniformly_extend_spec [CompleteSpace Z] (a : X) : Tendsto f (comap e (𝓝 a)) (𝓝 (ψ a)) := by
  simpa only [IsDenseInducing.extend] using
    tendsto_nhds_limUnder (uniformly_extend_exists h_e ‹_› h_f _)

include h_f in
theorem uniformContinuous_uniformly_extend [CompleteSpace Z] : UniformContinuous ψ := fun d hd =>
  let ⟨s, hs, hs_comp⟩ := comp3_mem_uniformity hd
  have h_pnt : ∀ {a m}, m ∈ 𝓝 a → ∃ c ∈ f '' e ⁻¹' m, (c, ψ a) ∈ s ∧ (ψ a, c) ∈ s :=
    fun {a m} hm =>
    have nb : NeBot (map f (comap e (𝓝 a))) :=
      ((h_e.isDenseInducing h_dense).comap_nhds_neBot _).map _
    have :
      f '' (e ⁻¹' m) ∩ ({ c | (c, ψ a) ∈ s } ∩ { c | (ψ a, c) ∈ s }) ∈ map f (comap e (𝓝 a)) :=
      inter_mem (image_mem_map <| preimage_mem_comap hm)
        (uniformly_extend_spec h_e h_dense h_f _
          (inter_mem (mem_nhds_right _ hs) (mem_nhds_left _ hs)))
    nb.nonempty_of_mem this
  have : (Prod.map f f) ⁻¹' s ∈ 𝓤 Y := h_f hs
  have : (Prod.map f f) ⁻¹' s ∈ comap (Prod.map e e) (𝓤 X) := by
    rwa [← h_e.comap_uniformity] at this
  let ⟨t, ht, ts⟩ := this
  show (Prod.map ψ ψ) ⁻¹' d ∈ 𝓤 X from
    mem_of_superset (interior_mem_uniformity ht) fun ⟨x₁, x₂⟩ hx_t => by
      have : interior t ∈ 𝓝 (x₁, x₂) := isOpen_interior.mem_nhds hx_t
      let ⟨m₁, hm₁, m₂, hm₂, (hm : m₁ ×ˢ m₂ ⊆ interior t)⟩ := mem_nhds_prod_iff.mp this
      obtain ⟨_, ⟨a, ha₁, rfl⟩, _, ha₂⟩ := h_pnt hm₁
      obtain ⟨_, ⟨b, hb₁, rfl⟩, hb₂, _⟩ := h_pnt hm₂
      have : Prod.map f f (a, b) ∈ s :=
        ts <| mem_preimage.2 <| interior_subset (@hm (e a, e b) ⟨ha₁, hb₁⟩)
      exact hs_comp ⟨f a, ha₂, ⟨f b, this, hb₂⟩⟩

variable [T0Space Z]

include h_f in
theorem uniformly_extend_of_ind (b : Y) : ψ (e b) = f b :=
  IsDenseInducing.extend_eq_at _ h_f.continuous.continuousAt

theorem uniformly_extend_unique {g : X → Z} (hg : ∀ b, g (e b) = f b) (hc : Continuous g) : ψ = g :=
  IsDenseInducing.extend_unique _ hg hc

end UniformExtension

section DenseExtension

variable {X Y : Type*} [UniformSpace X] [UniformSpace Y]

theorem isUniformInducing_val (s : Set X) :
    IsUniformInducing ((↑) : s → X) := ⟨uniformity_setCoe⟩

@[simp]
theorem uniformContinuous_rangeFactorization_iff {f : X → Y} :
    UniformContinuous (rangeFactorization f) ↔ UniformContinuous f :=
  (isUniformInducing_val _).uniformContinuous_iff

theorem UniformContinuous.rangeFactorization {f : X → Y} (hf : UniformContinuous f) :
    UniformContinuous (rangeFactorization f) :=
  uniformContinuous_rangeFactorization_iff.mpr hf

@[simp]
theorem isUniformInducing_rangeFactorization_iff {f : X → Y} :
    IsUniformInducing (rangeFactorization f) ↔ IsUniformInducing f :=
  (isUniformInducing_val (range f)).of_comp_iff.symm

theorem IsUniformInducing.rangeFactorization {f : X → Y} (hf : IsUniformInducing f) :
    IsUniformInducing (rangeFactorization f) :=
  isUniformInducing_rangeFactorization_iff.2 hf

namespace Dense

variable {s : Set X} {f : s → Y}

theorem extend_exists [CompleteSpace Y] (hs : Dense s) (hf : UniformContinuous f) (a : X) :
    ∃ b, Tendsto f (comap (↑) (𝓝 a)) (𝓝 b) :=
  uniformly_extend_exists (isUniformInducing_val s) hs.denseRange_subtypeVal hf a

theorem extend_spec [CompleteSpace Y] (hs : Dense s) (hf : UniformContinuous f) (a : X) :
    Tendsto f (comap (↑) (𝓝 a)) (𝓝 (hs.extend f a)) :=
  uniformly_extend_spec (isUniformInducing_val s) hs.denseRange_subtypeVal hf a

theorem uniformContinuous_extend [CompleteSpace Y] (hs : Dense s) (hf : UniformContinuous f) :
    UniformContinuous (hs.extend f) :=
  uniformContinuous_uniformly_extend (isUniformInducing_val s) hs.denseRange_subtypeVal hf

variable [T0Space Y]

theorem extend_of_ind (hs : Dense s) (hf : UniformContinuous f) (x : s) :
    hs.extend f x = f x :=
  IsDenseInducing.extend_eq_at _ hf.continuous.continuousAt

end Dense

lemma IsDenseInducing.isUniformInducing_extend {Z : Type*} [UniformSpace Z]
    [CompleteSpace Y] [CompleteSpace Z] {i : X → Y} {f : X → Z}
    (hid : IsDenseInducing i) (hi : IsUniformInducing i) (h : IsUniformInducing f) :
    IsUniformInducing (hid.extend f) := by
  let sf := SeparationQuotient.mk ∘ f
  have : CompleteSpace (closure (range sf)) :=
    isClosed_closure.isComplete.completeSpace_coe
  let ff : X → closure (range sf) := inclusion subset_closure ∘ rangeFactorization sf
  have hgu : IsUniformInducing ff :=
    (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing.comp
      (SeparationQuotient.isUniformInducing_mk.comp h).rangeFactorization
  have hgd : DenseRange ff :=
    ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  have hg : IsDenseInducing ff := hgu.isDenseInducing hgd
  let fwd := hid.extend ff
  have hfwd : UniformContinuous fwd :=
    uniformContinuous_uniformly_extend hi hid.dense hgu.uniformContinuous
  have hg' : UniformContinuous (hg.extend i) :=
    uniformContinuous_uniformly_extend hgu hgd hi.uniformContinuous
  have key : SeparationQuotient.mk ∘ hg.extend i ∘ fwd = SeparationQuotient.mk := by
    ext x
    induction x using isClosed_property hid.dense
    · exact isClosed_eq (SeparationQuotient.continuous_mk.comp (hg'.comp hfwd).continuous)
        SeparationQuotient.continuous_mk
    · simpa [fwd, hid.extend_eq hgu.uniformContinuous.continuous]
        using hg.inseparable_extend hi.uniformContinuous.continuous.continuousAt
  have hfu : IsUniformInducing fwd := by
    refine IsUniformInducing.of_comp hfwd (SeparationQuotient.uniformContinuous_mk.comp hg') ?_
    rw [Function.comp_assoc, key]
    exact SeparationQuotient.isUniformInducing_mk
  have hrr : range (SeparationQuotient.mk ∘ hid.extend f) ⊆
      closure (range (SeparationQuotient.mk ∘ f)) := by
    refine ((SeparationQuotient.continuous_mk.comp (uniformContinuous_uniformly_extend hi hid.dense
      h.uniformContinuous).continuous).range_subset_closure_image_dense hid.dense).trans
      (closure_mono (subset_of_eq ?_))
    rw [← range_comp]
    apply congrArg range
    funext x
    simpa using (hid.inseparable_extend h.uniformContinuous.continuous.continuousAt)
  suffices Subtype.val ∘ fwd = SeparationQuotient.mk ∘ hid.extend f by
    rw [← SeparationQuotient.isUniformInducing_mk.of_comp_iff, ← this]
    exact (isUniformInducing_val _).comp hfu
  rw [← subtypeVal_comp_rangeFactorization (SeparationQuotient.mk ∘ hid.extend f),
    ← val_comp_inclusion hrr, Function.comp_assoc, Subtype.val_injective.comp_left.eq_iff]
  refine hid.extend_unique ?_ ?_
  · simp [ff, hid.inseparable_extend h.uniformContinuous.continuous.continuousAt, sf]
  · exact (continuous_inclusion hrr).comp
      (SeparationQuotient.continuous_mk.comp (uniformContinuous_uniformly_extend hi hid.dense
        h.uniformContinuous).continuous).rangeFactorization

end DenseExtension
