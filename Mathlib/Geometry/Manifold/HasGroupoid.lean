/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Charted spaces with a given structure groupoid
-/

@[expose] public section

noncomputable section

open TopologicalSpace Topology

universe u

variable {H : Type u} {H' : Type*} {M : Type*} {M' : Type*} {M'' : Type*}

open Set OpenPartialHomeomorph

open scoped Manifold

section HasGroupoid

variable [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A charted space is compatible with a groupoid `G` if the changes of coordinates between its
preferred charts belong to the groupoid. -/
class HasGroupoid {H : Type*} [TopologicalSpace H] (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (G : StructureGroupoid H) : Prop where
  chartAt_symm_trans_chartAt_mem : ∀ x y : M,
    ((chartAt H x).symm ≫ₕ chartAt H y).toPartialHomeomorph ∈ G

@[deprecated "Use `HasGroupoid.chartAt_symm_trans_chartAt_mem` or
  `StructureGroupoid.compatible_of_mem_maximalAtlas` instead." (since := "2026-12-23")]
theorem HasGroupoid.compatible {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {G : StructureGroupoid H} [h : HasGroupoid M G]
    {e e' : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) (he' : e' ∈ atlas H M) :
    (e.symm ≫ₕ e').toPartialHomeomorph ∈ G := by
  obtain ⟨x, rfl⟩ := he
  obtain ⟨y, rfl⟩ := he'
  exact h.chartAt_symm_trans_chartAt_mem x y

/-- Reformulate in the `StructureGroupoid` namespace the compatibility condition of charts in a
charted space admitting a structure groupoid, to make it more easily accessible with dot
notation. -/
theorem StructureGroupoid.chartAt_symm_trans_chartAt_mem {H : Type*} [TopologicalSpace H]
    (G : StructureGroupoid H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [HasGroupoid M G]
    (x y : M) : ((chartAt H x).symm ≫ₕ chartAt H y).toPartialHomeomorph ∈ G :=
  HasGroupoid.chartAt_symm_trans_chartAt_mem x y

@[deprecated "Use `StructureGroupoid.chartAt_symm_trans_chartAt_mem` or
  `StructureGroupoid.compatible_of_mem_maximalAtlas` instead." (since := "2026-12-23")]
theorem StructureGroupoid.compatible {H : Type*} [TopologicalSpace H] (G : StructureGroupoid H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [HasGroupoid M G]
    {e e' : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) (he' : e' ∈ atlas H M) :
    (e.symm ≫ₕ e').toPartialHomeomorph ∈ G :=
  HasGroupoid.compatible he he'

theorem hasGroupoid_of_le {G₁ G₂ : StructureGroupoid H} (h : HasGroupoid M G₁) (hle : G₁ ≤ G₂) :
    HasGroupoid M G₂ :=
  ⟨fun x y ↦ hle (h.chartAt_symm_trans_chartAt_mem x y)⟩

theorem hasGroupoid_inf_iff {G₁ G₂ : StructureGroupoid H} : HasGroupoid M (G₁ ⊓ G₂) ↔
    HasGroupoid M G₁ ∧ HasGroupoid M G₂ :=
  ⟨(fun h ↦ ⟨hasGroupoid_of_le h inf_le_left, hasGroupoid_of_le h inf_le_right⟩),
  fun ⟨h1, h2⟩ ↦ { chartAt_symm_trans_chartAt_mem := fun x y ↦
    ⟨h1.chartAt_symm_trans_chartAt_mem x y, h2.chartAt_symm_trans_chartAt_mem x y⟩ }⟩

theorem hasGroupoid_of_pregroupoid (PG : Pregroupoid H)
    (h : ∀ x y : M, PG.property ((chartAt H x).symm ≫ₕ chartAt H y)
      ((chartAt H x).symm ≫ₕ chartAt H y).source) :
    HasGroupoid M PG.groupoid :=
  ⟨fun x y ↦ mem_groupoid_of_pregroupoid.mpr ⟨h x y, h y x⟩⟩

/-- The trivial charted space structure on the model space is compatible with any groupoid. -/
instance hasGroupoid_model_space (H : Type*) [TopologicalSpace H] (G : StructureGroupoid H) :
    HasGroupoid H G where
  chartAt_symm_trans_chartAt_mem _ _ := by simpa using! G.id_mem

/-- Any charted space structure is compatible with the groupoid of all partial
homeomorphisms. -/
instance hasGroupoid_continuousGroupoid : HasGroupoid M (continuousGroupoid H) := by
  refine ⟨fun _ _ ↦ ?_⟩
  rw [continuousGroupoid, mem_groupoid_of_pregroupoid]
  simp

section MaximalAtlas

variable (G : StructureGroupoid H)

variable (M) in
/-- Given a charted space admitting a structure groupoid, the maximal atlas associated to this
structure groupoid is the set of all charts that are compatible with the preferred charts, i.e.,
such that changing coordinates with `chartAt H x` gives an element of the groupoid. -/
def StructureGroupoid.maximalAtlas : Set (OpenPartialHomeomorph M H) :=
  { e | ∀ x : M, (e.symm ≫ₕ chartAt H x).toPartialHomeomorph ∈ G ∧
    ((chartAt H x).symm ≫ₕ e).toPartialHomeomorph ∈ G }

/-- The preferred charts belong to the maximal atlas for any structure groupoid. -/
theorem StructureGroupoid.chart_mem_maximalAtlas [HasGroupoid M G] (x : M) :
    chartAt H x ∈ G.maximalAtlas M :=
  fun y ↦ ⟨G.chartAt_symm_trans_chartAt_mem x y, G.chartAt_symm_trans_chartAt_mem y x⟩

/-- The elements of the atlas belong to the maximal atlas for any structure groupoid. -/
@[deprecated StructureGroupoid.chart_mem_maximalAtlas +typeChanged (since := "2026-12-23")]
theorem StructureGroupoid.subset_maximalAtlas [HasGroupoid M G] : atlas H M ⊆ G.maximalAtlas M :=
  range_subset_iff.2 G.chart_mem_maximalAtlas

variable {G}

theorem mem_maximalAtlas_iff {e : OpenPartialHomeomorph M H} :
    e ∈ G.maximalAtlas M ↔ ∀ x : M, (e.symm ≫ₕ chartAt H x).toPartialHomeomorph ∈ G ∧
      ((chartAt H x).symm ≫ₕ e).toPartialHomeomorph ∈ G :=
  Iff.rfl

theorem StructureGroupoid.compatible_of_mem_maximalAtlas_right
    {e' : OpenPartialHomeomorph M H} {x : M}
    (he' : e' ∈ G.maximalAtlas M) : ((chartAt H x).symm ≫ₕ e').toPartialHomeomorph ∈ G :=
  (he' x).2

theorem StructureGroupoid.compatible_of_mem_maximalAtlas_left
    {e' : OpenPartialHomeomorph M H} {x : M}
    (he' : e' ∈ G.maximalAtlas M) : (e'.symm ≫ₕ chartAt H x).toPartialHomeomorph ∈ G :=
  (he' x).1

/-- Changing coordinates between two elements of the maximal atlas gives rise to an element
of the structure groupoid. -/
theorem StructureGroupoid.compatible_of_mem_maximalAtlas {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ G.maximalAtlas M) (he' : e' ∈ G.maximalAtlas M) :
    (e.symm ≫ₕ e').toPartialHomeomorph ∈ G := by
  refine G.locality fun x hx ↦ ?_
  set f := chartAt (H := H) (e.symm x)
  let s := e.target ∩ e.symm ⁻¹' f.source
  have hs : IsOpen s := by
    apply e.symm.continuousOn_toFun.isOpen_inter_preimage <;> apply open_source
  have xs : x ∈ s := by
    simp only [s, f, mem_inter_iff, mem_preimage, mem_chart_source, and_true]
    exact ((mem_inter_iff _ _ _).1 hx).1
  refine ⟨s, hs, xs, ?_⟩
  have A : (e.symm ≫ₕ f).toPartialHomeomorph ∈ G := (he _).1
  have B : (f.symm ≫ₕ e').toPartialHomeomorph ∈ G := (he' _).2
  have C : ((e.symm ≫ₕ f) ≫ₕ f.symm ≫ₕ e').toPartialHomeomorph ∈ G := G.trans A B
  have D : (e.symm ≫ₕ f) ≫ₕ f.symm ≫ₕ e' ≈ (e.symm ≫ₕ e').restr s := calc
    (e.symm ≫ₕ f) ≫ₕ f.symm ≫ₕ e' = e.symm ≫ₕ (f ≫ₕ f.symm) ≫ₕ e' := by simp [trans_assoc]
    _ ≈ e.symm ≫ₕ ofSet f.source f.open_source ≫ₕ e' :=
      EqOnSource.trans' (refl _) (EqOnSource.trans' (self_trans_symm _) (refl _))
    _ ≈ (e.symm ≫ₕ ofSet f.source f.open_source) ≫ₕ e' := by rw [trans_assoc]
    _ ≈ e.symm.restr s ≫ₕ e' := by rw [trans_of_set']; apply refl
    _ ≈ (e.symm ≫ₕ e').restr s := by rw [restr_trans]
  rw [← toPartialHomeomorph_restr' _ hs]
  exact G.mem_of_eqOnSource C (EqOnSource.toPartialHomeomorph (Setoid.symm D))

open OpenPartialHomeomorph in
/-- The maximal atlas of a structure groupoid is stable under equivalence. -/
lemma StructureGroupoid.mem_maximalAtlas_of_eqOnSource {e e' : OpenPartialHomeomorph M H}
    (h : e' ≈ e) (he : e ∈ G.maximalAtlas M) : e' ∈ G.maximalAtlas M := by
  intro x
  obtain ⟨l, r⟩ := he x
  exact ⟨G.mem_of_eqOnSource l <| EqOnSource.toPartialHomeomorph <|
      EqOnSource.trans' (EqOnSource.symm' h) (chartAt H x).eqOnSource_refl,
    G.mem_of_eqOnSource r <| EqOnSource.toPartialHomeomorph <|
      EqOnSource.trans' (chartAt H x).symm.eqOnSource_refl h⟩

variable (G)

/-- In the model space, the identity is in any maximal atlas. -/
theorem StructureGroupoid.id_mem_maximalAtlas : OpenPartialHomeomorph.refl H ∈ G.maximalAtlas H :=
  fun x ↦ by
    rw [chartAt_self_eq]
    exact ⟨by simpa using! G.id_mem, by simpa using! G.id_mem⟩

/-- In the model space, any element of the groupoid is in the maximal atlas. -/
theorem StructureGroupoid.mem_maximalAtlas_of_mem_groupoid {f : OpenPartialHomeomorph H H}
    (hf : f.toPartialHomeomorph ∈ G) : f ∈ G.maximalAtlas H := by
  intro x
  rw [chartAt_self_eq]
  exact ⟨G.trans (G.symm hf) G.id_mem, G.trans (G.symm G.id_mem) hf⟩

theorem StructureGroupoid.maximalAtlas_mono {G G' : StructureGroupoid H} (h : G ≤ G') :
    G.maximalAtlas M ⊆ G'.maximalAtlas M :=
  fun _ he x ↦ ⟨h (he x).1, h (he x).2⟩

omit [ChartedSpace H M] in
private theorem restr_mem_maximalAtlas_aux1 [ClosedUnderRestriction G]
    {e e' : OpenPartialHomeomorph M H} (he' : (e.symm ≫ₕ e').toPartialHomeomorph ∈ G)
    {s : Set M} (hs : IsOpen s) :
    ((e.restr s).symm ≫ₕ e').toPartialHomeomorph ∈ G := by
  have hs'' : IsOpen (e '' (e.source ∩ s)) := by
    rw [isOpen_image_iff_of_subset_source _ inter_subset_left]
    exact e.open_source.inter hs
  have : ((e.restr (e.source ∩ s)).symm ≫ₕ e').toPartialHomeomorph ∈ G := by
    apply G.mem_of_eqOnSource (closedUnderRestriction' he' _)
    exact (e.restr_symm_trans (e.open_source.inter hs) hs'' inter_subset_left).toPartialHomeomorph
  refine G.mem_of_eqOnSource this (EqOnSource.toPartialHomeomorph ?_)
  exact EqOnSource.trans' (Setoid.symm e.restr_inter_source).symm' (eqOnSource_refl e')

omit [ChartedSpace H M] in
private theorem restr_mem_maximalAtlas_aux2 [ClosedUnderRestriction G]
    {e e' : OpenPartialHomeomorph M H} (he' : (e'.symm ≫ₕ e).toPartialHomeomorph ∈ G)
    {s : Set M} (hs : IsOpen s) :
    (e'.symm ≫ₕ e.restr s).toPartialHomeomorph ∈ G :=
  G.mem_of_eqOnSource (closedUnderRestriction' he' _)
    (e.symm_trans_restr e' hs).toPartialHomeomorph

/-- If a structure groupoid `G` is closed under restriction, for any chart `e` in the maximal atlas,
the restriction `e.restr s` to an open set `s` is also in the maximal atlas. -/
theorem restr_mem_maximalAtlas [ClosedUnderRestriction G]
    {e : OpenPartialHomeomorph M H} (he : e ∈ G.maximalAtlas M) {s : Set M} (hs : IsOpen s) :
    e.restr s ∈ G.maximalAtlas M :=
  fun x ↦ ⟨restr_mem_maximalAtlas_aux1 G (he x).1 hs,
    restr_mem_maximalAtlas_aux2 G (he x).2 hs⟩

/-- If `G` is closed under restriction, the transition function between the restrictions of two
charts `e` and `e'` in the maximal atlas lies in `G`. -/
theorem StructureGroupoid.trans_restricted {e e' : OpenPartialHomeomorph M H}
    {G : StructureGroupoid H} (he : e ∈ G.maximalAtlas M) (he' : e' ∈ G.maximalAtlas M)
    [ClosedUnderRestriction G] {s : Opens M} (hs : Nonempty s) :
    ((e.subtypeRestr hs).symm ≫ₕ e'.subtypeRestr hs).toPartialHomeomorph ∈ G :=
  G.mem_of_eqOnSource
    (closedUnderRestriction' (G.compatible_of_mem_maximalAtlas he he') _)
    (e.subtypeRestr_symm_trans_subtypeRestr hs e').toPartialHomeomorph

end MaximalAtlas

section Singleton

variable {X : Type*} [TopologicalSpace X]

namespace OpenPartialHomeomorph

variable (e : OpenPartialHomeomorph X H)

/-- If a single open partial homeomorphism `e` from a space `X` into `H` has source covering the
whole space `X`, then that open partial homeomorphism induces an `H`-charted space structure on `X`.
(This condition is equivalent to `e` being an open embedding of `X` into `H`; see
`IsOpenEmbedding.singletonChartedSpace`.) -/
@[instance_reducible]
def singletonChartedSpace (h : e.source = Set.univ) : ChartedSpace H X where
  chartAt _ := e
  mem_chart_source _ := by rw [h]; apply mem_univ

@[simp, mfld_simps]
theorem singletonChartedSpace_chartAt_eq (h : e.source = Set.univ) {x : X} :
    @chartAt H _ X _ (e.singletonChartedSpace h) x = e :=
  rfl

theorem singletonChartedSpace_chartAt_source (h : e.source = Set.univ) {x : X} :
    (@chartAt H _ X _ (e.singletonChartedSpace h) x).source = Set.univ :=
  h

@[deprecated singletonChartedSpace_chartAt_eq +typeChanged (since := "2026-12-23")]
theorem singletonChartedSpace_mem_atlas_eq (h : e.source = Set.univ)
    (e' : OpenPartialHomeomorph X H) (h' : e' ∈ @atlas H _ X _ (e.singletonChartedSpace h)) :
    e' = e := by
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- Given an open partial homeomorphism `e` from a space `X` into `H`, if its source covers the
whole space `X`, then the induced charted space structure on `X` is `HasGroupoid G` for any
structure groupoid `G` which is closed under restrictions. -/
theorem singleton_hasGroupoid (h : e.source = Set.univ) (G : StructureGroupoid H)
    [ClosedUnderRestriction G] :
    letI := e.singletonChartedSpace h
    HasGroupoid X G :=
  { __ := e.singletonChartedSpace h
    chartAt_symm_trans_chartAt_mem := by
      intro x y
      change (e.symm ≫ₕ e).toPartialHomeomorph ∈ G
      refine G.mem_of_eqOnSource ?_ e.symm_trans_self.toPartialHomeomorph
      have hle : idRestrGroupoid ≤ G := (closedUnderRestriction_iff_id_le G).mp (by assumption)
      exact StructureGroupoid.le_iff.mp hle _ (idRestrGroupoid_mem e.target) }

end OpenPartialHomeomorph

namespace Topology.IsOpenEmbedding

variable [Nonempty X]

/-- An open embedding of `X` into `H` induces an `H`-charted space structure on `X`.
See `OpenPartialHomeomorph.singletonChartedSpace`. -/
@[instance_reducible]
def singletonChartedSpace {f : X → H} (h : IsOpenEmbedding f) : ChartedSpace H X :=
  (h.toOpenPartialHomeomorph f).singletonChartedSpace (toOpenPartialHomeomorph_source _ _)

theorem singletonChartedSpace_chartAt_eq {f : X → H} (h : IsOpenEmbedding f) {x : X} :
    ⇑(@chartAt H _ X _ h.singletonChartedSpace x) = f :=
  rfl

theorem singleton_hasGroupoid {f : X → H} (h : IsOpenEmbedding f) (G : StructureGroupoid H)
    [ClosedUnderRestriction G] : @HasGroupoid _ _ _ _ h.singletonChartedSpace G :=
  (h.toOpenPartialHomeomorph f).singleton_hasGroupoid (toOpenPartialHomeomorph_source _ _) G

end Topology.IsOpenEmbedding

end Singleton

namespace TopologicalSpace.Opens

open TopologicalSpace

variable (G : StructureGroupoid H) [HasGroupoid M G]
variable (s : Opens M)

/-- An open subset of a charted space is naturally a charted space. -/
protected instance instChartedSpace : ChartedSpace H s where
  chartAt x := (chartAt H x.val).subtypeRestr ⟨x⟩
  mem_chart_source x := ⟨trivial, mem_chart_source H x.val⟩

lemma chartAt_eq {s : Opens M} {x : s} : chartAt H x = (chartAt H x.val).subtypeRestr ⟨x⟩ := rfl

/-- If `s` is a non-empty open subset of `M`, every chart of `s` is the restriction
of some chart on `M`. -/
@[deprecated chartAt_eq +typeChanged (since := "2026-12-23")]
lemma chart_eq {s : Opens M} (hs : Nonempty s) {e : OpenPartialHomeomorph s H}
    (he : e ∈ atlas H s) : ∃ x : s, e = (chartAt H (x : M)).subtypeRestr hs := by
  obtain ⟨x, rfl⟩ := he
  exact ⟨x, rfl⟩

/-- If `t` is a non-empty open subset of `H`,
every chart of `t` is the restriction of some chart on `H`. -/
@[deprecated chartAt_eq +typeChanged (since := "2026-12-23")]
lemma chart_eq' {t : Opens H} (ht : Nonempty t) {e' : OpenPartialHomeomorph t H}
    (he' : e' ∈ atlas H t) : ∃ x : t, e' = (chartAt H ↑x).subtypeRestr ht :=
  chart_eq ht he'

/-- If a groupoid `G` is `ClosedUnderRestriction`, then an open subset of a space which is
`HasGroupoid G` is naturally `HasGroupoid G`. -/
protected instance instHasGroupoid [ClosedUnderRestriction G] : HasGroupoid s G where
  chartAt_symm_trans_chartAt_mem := by
    intro x x'
    refine G.mem_of_eqOnSource ?_
      (subtypeRestr_symm_trans_subtypeRestr (s := s) _ (chartAt H x)
        (chartAt H x')).toPartialHomeomorph
    exact closedUnderRestriction' (G.chartAt_symm_trans_chartAt_mem _ _) _

theorem chartAt_target_eq (U : Opens M) (x : U) :
    (chartAt H x).target = (chartAt H x.val).target ∩ (chartAt H x.val).symm ⁻¹' U :=
  (chartAt H x.val).subtypeRestr_target ⟨x⟩

theorem chartAt_target_mem_nhdsWithin (U : Opens M) (x : U) :
    (chartAt H x).target ∈ 𝓝[(chartAt H x.val).target] (chartAt H x.val x.val) := by
  rw [chartAt_target_eq]
  refine Filter.inter_mem self_mem_nhdsWithin ?_
  rw [← Filter.mem_map, (chartAt H x.val).symm_map_nhdsWithin_target (mem_chart_source H x.val)]
  exact U.isOpen.mem_nhds x.property

theorem chartAt_subtypeVal_symm_eventuallyEq (U : Opens M) {x : U} :
    (chartAt H x.val).symm =ᶠ[𝓝[(chartAt H x.val).target] (chartAt H x.val x.val)]
      Subtype.val ∘ (chartAt H x).symm :=
  Filter.eventuallyEq_of_mem (U.chartAt_target_mem_nhdsWithin x)
    ((chartAt H x.val).subtypeRestr_symm_eqOn ⟨x⟩)

@[deprecated (since := "2026-11-10")]
alias chartAt_subtype_val_symm_eventuallyEq := chartAt_subtypeVal_symm_eventuallyEq

theorem chartAt_inclusion_symm_eventuallyEq {U V : Opens M} (hUV : U ≤ V) {x : U} :
    (chartAt H (Opens.inclusion hUV x)).symm
      =ᶠ[𝓝[(chartAt H (Opens.inclusion hUV x)).target]
        (chartAt H (Opens.inclusion hUV x) (Set.inclusion hUV x))]
    Opens.inclusion hUV ∘ (chartAt H x).symm := by
  have : (chartAt H x).target ∈
      𝓝[(chartAt H (Opens.inclusion hUV x)).target] (chartAt H x.val x.val) :=
    nhdsWithin_mono _ ((chartAt H x.val).subtypeRestr_target_subset ⟨Opens.inclusion hUV x⟩)
      (U.chartAt_target_mem_nhdsWithin x)
  exact Filter.eventuallyEq_of_mem this <| (chartAt H x.val).subtypeRestr_symm_eqOn_of_le ⟨x⟩
    ⟨Opens.inclusion hUV x⟩ hUV
end TopologicalSpace.Opens

/--
Restricting a chart in the maximal atlas of `M` to an open subset `s` yields a chart in the maximal
atlas of `s`.

NB. Even if we start with a preferred chart of `M`, the restriction need not be a preferred chart
of `s`: by definition, these are precisely the restrictions of the preferred charts at `x ∈ s`.
-/
lemma StructureGroupoid.subtypeRestr_mem_maximalAtlas {e : OpenPartialHomeomorph M H}
    {G : StructureGroupoid H} (he : e ∈ G.maximalAtlas M) {s : Opens M} (hs : Nonempty s)
    [HasGroupoid M G] [ClosedUnderRestriction G] : e.subtypeRestr hs ∈ G.maximalAtlas s :=
  -- `chartAt H y` is the restriction of the chart of `M` at `y`; the transition functions between
  -- the unrestricted charts lie in the groupoid, and the transition functions of the restrictions
  -- are the restrictions of the transition functions.
  fun y ↦ ⟨G.trans_restricted he (G.chart_mem_maximalAtlas (y : M)) hs,
    G.trans_restricted (G.chart_mem_maximalAtlas (y : M)) he hs⟩

/-! ## Structomorphisms -/

/-- A `G`-diffeomorphism between two charted spaces is a homeomorphism which, when read in the
charts, belongs to `G`. We avoid the word diffeomorph as it is too related to the smooth category,
and use structomorph instead. -/
structure Structomorph (G : StructureGroupoid H) (M : Type*) (M' : Type*) [TopologicalSpace M]
  [TopologicalSpace M'] [ChartedSpace H M] [ChartedSpace H M'] extends Homeomorph M M' where
  chartAt_symm_trans_chartAt_mem : ∀ (x : M) (y : M'),
    ((chartAt H x).symm ≫ₕ toHomeomorph.toOpenPartialHomeomorph ≫ₕ
      chartAt H y).toPartialHomeomorph ∈ G

variable [TopologicalSpace M'] [TopologicalSpace M''] {G : StructureGroupoid H} [ChartedSpace H M']
  [ChartedSpace H M'']

@[deprecated Structomorph.chartAt_symm_trans_chartAt_mem +typeChanged (since := "2026-12-23")]
theorem Structomorph.mem_groupoid (e : Structomorph G M M') (c : OpenPartialHomeomorph M H)
    (c' : OpenPartialHomeomorph M' H) (hc : c ∈ atlas H M) (hc' : c' ∈ atlas H M') :
    (c.symm ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c').toPartialHomeomorph ∈ G := by
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨y, rfl⟩ := hc'
  exact e.chartAt_symm_trans_chartAt_mem x y

/-- The identity is a diffeomorphism of any charted space, for any groupoid. -/
def Structomorph.refl (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [HasGroupoid M G] :
    Structomorph G M M where
  toHomeomorph := Homeomorph.refl M
  chartAt_symm_trans_chartAt_mem x y := by simp [G.chartAt_symm_trans_chartAt_mem]

/-- The inverse of a structomorphism is a structomorphism. -/
def Structomorph.symm (e : Structomorph G M M') : Structomorph G M' M where
  toHomeomorph := e.toHomeomorph.symm
  chartAt_symm_trans_chartAt_mem x y := by
    have : (chartAt H x).symm ≫ₕ e.toHomeomorph.symm.toOpenPartialHomeomorph ≫ₕ chartAt H y =
        ((chartAt H y).symm ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph ≫ₕ chartAt H x).symm := by
      simp [OpenPartialHomeomorph.trans_assoc, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    rw [this]
    exact G.symm <| e.chartAt_symm_trans_chartAt_mem y x

/-- The composition of structomorphisms is a structomorphism. -/
def Structomorph.trans (e : Structomorph G M M') (e' : Structomorph G M' M'') :
    Structomorph G M M'' :=
  { Homeomorph.trans e.toHomeomorph e'.toHomeomorph with
    chartAt_symm_trans_chartAt_mem p q := by
      /- Let c and c' be two charts in M and M''. We want to show that e' ∘ e is smooth in these
      charts, around any point x. For this, let y = e (c⁻¹ x), and consider a chart g around y.
      Then g ∘ e ∘ c⁻¹ and c' ∘ e' ∘ g⁻¹ are both smooth as e and e' are structomorphisms, so
      their composition is smooth, and it coincides with c' ∘ e' ∘ e ∘ c⁻¹ around x. -/
      let c := chartAt H p
      let c' := chartAt H q
      refine G.locality fun x hx ↦ ?_
      let f₁ := e.toHomeomorph.toOpenPartialHomeomorph
      let f₂ := e'.toHomeomorph.toOpenPartialHomeomorph
      let f := (e.toHomeomorph.trans e'.toHomeomorph).toOpenPartialHomeomorph
      have feq : f = f₁ ≫ₕ f₂ := Homeomorph.trans_toOpenPartialHomeomorph _ _
      -- define the chart g around y
      let y := (c.symm ≫ₕ f₁) x
      let g := chartAt (H := H) y
      have hg₂ := mem_chart_source (H := H) y
      let s := (c.symm ≫ₕ f₁).source ∩ c.symm ≫ₕ f₁ ⁻¹' g.source
      have open_s : IsOpen s := by
        apply (c.symm ≫ₕ f₁).continuousOn_toFun.isOpen_inter_preimage <;> apply open_source
      have : x ∈ s := by
        constructor
        · simp only [f₁, trans_source, preimage_univ, inter_univ,
            Homeomorph.toOpenPartialHomeomorph_source]
          rw [trans_source] at hx
          exact hx.1
        · exact hg₂
      refine ⟨s, open_s, this, ?_⟩
      let F₁ := (c.symm ≫ₕ f₁ ≫ₕ g) ≫ₕ g.symm ≫ₕ f₂ ≫ₕ c'
      have A : F₁.toPartialHomeomorph ∈ G :=
        G.trans (e.chartAt_symm_trans_chartAt_mem p y) (e'.chartAt_symm_trans_chartAt_mem y q)
      let F₂ := (c.symm ≫ₕ f ≫ₕ c').restr s
      have : F₁ ≈ F₂ := calc
        F₁ ≈ c.symm ≫ₕ f₁ ≫ₕ (g ≫ₕ g.symm) ≫ₕ f₂ ≫ₕ c' := by
            simp [F₁, trans_assoc, _root_.refl]
        _ ≈ c.symm ≫ₕ f₁ ≫ₕ ofSet g.source g.open_source ≫ₕ f₂ ≫ₕ c' :=
          EqOnSource.trans' (_root_.refl _) (EqOnSource.trans' (_root_.refl _)
            (EqOnSource.trans' (self_trans_symm g) (_root_.refl _)))
        _ ≈ ((c.symm ≫ₕ f₁) ≫ₕ ofSet g.source g.open_source) ≫ₕ f₂ ≫ₕ c' := by
          simp [trans_assoc, _root_.refl]
        _ ≈ (c.symm ≫ₕ f₁).restr s ≫ₕ f₂ ≫ₕ c' := by rw [trans_of_set']
        _ ≈ ((c.symm ≫ₕ f₁) ≫ₕ f₂ ≫ₕ c').restr s := by rw [restr_trans]
        _ ≈ (c.symm ≫ₕ (f₁ ≫ₕ f₂) ≫ₕ c').restr s := by
          simp [trans_assoc, _root_.refl]
        _ ≈ F₂ := by simp [F₂, feq, _root_.refl]
      rw [← toPartialHomeomorph_restr' _ open_s]
      exact G.mem_of_eqOnSource A (EqOnSource.toPartialHomeomorph (Setoid.symm this)) }

/-- Restricting a chart in the maximal atlas to its source `s ⊆ M` yields a chart in the maximal
atlas of `s`. -/
theorem StructureGroupoid.restriction_mem_maximalAtlas_subtype
    {e : OpenPartialHomeomorph M H} (he : e ∈ G.maximalAtlas M)
    [HasGroupoid M G] [ClosedUnderRestriction G] :
    let s := { carrier := e.source, is_open' := e.open_source : Opens M }
    let t := { carrier := e.target, is_open' := e.open_target : Opens H }
    ∀ y : t,
      e.toHomeomorphSourceTarget.toOpenPartialHomeomorph ≫ₕ chartAt (M := t) H y ∈
        G.maximalAtlas s := by
  intro s t y
  have hs : Nonempty e.source := ⟨⟨e.symm y, e.map_target y.property⟩⟩
  have : Nonempty t := ⟨y⟩
  -- As H has only one chart, `chartAt H y` is the identity: i.e., `chartAt H y` is the inclusion.
  rw [Opens.chartAt_eq, chartAt_self_eq]
  -- Our expression equals this chart, at least on its source.
  rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_refl]
  let goal :=
    e.toHomeomorphSourceTarget.toOpenPartialHomeomorph ≫ₕ (t.openPartialHomeomorphSubtypeCoe this)
  have : goal ≈ e.subtypeRestr (s := s) hs :=
    (goal.eqOnSource_iff (e.subtypeRestr (s := s) hs)).mpr
      ⟨by
        simp only [trans_toPartialEquiv, PartialEquiv.trans_source,
          Homeomorph.toOpenPartialHomeomorph_source, toFun_eq_coe,
          Homeomorph.toOpenPartialHomeomorph_apply, Opens.openPartialHomeomorphSubtypeCoe_source,
          preimage_univ, inter_self, subtypeRestr_source, goal, s]
        exact Subtype.coe_preimage_self _ |>.symm, by intro _ _; rfl⟩
  exact G.mem_maximalAtlas_of_eqOnSource (M := s) this (G.subtypeRestr_mem_maximalAtlas he hs)

/-- Each chart in the maximal atlas of a charted space is a structomorphism between its source and
target. -/
def OpenPartialHomeomorph.toStructomorph {e : OpenPartialHomeomorph M H}
    (he : e ∈ G.maximalAtlas M) [HasGroupoid M G] [ClosedUnderRestriction G] :
    let s : Opens M := { carrier := e.source, is_open' := e.open_source }
    let t : Opens H := { carrier := e.target, is_open' := e.open_target }
    Structomorph G s t :=
  { e.toHomeomorphSourceTarget with
    chartAt_symm_trans_chartAt_mem := fun y z ↦
      -- The model space `H` has only one chart, hence `chartAt H z` is the inclusion.
      -- Then, compatibility of `G` *almost* yields our claim --- except that `e` is a chart on `M`
      -- and `chartAt H y` is one on `s`: we need to show that restricting `e` to `s` and composing
      -- with `chartAt H z` yields a chart in the maximal atlas of `s`.
      G.compatible_of_mem_maximalAtlas (G.chart_mem_maximalAtlas y)
        (G.restriction_mem_maximalAtlas_subtype he z) }

end HasGroupoid
