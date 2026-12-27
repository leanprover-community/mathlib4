/-
Copyright (c) 2020 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn
-/
module

public import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Local properties invariant under a groupoid

We study properties of a triple `(g, s, x)` where `g` is a function between two spaces `H` and `H'`,
`s` is a subset of `H` and `x` is a point of `H`. Our goal is to register how such a property
should behave to make sense in charted spaces modelled on `H` and `H'`.

The main examples we have in mind are the properties "`g` is differentiable at `x` within `s`", or
"`g` is smooth at `x` within `s`". We want to develop general results that, when applied in these
specific situations, say that the notion of smooth function in a manifold behaves well under
restriction, intersection, is local, and so on.

## Main definitions

* `LocalInvariantProp G G' P` says that a property `P` of a triple `(g, s, x)` is local, and
  invariant under composition by elements of the groupoids `G` and `G'` of `H` and `H'`
  respectively.
* `ChartedSpace.LiftPropWithinAt` (resp. `LiftPropAt`, `LiftPropOn` and `LiftProp`):
  given a property `P` of `(g, s, x)` where `g : H → H'`, define the corresponding property
  for functions `M → M'` where `M` and `M'` are charted spaces modelled respectively on `H` and
  `H'`. We define these properties within a set at a point, or at a point, or on a set, or in the
  whole space. This lifting process (obtained by restricting to suitable chart domains) can always
  be done, but it only behaves well under locality and invariance assumptions.

Given `hG : LocalInvariantProp G G' P`, we deduce many properties of the lifted property on the
charted spaces. For instance, `hG.liftPropWithinAt_inter` says that `P g s x` is equivalent to
`P g (s ∩ t) x` whenever `t` is a neighborhood of `x`.

## Implementation notes

We do not use dot notation for properties of the lifted property. For instance, we have
`hG.liftPropWithinAt_congr` saying that if `LiftPropWithinAt P g s x` holds, and `g` and `g'`
coincide on `s`, then `LiftPropWithinAt P g' s x` holds. We can't call it
`LiftPropWithinAt.congr` as it is in the namespace associated to `LocalInvariantProp`, not
in the one for `LiftPropWithinAt`.
-/

@[expose] public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold Topology

variable {H M H' M' X : Type*}
variable [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
variable [TopologicalSpace X]

namespace StructureGroupoid

variable (G : StructureGroupoid H) (G' : StructureGroupoid H')

/-- Structure recording good behavior of a property of a triple `(f, s, x)` where `f` is a function,
`s` a set and `x` a point. Good behavior here means locality and invariance under given groupoids
(both in the source and in the target). Given such a good behavior, the lift of this property
to charted spaces admitting these groupoids will inherit the good behavior. -/
structure LocalInvariantProp (P : (H → H') → Set H → H → Prop) : Prop where
  is_local : ∀ {s x u} {f : H → H'}, IsOpen u → x ∈ u → (P f s x ↔ P f (s ∩ u) x)
  right_invariance' : ∀ {s x f} {e : PartialHomeomorph H H},
    e ∈ G → x ∈ e.source → P f s x →
      P (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) (e x)
  congr_of_forall : ∀ {s x} {f g : H → H'}, (∀ y ∈ s, f y = g y) → f x = g x → P f s x → P g s x
  left_invariance' : ∀ {s x f} {e' : PartialHomeomorph H' H'},
    e' ∈ G' → s ⊆ f ⁻¹' e'.source → f x ∈ e'.source → P f s x →
      P (e' ∘ f) s x

variable {G G'} {P : (H → H') → Set H → H → Prop}
variable (hG : G.LocalInvariantProp G' P)
include hG

namespace LocalInvariantProp

theorem congr_set {s t : Set H} {x : H} {f : H → H'} (hu : s =ᶠ[𝓝 x] t) : P f s x ↔ P f t x := by
  obtain ⟨o, host, ho, hxo⟩ := mem_nhds_iff.mp hu.mem_iff
  simp_rw [subset_def, mem_ofPred, ← and_congr_left_iff, ← mem_inter_iff, ← Set.ext_iff] at host
  rw [hG.is_local ho hxo, host, ← hG.is_local ho hxo]

theorem is_local_nhds {s u : Set H} {x : H} {f : H → H'} (hu : u ∈ 𝓝[s] x) :
    P f s x ↔ P f (s ∩ u) x :=
  hG.congr_set <| mem_nhdsWithin_iff_eventuallyEqSet.mp hu

theorem congr_iff_nhdsWithin {s : Set H} {x : H} {f g : H → H'} (h1 : f =ᶠ[𝓝[s] x] g)
    (h2 : f x = g x) : P f s x ↔ P g s x := by
  simp_rw [hG.is_local_nhds h1]
  exact ⟨hG.congr_of_forall (fun y hy ↦ hy.2) h2, hG.congr_of_forall (fun y hy ↦ hy.2.symm) h2.symm⟩

theorem congr_nhdsWithin {s : Set H} {x : H} {f g : H → H'} (h1 : f =ᶠ[𝓝[s] x] g) (h2 : f x = g x)
    (hP : P f s x) : P g s x :=
  (hG.congr_iff_nhdsWithin h1 h2).mp hP

theorem congr_nhdsWithin' {s : Set H} {x : H} {f g : H → H'} (h1 : f =ᶠ[𝓝[s] x] g) (h2 : f x = g x)
    (hP : P g s x) : P f s x :=
  (hG.congr_iff_nhdsWithin h1 h2).mpr hP

theorem congr_iff {s : Set H} {x : H} {f g : H → H'} (h : f =ᶠ[𝓝 x] g) : P f s x ↔ P g s x :=
  hG.congr_iff_nhdsWithin (mem_nhdsWithin_of_mem_nhds h) (mem_of_mem_nhds h :)

theorem congr {s : Set H} {x : H} {f g : H → H'} (h : f =ᶠ[𝓝 x] g) (hP : P f s x) : P g s x :=
  (hG.congr_iff h).mp hP

theorem congr' {s : Set H} {x : H} {f g : H → H'} (h : f =ᶠ[𝓝 x] g) (hP : P g s x) : P f s x :=
  hG.congr h.symm hP

theorem congr_set_fun {s t : Set H} {x : H} {f g : H → H'} (hu : s =ᶠ[𝓝 x] t) (h : f =ᶠ[𝓝 x] g) :
    P f s x ↔ P g t x := by
  rw [hG.congr_iff h, hG.congr_set hu]

/-- If `e' ∈ G'` is defined on the image of a neighborhood of `x` within `s`, then `P` is invariant
under postcomposition with `e'`. The source of `e'` doesn't have to be open. -/
theorem left_invariance {s : Set H} {x : H} {f : H → H'} {e' : PartialHomeomorph H' H'}
    (he' : e' ∈ G') (hfs : f ⁻¹' e'.source ∈ 𝓝[s] x) (hxe' : f x ∈ e'.source) :
    P (e' ∘ f) s x ↔ P f s x := by
  have h3f : e' ∘ f ⁻¹' e'.target ∈ 𝓝[s] x := mem_of_superset hfs fun _ ↦ e'.map_source
  constructor
  · intro h
    rw [hG.is_local_nhds h3f] at h
    have h2 := hG.left_invariance' (G'.symm he') inter_subset_right (e'.mapsTo hxe') h
    replace h2 := (hG.is_local_nhds h3f).2 h2
    refine hG.congr_nhdsWithin ?_ (e'.left_inv hxe') h2
    exact eventually_of_mem hfs fun x' ↦ e'.left_inv
  · rw [hG.is_local_nhds hfs, hG.is_local_nhds (f := e' ∘ f) hfs]
    exact hG.left_invariance' he' inter_subset_right hxe'

/-- If the source of `e ∈ G` is a neighborhood of `x` within `s`, then `P` is invariant under
precomposition with `e.symm`. The source of `e` doesn't have to be open. -/
theorem right_invariance {s : Set H} {x : H} {f : H → H'} {e : PartialHomeomorph H H}
    (he : e ∈ G) (hes : e.source ∈ 𝓝[s] x) (hxe : x ∈ e.source) :
    P (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) (e x) ↔ P f s x := by
  refine ⟨fun h ↦ ?_, hG.right_invariance' he hxe⟩
  have := hG.right_invariance' (e := e.symm) (G.symm he) (e.mapsTo hxe) h
  rw [e.symm_symm, e.left_inv hxe, e.symm_target, e.source_inter_preimage_target_inter,
    e.source_inter_preimage_inv_preimage, inter_comm] at this
  rw [hG.is_local_nhds hes]
  exact hG.congr_of_forall (fun y hy ↦ congrArg f (e.left_inv hy.2)) (congrArg f (e.left_inv hxe))
    this

end LocalInvariantProp

end StructureGroupoid

namespace ChartedSpace

/-- Given a property of germs of functions and sets in the model space, then one defines
a corresponding property in a charted space, by requiring that it holds at the preferred chart at
this point. (When the property is local and invariant, it will in fact hold using any chart, see
`liftPropWithinAt_indep_chart`). We require continuity in the lifted property, as otherwise one
single chart might fail to capture the behavior of the function.

The set in the model space is the part of the target of the chart that corresponds to `s`.
-/
@[mk_iff liftPropWithinAt_iff']
structure LiftPropWithinAt (P : (H → H') → Set H → H → Prop) (f : M → M') (s : Set M) (x : M) :
    Prop where
  continuousWithinAt : ContinuousWithinAt f s x
  prop : P (chartAt H' (f x) ∘ f ∘ (chartAt H x).symm)
    ((chartAt H x).target ∩ (chartAt H x).symm ⁻¹' s) (chartAt H x x)

/-- Given a property of germs of functions and sets in the model space, then one defines
a corresponding property of functions on sets in a charted space, by requiring that it holds
around each point of the set, in the preferred charts. -/
def LiftPropOn (P : (H → H') → Set H → H → Prop) (f : M → M') (s : Set M) :=
  ∀ x ∈ s, LiftPropWithinAt P f s x

/-- Given a property of germs of functions and sets in the model space, then one defines
a corresponding property of a function at a point in a charted space, by requiring that it holds
in the preferred chart. -/
def LiftPropAt (P : (H → H') → Set H → H → Prop) (f : M → M') (x : M) :=
  LiftPropWithinAt P f univ x

theorem liftPropAt_iff {P : (H → H') → Set H → H → Prop} {f : M → M'} {x : M} :
    LiftPropAt P f x ↔
      ContinuousAt f x ∧
        P (chartAt H' (f x) ∘ f ∘ (chartAt H x).symm) (chartAt H x).target (chartAt H x x) := by
  rw [LiftPropAt, liftPropWithinAt_iff', continuousWithinAt_univ, preimage_univ, inter_univ]

/-- Given a property of germs of functions and sets in the model space, then one defines
a corresponding property of a function in a charted space, by requiring that it holds
in the preferred chart around every point. -/
def LiftProp (P : (H → H') → Set H → H → Prop) (f : M → M') :=
  ∀ x, LiftPropAt P f x

theorem liftProp_iff {P : (H → H') → Set H → H → Prop} {f : M → M'} :
    LiftProp P f ↔
      Continuous f ∧
        ∀ x, P (chartAt H' (f x) ∘ f ∘ (chartAt H x).symm) (chartAt H x).target
          (chartAt H x x) := by
  simp_rw [LiftProp, liftPropAt_iff, forall_and, continuous_iff_continuousAt]

@[simp]
lemma liftPropWithinAt_subtypeVal_comp_iff {P : (H → H') → Set H → H → Prop}
    {U : Opens M'} (f : M → U) (s : Set M) (x : M) :
    LiftPropWithinAt P (Subtype.val ∘ f) s x ↔ LiftPropWithinAt P f s x := by
  simp only [ChartedSpace.liftPropWithinAt_iff']
  congrm ?_ ∧ ?_
  · exact Topology.IsEmbedding.subtypeVal.isInducing.continuousWithinAt_iff.symm
  · rfl

end ChartedSpace

open ChartedSpace

namespace StructureGroupoid

variable {G : StructureGroupoid H} {G' : StructureGroupoid H'} {e e' : OpenPartialHomeomorph M H}
  {f f' : OpenPartialHomeomorph M' H'} {P : (H → H') → Set H → H → Prop} {g g' : M → M'}
  {s t : Set M} {x : M} {Q : (H → H) → Set H → H → Prop}

theorem liftPropWithinAt_univ : LiftPropWithinAt P g univ x ↔ LiftPropAt P g x := Iff.rfl

theorem liftPropOn_univ : LiftPropOn P g univ ↔ LiftProp P g := by
  simp [LiftPropOn, LiftProp, LiftPropAt]

theorem liftPropWithinAt_self {f : H → H'} {s : Set H} {x : H} :
    LiftPropWithinAt P f s x ↔ ContinuousWithinAt f s x ∧ P f s x := by
  simp [liftPropWithinAt_iff']

theorem liftPropWithinAt_self_source {f : H → M'} {s : Set H} {x : H} :
    LiftPropWithinAt P f s x ↔ ContinuousWithinAt f s x ∧ P (chartAt H' (f x) ∘ f) s x := by
  simp [liftPropWithinAt_iff']

theorem liftPropWithinAt_self_target {f : M → H'} :
    LiftPropWithinAt P f s x ↔ ContinuousWithinAt f s x ∧
      P (f ∘ (chartAt H x).symm) ((chartAt H x).target ∩ (chartAt H x).symm ⁻¹' s)
        (chartAt H x x) :=
  liftPropWithinAt_iff' ..

namespace LocalInvariantProp

section
variable (hG : G.LocalInvariantProp G' P)
include hG

/-- `LiftPropWithinAt P f s x` is equivalent to a definition where we restrict the set we are
  considering to the domain of the charts at `x` and `f x`. -/
theorem liftPropWithinAt_iff {f : M → M'} :
    LiftPropWithinAt P f s x ↔
      ContinuousWithinAt f s x ∧
        P (chartAt H' (f x) ∘ f ∘ (chartAt H x).symm)
          ((chartAt H x).target ∩ (chartAt H x).symm ⁻¹' (s ∩ f ⁻¹' (chartAt H' (f x)).source))
          (chartAt H x x) := by
  rw [liftPropWithinAt_iff']
  refine and_congr_right fun hf ↦ ?_
  rw [preimage_inter, ← inter_assoc]
  exact hG.is_local_nhds <| ((chartAt H x).symm_map_nhdsWithin_target_inter
    (mem_chart_source H x) s).le <| hf (chart_source_mem_nhds H' (f x))

theorem liftPropWithinAt_indep_chart_source_aux (g : M → H')
    (he : e ∈ G.maximalAtlas M) (xe : x ∈ e.source) :
    P (g ∘ (chartAt H x).symm) ((chartAt H x).target ∩ (chartAt H x).symm ⁻¹' s)
        (chartAt H x x) ↔
      P (g ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) (e x) := by
  have hes : ((chartAt H x).symm ≫ₕ e).toPartialHomeomorph.source ∈
      𝓝[(chartAt H x).target ∩ (chartAt H x).symm ⁻¹' s] (chartAt H x x) :=
    inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left) <|
      ((chartAt H x).symm_map_nhdsWithin_target_inter (mem_chart_source H x) s).le <|
        mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds xe)
  have hec : e.symm ⁻¹' (chartAt H x).source ∈ 𝓝[e.target ∩ e.symm ⁻¹' s] (e x) :=
    (e.symm_map_nhdsWithin_target_inter xe s).le <|
      mem_nhdsWithin_of_mem_nhds (chart_source_mem_nhds H x)
  rw [← hG.right_invariance (compatible_of_mem_maximalAtlas_right (x := x) he) hes
    (by simp [xe]), hG.is_local_nhds hec]
  simp only [OpenPartialHomeomorph.coe_toPartialHomeomorph,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
    OpenPartialHomeomorph.trans_apply, mem_chart_source, OpenPartialHomeomorph.left_inv]
  have hs : ((chartAt H x).symm ≫ₕ e).target ∩
      ((chartAt H x).symm ≫ₕ e).symm ⁻¹' ((chartAt H x).target ∩ (chartAt H x).symm ⁻¹' s) =
        e.target ∩ e.symm ⁻¹' s ∩ e.symm ⁻¹' (chartAt H x).source := by
    ext y
    constructor
    · rintro ⟨⟨h₁, h₂⟩, -, h₃⟩
      exact ⟨⟨h₁, show e.symm y ∈ s from mem_of_eq_of_mem ((chartAt H x).left_inv h₂).symm h₃⟩, h₂⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨h₁, h₃⟩, (chartAt H x).map_source h₃,
        show (chartAt H x).symm (chartAt H x (e.symm y)) ∈ s from
          mem_of_eq_of_mem ((chartAt H x).left_inv h₃) h₂⟩
  rw [hs]
  refine hG.congr_iff_nhdsWithin (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_) ?_
  · simp [(chartAt H x).left_inv hy.2]
  · simp [xe]

theorem liftPropWithinAt_indep_chart_target_aux2 (g : H → M') {x : H} {s : Set H}
    (hf : f ∈ G'.maximalAtlas M')
    (xf : g x ∈ f.source) (hgs : ContinuousWithinAt g s x) :
    P ((chartAt H' (g x)) ∘ g) s x ↔ P (f ∘ g) s x := by
  have hfs : chartAt H' (g x) ∘ g ⁻¹' ((chartAt H' (g x)).symm ≫ₕ f).source ∈ 𝓝[s] x := by
    filter_upwards [hgs (chart_source_mem_nhds H' (g x)), hgs (f.open_source.mem_nhds xf)]
      with y hy hyf
    simp_all [mfld_simps]
  rw [← hG.left_invariance (compatible_of_mem_maximalAtlas_right (x := g x) hf) hfs
      (by simp [xf, mfld_simps])]
  refine hG.congr_iff_nhdsWithin ?_ (by simp)
  exact (hgs.eventually <| (chartAt H' (g x)).eventually_left_inverse
    (mem_chart_source H' (g x))).mono fun y ↦ congr_arg f

theorem liftPropWithinAt_indep_chart_target_aux {g : X → M'} {e : OpenPartialHomeomorph X H} {x : X}
    {s : Set X} (xe : x ∈ e.source)
    (hf : f ∈ G'.maximalAtlas M') (xf : g x ∈ f.source) (hgs : ContinuousWithinAt g s x) :
    P ((chartAt H' (g x)) ∘ g ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) (e x)
      ↔ P (f ∘ g ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) (e x) := by
  rw [← e.left_inv xe] at xf hgs
  rw [← hG.liftPropWithinAt_indep_chart_target_aux2 (g ∘ e.symm) hf xf]
  · simp [xe]
  · exact hgs.comp ((e.continuousOn_symm _ (e.mapsTo xe)).mono inter_subset_left)
      inter_subset_right

/-- If a property of a germ of function `g` on a pointed set `(s, x)` is invariant under the
structure groupoid (by composition in the source space and in the target space), then
expressing it in charted spaces does not depend on the element of the maximal atlas one uses
both in the source and in the target manifolds, provided they are defined around `x` and `g x`
respectively, and provided `g` is continuous within `s` at `x` (otherwise, the local behavior
of `g` at `x` cannot be captured with a chart in the target). Version where one of the
charts is `chartAt`. -/
theorem liftPropWithinAt_indep_chart_aux' (he : e ∈ G.maximalAtlas M) (xe : x ∈ e.source)
    (hf : f ∈ G'.maximalAtlas M') (xf : g x ∈ f.source)
    (hgs : ContinuousWithinAt g s x) :
    P ((chartAt H' (g x)) ∘ g ∘ (chartAt H x).symm)
        ((chartAt H x).target ∩ (chartAt H x).symm ⁻¹' s) (chartAt H x x)
      ↔ P (f ∘ g ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) (e x) := by
  rw [← Function.comp_assoc,
    hG.liftPropWithinAt_indep_chart_source_aux ((chartAt H' (g x)) ∘ g) he xe,
    Function.comp_assoc, hG.liftPropWithinAt_indep_chart_target_aux xe hf xf hgs]

/-- If a property of a germ of function `g` on a pointed set `(s, x)` is invariant under the
structure groupoid (by composition in the source space and in the target space), then
expressing it in charted spaces does not depend on the element of the maximal atlas one uses
both in the source and in the target manifolds, provided they are defined around `x` and `g x`
respectively, and provided `g` is continuous within `s` at `x` (otherwise, the local behavior
of `g` at `x` cannot be captured with a chart in the target). -/
theorem liftPropWithinAt_indep_chart_aux (he : e ∈ G.maximalAtlas M) (xe : x ∈ e.source)
    (he' : e' ∈ G.maximalAtlas M) (xe' : x ∈ e'.source) (hf : f ∈ G'.maximalAtlas M')
    (xf : g x ∈ f.source) (hf' : f' ∈ G'.maximalAtlas M') (xf' : g x ∈ f'.source)
    (hgs : ContinuousWithinAt g s x) :
    P (f ∘ g ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) (e x) ↔
      P (f' ∘ g ∘ e'.symm) (e'.target ∩ e'.symm ⁻¹' s) (e' x) := by
  rw [← liftPropWithinAt_indep_chart_aux' hG he' xe' hf' xf' hgs,
    liftPropWithinAt_indep_chart_aux' hG he xe hf xf hgs]

theorem liftPropWithinAt_indep_chart
    (he : e ∈ G.maximalAtlas M) (xe : x ∈ e.source) (hf : f ∈ G'.maximalAtlas M')
    (xf : g x ∈ f.source) :
    LiftPropWithinAt P g s x ↔
    ContinuousWithinAt g s x ∧ P (f ∘ g ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) (e x) := by
  simp only [liftPropWithinAt_iff']
  exact and_congr_right <| fun h ↦ hG.liftPropWithinAt_indep_chart_aux' he xe hf xf h

/-- A version of `liftPropWithinAt_indep_chart`, only for the source. -/
theorem liftPropWithinAt_indep_chart_source (he : e ∈ G.maximalAtlas M) (xe : x ∈ e.source) :
    LiftPropWithinAt P g s x ↔
      LiftPropWithinAt P (g ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) (e x) := by
  rw [liftPropWithinAt_self_source, liftPropWithinAt_iff', e.continuousWithinAt_iff_comp_symm xe]
  refine and_congr_right fun _ ↦ ?_
  rw [Function.comp_apply, e.left_inv xe, ← Function.comp_assoc,
    hG.liftPropWithinAt_indep_chart_source_aux (chartAt _ (g x) ∘ g) he xe, Function.comp_assoc]

/-- A version of `liftPropWithinAt_indep_chart`, only for the target. -/
theorem liftPropWithinAt_indep_chart_target (hf : f ∈ G'.maximalAtlas M')
    (xf : g x ∈ f.source) :
    LiftPropWithinAt P g s x ↔ ContinuousWithinAt g s x ∧ LiftPropWithinAt P (f ∘ g) s x := by
  rw [liftPropWithinAt_self_target, liftPropWithinAt_iff', and_congr_right_iff]
  intro hg
  simp_rw [(f.continuousAt xf).comp_continuousWithinAt hg, true_and]
  exact hG.liftPropWithinAt_indep_chart_target_aux (mem_chart_source _ _) hf xf hg

/-- A version of `liftPropWithinAt_indep_chart`, that uses `LiftPropWithinAt` on both sides. -/
theorem liftPropWithinAt_indep_chart'
    (he : e ∈ G.maximalAtlas M) (xe : x ∈ e.source) (hf : f ∈ G'.maximalAtlas M')
    (xf : g x ∈ f.source) :
    LiftPropWithinAt P g s x ↔
      ContinuousWithinAt g s x ∧
        LiftPropWithinAt P (f ∘ g ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) (e x) := by
  rw [hG.liftPropWithinAt_indep_chart he xe hf xf, liftPropWithinAt_self, and_left_comm,
    Iff.comm, and_iff_right_iff_imp]
  intro h
  have h1 := (e.continuousWithinAt_iff_comp_symm xe).mp h.1
  have : ContinuousAt f ((g ∘ e.symm) (e x)) := by
    simp_rw [Function.comp, e.left_inv xe, f.continuousAt xf]
  exact this.comp_continuousWithinAt h1

theorem liftPropOn_indep_chart (he : e ∈ G.maximalAtlas M)
    (hf : f ∈ G'.maximalAtlas M') (h : LiftPropOn P g s) {y : H}
    (hy : y ∈ e.target ∩ e.symm ⁻¹' (s ∩ g ⁻¹' f.source)) :
    P (f ∘ g ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) y := by
  convert ((hG.liftPropWithinAt_indep_chart he (e.mapsTo_symm hy.1) hf hy.2.2).1 (h _ hy.2.1)).2
  rw [e.right_inv hy.1]

theorem liftPropWithinAt_inter' (ht : t ∈ 𝓝[s] x) :
    LiftPropWithinAt P g (s ∩ t) x ↔ LiftPropWithinAt P g s x := by
  rw [liftPropWithinAt_iff', liftPropWithinAt_iff', continuousWithinAt_inter' ht, preimage_inter,
    ← inter_assoc, ← hG.is_local_nhds]
  exact ((chartAt H x).symm_map_nhdsWithin_target_inter (mem_chart_source H x) s).le ht

theorem liftPropWithinAt_inter (ht : t ∈ 𝓝 x) :
    LiftPropWithinAt P g (s ∩ t) x ↔ LiftPropWithinAt P g s x :=
  hG.liftPropWithinAt_inter' (mem_nhdsWithin_of_mem_nhds ht)

theorem liftPropWithinAt_congr_set (hu : s =ᶠ[𝓝 x] t) :
    LiftPropWithinAt P g s x ↔ LiftPropWithinAt P g t x := by
  rw [← hG.liftPropWithinAt_inter (s := s) hu, ← hG.liftPropWithinAt_inter (s := t) hu,
    ← eq_iff_iff]
  congr 1
  aesop

theorem liftPropAt_of_liftPropWithinAt (h : LiftPropWithinAt P g s x) (hs : s ∈ 𝓝 x) :
    LiftPropAt P g x := by
  rwa [← univ_inter s, hG.liftPropWithinAt_inter hs] at h

theorem liftPropWithinAt_of_liftPropAt_of_mem_nhds (h : LiftPropAt P g x) (hs : s ∈ 𝓝 x) :
    LiftPropWithinAt P g s x := by
  rwa [← univ_inter s, hG.liftPropWithinAt_inter hs]

theorem liftPropOn_of_locally_liftPropOn
    (h : ∀ x ∈ s, ∃ u, IsOpen u ∧ x ∈ u ∧ LiftPropOn P g (s ∩ u)) : LiftPropOn P g s := by
  intro x hx
  rcases h x hx with ⟨u, u_open, xu, hu⟩
  have := hu x ⟨hx, xu⟩
  rwa [hG.liftPropWithinAt_inter] at this
  exact u_open.mem_nhds xu

theorem liftProp_of_locally_liftPropOn (h : ∀ x, ∃ u, IsOpen u ∧ x ∈ u ∧ LiftPropOn P g u) :
    LiftProp P g := by
  rw [← liftPropOn_univ]
  refine hG.liftPropOn_of_locally_liftPropOn fun x _ ↦ ?_
  simp [h x]

theorem liftPropWithinAt_congr_of_eventuallyEq (h : LiftPropWithinAt P g s x) (h₁ : g' =ᶠ[𝓝[s] x] g)
    (hx : g' x = g x) : LiftPropWithinAt P g' s x := by
  refine ⟨h.continuousWithinAt.congr_of_eventuallyEq h₁ hx, ?_⟩
  refine hG.congr_nhdsWithin' ?_
    (by simp_rw [Function.comp_apply, (chartAt H x).left_inv (mem_chart_source H x), hx]) h.prop
  filter_upwards [((chartAt H x).symm_map_nhdsWithin_target_inter (mem_chart_source H x) s).le h₁]
    with y (hy : g' _ = g _)
  simp_rw [Function.comp_apply, hx, hy]

theorem liftPropWithinAt_congr_of_eventuallyEq_of_mem (h : LiftPropWithinAt P g s x)
    (h₁ : g' =ᶠ[𝓝[s] x] g) (h₂ : x ∈ s) : LiftPropWithinAt P g' s x :=
  liftPropWithinAt_congr_of_eventuallyEq hG h h₁ (mem_of_mem_nhdsWithin h₂ h₁ :)

theorem liftPropWithinAt_congr_iff_of_eventuallyEq (h₁ : g' =ᶠ[𝓝[s] x] g) (hx : g' x = g x) :
    LiftPropWithinAt P g' s x ↔ LiftPropWithinAt P g s x :=
  ⟨fun h ↦ hG.liftPropWithinAt_congr_of_eventuallyEq h h₁.symm hx.symm,
    fun h ↦ hG.liftPropWithinAt_congr_of_eventuallyEq h h₁ hx⟩

theorem liftPropWithinAt_congr_iff (h₁ : ∀ y ∈ s, g' y = g y) (hx : g' x = g x) :
    LiftPropWithinAt P g' s x ↔ LiftPropWithinAt P g s x :=
  hG.liftPropWithinAt_congr_iff_of_eventuallyEq (eventually_nhdsWithin_of_forall h₁) hx

theorem liftPropWithinAt_congr_iff_of_mem (h₁ : ∀ y ∈ s, g' y = g y) (hx : x ∈ s) :
    LiftPropWithinAt P g' s x ↔ LiftPropWithinAt P g s x :=
  hG.liftPropWithinAt_congr_iff_of_eventuallyEq (eventually_nhdsWithin_of_forall h₁) (h₁ _ hx)

theorem liftPropWithinAt_congr (h : LiftPropWithinAt P g s x) (h₁ : ∀ y ∈ s, g' y = g y)
    (hx : g' x = g x) : LiftPropWithinAt P g' s x :=
  (hG.liftPropWithinAt_congr_iff h₁ hx).mpr h

theorem liftPropWithinAt_congr_of_mem (h : LiftPropWithinAt P g s x) (h₁ : ∀ y ∈ s, g' y = g y)
    (hx : x ∈ s) : LiftPropWithinAt P g' s x :=
  (hG.liftPropWithinAt_congr_iff h₁ (h₁ _ hx)).mpr h

theorem liftPropAt_congr_iff_of_eventuallyEq (h₁ : g' =ᶠ[𝓝 x] g) :
    LiftPropAt P g' x ↔ LiftPropAt P g x :=
  hG.liftPropWithinAt_congr_iff_of_eventuallyEq (by simp_rw [nhdsWithin_univ, h₁]) h₁.eq_of_nhds

theorem liftPropAt_congr_of_eventuallyEq (h : LiftPropAt P g x) (h₁ : g' =ᶠ[𝓝 x] g) :
    LiftPropAt P g' x :=
  (hG.liftPropAt_congr_iff_of_eventuallyEq h₁).mpr h

theorem liftPropOn_congr (h : LiftPropOn P g s) (h₁ : ∀ y ∈ s, g' y = g y) : LiftPropOn P g' s :=
  fun x hx ↦ hG.liftPropWithinAt_congr (h x hx) h₁ (h₁ x hx)

theorem liftPropOn_congr_iff (h₁ : ∀ y ∈ s, g' y = g y) : LiftPropOn P g' s ↔ LiftPropOn P g s :=
  ⟨fun h ↦ hG.liftPropOn_congr h fun y hy ↦ (h₁ y hy).symm, fun h ↦ hG.liftPropOn_congr h h₁⟩

end

theorem liftPropWithinAt_mono_of_mem_nhdsWithin
    (mono_of_mem_nhdsWithin : ∀ ⦃s x t⦄ ⦃f : H → H'⦄, s ∈ 𝓝[t] x → P f s x → P f t x)
    (h : LiftPropWithinAt P g s x) (hst : s ∈ 𝓝[t] x) : LiftPropWithinAt P g t x := by
  simp only [liftPropWithinAt_iff'] at h ⊢
  refine ⟨h.1.mono_of_mem_nhdsWithin hst, mono_of_mem_nhdsWithin ?_ h.2⟩
  exact inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left) <|
    ((chartAt H x).symm_map_nhdsWithin_target_inter (mem_chart_source H x) t).le hst

theorem liftPropWithinAt_mono (mono : ∀ ⦃s x t⦄ ⦃f : H → H'⦄, t ⊆ s → P f s x → P f t x)
    (h : LiftPropWithinAt P g s x) (hts : t ⊆ s) : LiftPropWithinAt P g t x := by
  exact ⟨h.continuousWithinAt.mono hts,
    mono (inter_subset_inter_right _ (preimage_mono hts)) h.prop⟩

theorem liftPropWithinAt_of_liftPropAt (mono : ∀ ⦃s x t⦄ ⦃f : H → H'⦄, t ⊆ s → P f s x → P f t x)
    (h : LiftPropAt P g x) : LiftPropWithinAt P g s x := by
  rw [← liftPropWithinAt_univ] at h
  exact liftPropWithinAt_mono mono h (subset_univ _)

theorem liftPropOn_mono (mono : ∀ ⦃s x t⦄ ⦃f : H → H'⦄, t ⊆ s → P f s x → P f t x)
    (h : LiftPropOn P g t) (hst : s ⊆ t) : LiftPropOn P g s :=
  fun x hx ↦ liftPropWithinAt_mono mono (h x (hst hx)) hst

theorem liftPropOn_of_liftProp (mono : ∀ ⦃s x t⦄ ⦃f : H → H'⦄, t ⊆ s → P f s x → P f t x)
    (h : LiftProp P g) : LiftPropOn P g s := by
  rw [← liftPropOn_univ] at h
  exact liftPropOn_mono mono h (subset_univ _)

theorem liftPropAt_of_mem_maximalAtlas (hG : G.LocalInvariantProp G Q)
    (hQ : ∀ s y, Q id s y) (he : e ∈ maximalAtlas M G) (hx : x ∈ e.source) : LiftPropAt Q e x := by
  simp_rw [LiftPropAt, hG.liftPropWithinAt_indep_chart he hx G.id_mem_maximalAtlas (mem_univ _),
    (e.continuousAt hx).continuousWithinAt, true_and]
  exact hG.congr_of_forall (fun y hy ↦ (e.right_inv hy.1).symm) (e.right_inv (e.mapsTo hx)).symm
    (hQ _ _)

theorem liftPropOn_of_mem_maximalAtlas (hG : G.LocalInvariantProp G Q)
    (hQ : ∀ s y, Q id s y) (he : e ∈ maximalAtlas M G) : LiftPropOn Q e e.source := by
  intro x hx
  apply hG.liftPropWithinAt_of_liftPropAt_of_mem_nhds (hG.liftPropAt_of_mem_maximalAtlas hQ he hx)
  exact e.open_source.mem_nhds hx

theorem liftPropWithinAt_symm_of_mem_maximalAtlas {x : H}
    (hG : G.LocalInvariantProp G Q) (hQ : ∀ s y, Q id s y) (he : e ∈ maximalAtlas M G)
    (hx : x ∈ e.target) : LiftPropWithinAt Q e.symm e.target x := by
  have : e.symm x ∈ e.source := e.mapsTo_symm hx
  rw [hG.liftPropWithinAt_indep_chart G.id_mem_maximalAtlas (mem_univ _) he this]
  refine ⟨e.continuousOn_symm x hx, ?_⟩
  exact hG.congr_of_forall (fun y hy ↦ (e.right_inv hy.2).symm) (e.right_inv hx).symm (hQ _ _)

theorem liftPropOn_symm_of_mem_maximalAtlas (hG : G.LocalInvariantProp G Q)
    (hQ : ∀ s y, Q id s y) (he : e ∈ maximalAtlas M G) : LiftPropOn Q e.symm e.target :=
  fun _ hx ↦ hG.liftPropWithinAt_symm_of_mem_maximalAtlas hQ he hx

@[deprecated liftPropWithinAt_symm_of_mem_maximalAtlas +typeChanged (since := "2026-12-27")]
theorem liftPropAt_symm_of_mem_maximalAtlas {x : H}
    (hG : G.LocalInvariantProp G Q) (hQ : ∀ s y, Q id s y) (he : e ∈ maximalAtlas M G)
    (hx : x ∈ e.target) : LiftPropAt Q e.symm x :=
  hG.liftPropAt_of_liftPropWithinAt (hG.liftPropWithinAt_symm_of_mem_maximalAtlas hQ he hx)
    (e.open_target.mem_nhds hx)

theorem liftPropAt_chart [HasGroupoid M G] (hG : G.LocalInvariantProp G Q) (hQ : ∀ s y, Q id s y) :
    LiftPropAt Q (chartAt (H := H) x) x :=
  hG.liftPropAt_of_mem_maximalAtlas hQ (chart_mem_maximalAtlas G x) (mem_chart_source H x)

theorem liftPropOn_chart [HasGroupoid M G] (hG : G.LocalInvariantProp G Q) (hQ : ∀ s y, Q id s y) :
    LiftPropOn Q (chartAt (H := H) x) (chartAt (H := H) x).source :=
  hG.liftPropOn_of_mem_maximalAtlas hQ (chart_mem_maximalAtlas G x)

theorem liftPropWithinAt_chart_symm [HasGroupoid M G] (hG : G.LocalInvariantProp G Q)
    (hQ : ∀ s y, Q id s y) :
    LiftPropWithinAt Q (chartAt (H := H) x).symm (chartAt H x).target (chartAt H x x) :=
  hG.liftPropWithinAt_symm_of_mem_maximalAtlas hQ (chart_mem_maximalAtlas G x)
    (mem_chart_target H x)

@[deprecated liftPropWithinAt_chart_symm +typeChanged (since := "2026-12-27")]
theorem liftPropAt_chart_symm [HasGroupoid M G] (hG : G.LocalInvariantProp G Q)
    (hQ : ∀ s y, Q id s y) : LiftPropAt Q (chartAt (H := H) x).symm ((chartAt H x) x) :=
  hG.liftPropAt_of_liftPropWithinAt (hG.liftPropWithinAt_chart_symm hQ)
    (chart_target_mem_nhds H x)

theorem liftPropOn_chart_symm [HasGroupoid M G] (hG : G.LocalInvariantProp G Q)
    (hQ : ∀ s y, Q id s y) : LiftPropOn Q (chartAt (H := H) x).symm (chartAt H x).target :=
  hG.liftPropOn_symm_of_mem_maximalAtlas hQ (chart_mem_maximalAtlas G x)

theorem liftPropAt_of_mem_groupoid (hG : G.LocalInvariantProp G Q) (hQ : ∀ s y, Q id s y)
    {f : OpenPartialHomeomorph H H} (hf : f.toPartialHomeomorph ∈ G) {x : H} (hx : x ∈ f.source) :
    LiftPropAt Q f x :=
  liftPropAt_of_mem_maximalAtlas hG hQ (G.mem_maximalAtlas_of_mem_groupoid hf) hx

theorem liftPropOn_of_mem_groupoid (hG : G.LocalInvariantProp G Q) (hQ : ∀ s y, Q id s y)
    {f : OpenPartialHomeomorph H H} (hf : f.toPartialHomeomorph ∈ G) : LiftPropOn Q f f.source :=
  liftPropOn_of_mem_maximalAtlas hG hQ (G.mem_maximalAtlas_of_mem_groupoid hf)

theorem liftProp_id (hG : G.LocalInvariantProp G Q) (hQ : ∀ s y, Q id s y) :
    LiftProp Q (id : M → M) := by
  simp_rw [liftProp_iff, continuous_id, true_and]
  exact fun x ↦ hG.congr_of_forall (fun y hy ↦ ((chartAt H x).right_inv hy).symm)
    ((chartAt H x).right_inv (mem_chart_target H x)).symm (hQ _ _)

theorem liftPropAt_iff_comp_subtypeVal (hG : LocalInvariantProp G G' P) {U : Opens M}
    (f : M → M') (x : U) :
    LiftPropAt P f x ↔ LiftPropAt P (f ∘ Subtype.val) x := by
  simp only [LiftPropAt, liftPropWithinAt_iff', preimage_univ, inter_univ]
  congrm ?_ ∧ ?_
  · simp_rw [continuousWithinAt_univ, U.isOpenEmbedding'.continuousAt_iff]
  · have hx := U.chartAt_target_mem_nhdsWithin (H := H) x
    have hsub : (chartAt H x).target ⊆ (chartAt H x.val).target := by
      rw [U.chartAt_target_eq]; exact inter_subset_left
    rw [hG.is_local_nhds hx, inter_eq_self_of_subset_right hsub]
    refine hG.congr_iff_nhdsWithin ?_ ?_
    · exact ((U.chartAt_subtypeVal_symm_eventuallyEq).filter_mono
        (nhdsWithin_mono _ hsub)).fun_comp (chartAt H' (f x) ∘ f)
    · exact ((U.chartAt_subtypeVal_symm_eventuallyEq).fun_comp
        (chartAt H' (f x) ∘ f)).eq_of_nhdsWithin (mem_chart_target H x.val)

@[deprecated (since := "2026-11-10")]
alias liftPropAt_iff_comp_subtype_val := liftPropAt_iff_comp_subtypeVal

theorem liftPropAt_iff_comp_inclusion (hG : LocalInvariantProp G G' P) {U V : Opens M} (hUV : U ≤ V)
    (f : V → M') (x : U) :
    LiftPropAt P f (Set.inclusion hUV x) ↔ LiftPropAt P (f ∘ Set.inclusion hUV : U → M') x := by
  simp only [LiftPropAt, liftPropWithinAt_iff', preimage_univ, inter_univ]
  congrm ?_ ∧ ?_
  · simp_rw [continuousWithinAt_univ,
      (TopologicalSpace.Opens.isOpenEmbedding_of_le hUV).continuousAt_iff]
  · set x' : V := Set.inclusion hUV x
    have hsub : (chartAt H x).target ⊆ (chartAt H x').target := by
      rw [U.chartAt_target_eq, V.chartAt_target_eq]
      exact inter_subset_inter_right _ (preimage_mono hUV)
    have hx : (chartAt H x).target ∈ 𝓝[(chartAt H x').target] (chartAt H x' x') :=
      nhdsWithin_mono _ ((V.chartAt_target_eq x').subset.trans inter_subset_left)
        (U.chartAt_target_mem_nhdsWithin x)
    rw [hG.is_local_nhds hx, inter_eq_self_of_subset_right hsub]
    have : chartAt H' (f x') ∘ f ∘ (chartAt H x').symm
        =ᶠ[𝓝[(chartAt H x').target] (chartAt H x' x')]
          chartAt H' (f x') ∘ (f ∘ Set.inclusion hUV) ∘ (chartAt H x).symm :=
      (TopologicalSpace.Opens.chartAt_inclusion_symm_eventuallyEq hUV).fun_comp
        (chartAt H' (f x') ∘ f)
    exact hG.congr_iff_nhdsWithin (this.filter_mono (nhdsWithin_mono _ hsub))
      (this.eq_of_nhdsWithin (mem_chart_target H x'))

theorem liftProp_subtypeVal {Q : (H → H) → Set H → H → Prop} (hG : LocalInvariantProp G G Q)
    (hQ : ∀ s y, Q id s y) (U : Opens M) :
    LiftProp Q (Subtype.val : U → M) := by
  intro x
  change LiftPropAt Q (id ∘ Subtype.val) x
  rw [← hG.liftPropAt_iff_comp_subtypeVal]
  apply hG.liftProp_id hQ

@[deprecated (since := "2026-11-10")] alias liftProp_subtype_val := liftProp_subtypeVal

theorem liftProp_inclusion {Q : (H → H) → Set H → H → Prop} (hG : LocalInvariantProp G G Q)
    (hQ : ∀ s y, Q id s y) {U V : Opens M} (hUV : U ≤ V) :
    LiftProp Q (Opens.inclusion hUV : U → V) := by
  intro x
  change LiftPropAt Q (id ∘ Opens.inclusion hUV) x
  rw [← hG.liftPropAt_iff_comp_inclusion hUV]
  apply hG.liftProp_id hQ

end LocalInvariantProp

section LocalStructomorph

variable (G)

open OpenPartialHomeomorph

/-- A function from a model space `H` to itself is a local structomorphism, with respect to a
structure groupoid `G` for `H`, relative to a set `s` in `H`, if for all points `x` in the set, the
function agrees with a `G`-structomorphism on `s` in a neighbourhood of `x`.

The `G`-structomorphism has to be defined only on a neighborhood of `x` within `s`. In particular,
this definition doesn't say that `f` is open near `x`. -/
def IsLocalStructomorphWithinAt (f : H → H) (s : Set H) (x : H) : Prop :=
  x ∈ s → ∃ e : PartialHomeomorph H H, e ∈ G ∧ EqOn f e (s ∩ e.source) ∧ e.source ∈ 𝓝[s] x

/-- For a groupoid `G` which is `ClosedUnderRestriction`, being a local structomorphism is a local
invariant property. -/
theorem isLocalStructomorphWithinAt_localInvariantProp [ClosedUnderRestriction G] :
    LocalInvariantProp G G (IsLocalStructomorphWithinAt G) :=
  { is_local := by
      intro s x u f hu hux
      constructor
      · rintro h hx
        rcases h hx.1 with ⟨e, heG, hef, hex⟩
        exact ⟨e, heG, hef.mono (by gcongr; exact inter_subset_left),
          nhdsWithin_mono _ inter_subset_left hex⟩
      · rintro h hx
        rcases h ⟨hx, hux⟩ with ⟨e, heG, hef, hex⟩
        refine ⟨e.restr u, closedUnderRestriction' heG u, ?_, ?_⟩
        · rintro y ⟨hys, hye, hyu⟩
          exact hef ⟨⟨hys, hyu⟩, hye⟩
        · rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hux))] at hex
          exact inter_mem hex (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hux))
    right_invariance' := by
      rintro s x f e' he'G he'x h ⟨-, hx⟩
      have hxs : x ∈ s := by simpa only [mem_preimage, e'.left_inv he'x] using hx
      rcases h hxs with ⟨e, heG, hef, hex⟩
      refine ⟨e'.symm.trans e, G.trans (G.symm he'G) heG, ?_, ?_⟩
      · rintro y ⟨⟨-, hys⟩, -, hye⟩
        exact hef ⟨hys, hye⟩
      · have : Tendsto e'.symm (𝓝[e'.target ∩ e'.symm ⁻¹' s] (e' x)) (𝓝[s] x) := by
          have := (e'.continuousOn_symm _ (e'.map_source he'x)).mono
            (inter_subset_left (t := e'.symm ⁻¹' s))
          rw [ContinuousWithinAt, e'.left_inv he'x] at this
          exact tendsto_nhdsWithin_iff.2 ⟨this, eventually_mem_nhdsWithin.mono fun _ hy ↦ hy.2⟩
        exact inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left) (this hex)
    congr_of_forall := by
      intro s x f g hfgs _ h hx
      rcases h hx with ⟨e, heG, hef, hex⟩
      refine ⟨e, heG, ?_, hex⟩
      intro y hy
      rw [← hef hy, hfgs y hy.1]
    left_invariance' := by
      intro s x f e' he'G hs hfx h hx
      rcases h hx with ⟨e, heG, hef, hex⟩
      refine ⟨e.trans e', G.trans heG he'G, ?_, ?_⟩
      · rintro y ⟨hys, hye, -⟩
        exact congrArg e' (hef ⟨hys, hye⟩)
      · filter_upwards [hex, self_mem_nhdsWithin] with y hye hys
        exact ⟨hye, show e y ∈ e'.source from hef ⟨hys, hye⟩ ▸ hs hys⟩ }

/-- A slight reformulation of `IsLocalStructomorphWithinAt` when `f` is an open partial homeomorph.
  This gives us an `e` that is defined on a subset of `f.source`. -/
theorem _root_.OpenPartialHomeomorph.isLocalStructomorphWithinAt_iff {G : StructureGroupoid H}
    [ClosedUnderRestriction G] (f : OpenPartialHomeomorph H H) {s : Set H} {x : H}
    (hx : x ∈ f.source ∪ sᶜ) :
    G.IsLocalStructomorphWithinAt (⇑f) s x ↔
      x ∈ s → ∃ e : PartialHomeomorph H H,
      e ∈ G ∧ e.source ⊆ f.source ∧ EqOn f (⇑e) (s ∩ e.source) ∧ e.source ∈ 𝓝[s] x := by
  constructor
  · intro hf h2x
    obtain ⟨e, he, hfe, hxe⟩ := hf h2x
    refine ⟨e.restr f.source, closedUnderRestriction' he _, inter_subset_right,
      hfe.mono (inter_subset_inter_right _ inter_subset_left), inter_mem hxe ?_⟩
    exact mem_nhdsWithin_of_mem_nhds <|
      f.open_source.mem_nhds <| hx.resolve_right (not_not.mpr h2x)
  · intro hf hx
    obtain ⟨e, he, -, hfe, hxe⟩ := hf hx
    exact ⟨e, he, hfe, hxe⟩

/-- A slight reformulation of `IsLocalStructomorphWithinAt` when `f` is an open partial homeomorph
and the set we're considering is a superset of `f.source`. -/
theorem _root_.OpenPartialHomeomorph.isLocalStructomorphWithinAt_iff' {G : StructureGroupoid H}
    [ClosedUnderRestriction G] (f : OpenPartialHomeomorph H H) {s : Set H} {x : H}
    (hs : f.source ⊆ s) (hx : x ∈ f.source ∪ sᶜ) :
    G.IsLocalStructomorphWithinAt (⇑f) s x ↔
      x ∈ s → ∃ e : PartialHomeomorph H H,
      e ∈ G ∧ e.source ⊆ f.source ∧ EqOn f (⇑e) e.source ∧ e.source ∈ 𝓝 x := by
  rw [f.isLocalStructomorphWithinAt_iff hx]
  refine forall_congr' fun hxs ↦ exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  refine and_congr_right fun h2e ↦ ?_
  rw [inter_eq_right.mpr (h2e.trans hs), nhdsWithin_eq_nhds.2]
  exact mem_of_superset (f.open_source.mem_nhds <| hx.resolve_right (not_not.mpr hxs)) hs

/-- A slight reformulation of `IsLocalStructomorphWithinAt` when `f` is an open partial homeomorph
and the set we're considering is `f.source`. -/
theorem _root_.OpenPartialHomeomorph.isLocalStructomorphWithinAt_source_iff
    {G : StructureGroupoid H} [ClosedUnderRestriction G] (f : OpenPartialHomeomorph H H) {x : H} :
    G.IsLocalStructomorphWithinAt (⇑f) f.source x ↔
      x ∈ f.source → ∃ e : PartialHomeomorph H H,
      e ∈ G ∧ e.source ⊆ f.source ∧ EqOn f (⇑e) e.source ∧ e.source ∈ 𝓝 x :=
  haveI : x ∈ f.source ∪ f.sourceᶜ := by simp_rw [union_compl_self, mem_univ]
  f.isLocalStructomorphWithinAt_iff' Subset.rfl this

variable {H₁ : Type*} [TopologicalSpace H₁] {H₂ : Type*} [TopologicalSpace H₂] {H₃ : Type*}
  [TopologicalSpace H₃] [ChartedSpace H₁ H₂] [ChartedSpace H₂ H₃] {G₁ : StructureGroupoid H₁}
  [HasGroupoid H₂ G₁] [ClosedUnderRestriction G₁] (G₂ : StructureGroupoid H₂) [HasGroupoid H₃ G₂]

theorem HasGroupoid.comp
    (H : ∀ e : OpenPartialHomeomorph H₂ H₂, e.toPartialHomeomorph ∈ G₂ →
      LiftPropOn (IsLocalStructomorphWithinAt G₁) e e.source) :
    @HasGroupoid H₁ _ H₃ _ (ChartedSpace.comp H₁ H₂ H₃) G₁ :=
  let _ := ChartedSpace.comp H₁ H₂ H₃
  { chartAt_symm_trans_chartAt_mem := by
      intro p p'
      rw [chartAt_comp, chartAt_comp]
      have hf := G₁.chart_mem_maximalAtlas (chartAt H₂ p p)
      have hf' := G₁.chart_mem_maximalAtlas (chartAt H₂ p' p')
      have hee' := G₂.chartAt_symm_trans_chartAt_mem p p'
      set e := chartAt H₂ p
      set e' := chartAt H₂ p'
      set f := chartAt H₁ (e p)
      set f' := chartAt H₁ (e' p')
      apply G₁.locality
      intro x hx
      simp only [mfld_simps] at hx
      have hxs : x ∈ f.target ∩ f.symm ⁻¹' (e.symm ≫ₕ e').source := by simp only [hx, mfld_simps]
      have hxs' : x ∈ f.target ∩
          f.symm ⁻¹' ((e.symm ≫ₕ e').source ∩ e.symm ≫ₕ e' ⁻¹' f'.source) := by
        simp only [hx, mfld_simps]
      obtain ⟨φ, hφG₁, hφ, hφ_dom⟩ := LocalInvariantProp.liftPropOn_indep_chart
        (isLocalStructomorphWithinAt_localInvariantProp G₁) hf hf'
        (H _ hee') hxs' hxs
      obtain ⟨t, ht, hxt, htφ⟩ := mem_nhdsWithin.1 hφ_dom
      simp_rw [← OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_assoc] at hφ
      simp_rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc]
      have hsub : (f.symm ≫ₕ e.symm ≫ₕ e' ≫ₕ f').source ⊆
          f.target ∩ f.symm ⁻¹' (e.symm ≫ₕ e').source := by mfld_set_tac
      refine ⟨t, ht, hxt, G₁.mem_of_eqOnSource (closedUnderRestriction' hφG₁
        ((f.symm ≫ₕ e.symm ≫ₕ e' ≫ₕ f').source ∩ t)) ⟨?_, ?_⟩⟩
      · ext y
        exact ⟨fun hy ↦ ⟨htφ ⟨hy.2, hsub hy.1⟩, hy⟩, fun hy ↦ hy.2⟩
      · exact fun y hy ↦ hφ ⟨hsub hy.1, htφ ⟨hy.2, hsub hy.1⟩⟩ }

end LocalStructomorph

end StructureGroupoid
