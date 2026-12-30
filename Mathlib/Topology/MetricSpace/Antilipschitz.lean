/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Antilipschitz functions

We say that a map `f : X → Y` between two (extended) metric spaces is
`AntilipschitzWith K`, `K ≥ 0`, if for all `x, y` we have `edist x y ≤ K * edist (f x) (f y)`.
For a metric space, the latter inequality is equivalent to `dist x y ≤ K * dist (f x) (f y)`.

## Implementation notes

The parameter `K` has type `ℝ≥0`. This way we avoid conjunction in the definition and have
coercions both to `ℝ` and `ℝ≥0∞`. We do not require `0 < K` in the definition, mostly because
we do not have a `posreal` type.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped NNReal ENNReal Uniformity

variable {X Y Z : Type*}

/-- We say that `f : X → Y` is `AntilipschitzWith K` if for any two points `x`, `y` we have
`edist x y ≤ K * edist (f x) (f y)`. This can also be used as a predicate for bounded below
linear operators, see `antilipschitzWith_iff_exists_mul_le_norm`. -/
def AntilipschitzWith [EDist X] [EDist Y] (K : ℝ≥0) (f : X → Y) :=
  ∀ x y, edist x y ≤ K * edist (f x) (f y)

protected lemma AntilipschitzWith.edist_lt_top [EDist X] [PseudoMetricSpace Y] {K : ℝ≥0} {f : X → Y}
    (h : AntilipschitzWith K f) (x y : X) :
    edist x y < ⊤ :=
  (h x y).trans_lt <| ENNReal.mul_lt_top ENNReal.coe_lt_top (edist_lt_top _ _)

theorem AntilipschitzWith.edist_ne_top [PseudoEMetricSpace X] [PseudoMetricSpace Y] {K : ℝ≥0}
    {f : X → Y} (h : AntilipschitzWith K f) (x y : X) : edist x y ≠ ⊤ :=
  (h.edist_lt_top x y).ne

section Metric

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] {K : ℝ≥0} {f : X → Y}

theorem antilipschitzWith_iff_le_mul_nnDist :
    AntilipschitzWith K f ↔ ∀ x y, nnDist x y ≤ K * nnDist (f x) (f y) := by
  simp only [AntilipschitzWith, eDist_nnDist]
  norm_cast

@[deprecated (since := "2026-11-07")]
alias antilipschitzWith_iff_le_mul_nndist := antilipschitzWith_iff_le_mul_nnDist

alias ⟨AntilipschitzWith.le_mul_nnDist, AntilipschitzWith.of_le_mul_nnDist⟩ :=
  antilipschitzWith_iff_le_mul_nnDist

@[deprecated (since := "2026-11-07")]
alias AntilipschitzWith.le_mul_nndist := AntilipschitzWith.le_mul_nnDist
@[deprecated (since := "2026-11-07")]
alias AntilipschitzWith.of_le_mul_nndist := AntilipschitzWith.of_le_mul_nnDist

theorem antilipschitzWith_iff_le_mul_dist :
    AntilipschitzWith K f ↔ ∀ x y, dist x y ≤ K * dist (f x) (f y) := by
  simp only [antilipschitzWith_iff_le_mul_nnDist, dist_nnDist]
  norm_cast

alias ⟨AntilipschitzWith.le_mul_dist, AntilipschitzWith.of_le_mul_dist⟩ :=
  antilipschitzWith_iff_le_mul_dist

namespace AntilipschitzWith

theorem mul_le_nnDist (hf : AntilipschitzWith K f) (x y : X) :
    K⁻¹ * nnDist x y ≤ nnDist (f x) (f y) := by
  simpa only [div_eq_inv_mul] using NNReal.div_le_of_le_mul' (hf.le_mul_nnDist x y)

@[deprecated (since := "2026-11-07")] alias mul_le_nndist := mul_le_nnDist

theorem mul_le_dist (hf : AntilipschitzWith K f) (x y : X) :
    (K⁻¹ * dist x y : ℝ) ≤ dist (f x) (f y) := mod_cast hf.mul_le_nnDist x y

end AntilipschitzWith

end Metric

namespace AntilipschitzWith

variable {K : ℝ≥0} {f : X → Y}

open Metric

section WeakPseudoEMetricSpace

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
  [TopologicalSpace Z] [WeakPseudoEMetricSpace Z]

-- uses neither `f` nor `hf`
/-- Extract the constant from `hf : AntilipschitzWith K f`. This is useful, e.g.,
if `K` is given by a long formula, and we want to reuse this value. -/
@[nolint unusedArguments]
protected def k (_hf : AntilipschitzWith K f) : ℝ≥0 := K

protected theorem injective {X : Type*} {Y : Type*} [EMetricSpace X] [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : AntilipschitzWith K f) : Function.Injective f := fun x y h => by
  simpa only [h, edist_self, mul_zero, edist_le_zero] using hf x y

@[gcongr]
protected theorem mono (hf : AntilipschitzWith K f) {K' : ℝ≥0} (h : K ≤ K') :
    AntilipschitzWith K' f :=
  fun x y ↦ (hf x y).trans <| by gcongr

theorem mul_le_edist (hf : AntilipschitzWith K f) (x y : X) :
    (K : ℝ≥0∞)⁻¹ * edist x y ≤ edist (f x) (f y) := by
  rw [mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul' (hf x y)

theorem ediam_preimage_le (hf : AntilipschitzWith K f) (s : Set Y) :
    ediam (f ⁻¹' s) ≤ K * ediam s :=
  ediam_le fun x hx y hy => by grw [hf x y, edist_le_ediam_of_mem (mem_preimage.1 hx) hy]

theorem le_mul_ediam_image (hf : AntilipschitzWith K f) (s : Set X) :
    ediam s ≤ K * ediam (f '' s) :=
  (ediam_mono (subset_preimage_image _ _)).trans (hf.ediam_preimage_le (f '' s))

protected theorem id : AntilipschitzWith 1 (id : X → X) := fun x y => by
  simp [id]

theorem comp {Kg : ℝ≥0} {g : Y → Z} (hg : AntilipschitzWith Kg g) {Kf : ℝ≥0} {f : X → Y}
    (hf : AntilipschitzWith Kf f) : AntilipschitzWith (Kf * Kg) (g ∘ f) := fun x y =>
  calc
    edist x y ≤ Kf * edist (f x) (f y) := hf x y
    _ ≤ Kf * (Kg * edist (g (f x)) (g (f y))) := mul_right_mono (hg _ _)
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]; rfl

theorem domRestrict (hf : AntilipschitzWith K f) (s : Set X) :
    AntilipschitzWith K (s.domRestrict f) := fun x y => hf x y

@[deprecated (since := "2026-07-19")] alias restrict := domRestrict

theorem codRestrict (hf : AntilipschitzWith K f) {s : Set Y} (hs : ∀ x, f x ∈ s) :
    AntilipschitzWith K (s.codRestrict f hs) := fun x y => hf x y

theorem to_rightInvOn' {s : Set X} (hf : AntilipschitzWith K (s.domRestrict f)) {g : Y → X}
    {t : Set Y} (g_maps : MapsTo g t s) (g_inv : RightInvOn g f t) :
    LipschitzWith K (t.domRestrict g) := fun x y => by
  simpa only [domRestrict_apply, g_inv x.mem, g_inv y.mem, Subtype.edist_mk_mk]
    using! hf ⟨g x, g_maps x.mem⟩ ⟨g y, g_maps y.mem⟩

theorem to_rightInvOn (hf : AntilipschitzWith K f) {g : Y → X} {t : Set Y} (h : RightInvOn g f t) :
    LipschitzWith K (t.domRestrict g) := (hf.domRestrict univ).to_rightInvOn' (mapsTo_univ g t) h

theorem to_rightInverse (hf : AntilipschitzWith K f) {g : Y → X} (hg : Function.RightInverse g f) :
    LipschitzWith K g := by
  intro x y
  have := hf (g x) (g y)
  rwa [hg x, hg y] at this

end WeakPseudoEMetricSpace

section PseudoEMetricSpace

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

theorem comap_uniformity_le (hf : AntilipschitzWith K f) : (𝓤 Y).comap (Prod.map f f) ≤ 𝓤 X := by
  refine ((uniformity_basis_edist.comap _).le_basis_iff uniformity_basis_edist).2 fun ε h₀ => ?_
  refine ⟨(↑K)⁻¹ * ε, ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top) h₀.ne', ?_⟩
  refine fun x hx => (hf x.1 x.2).trans_lt ?_
  rw [mul_comm, ← div_eq_mul_inv] at hx
  rw [mul_comm]
  exact ENNReal.mul_lt_of_lt_div hx

theorem isUniformInducing (hf : AntilipschitzWith K f) (hfc : UniformContinuous f) :
    IsUniformInducing f :=
  ⟨le_antisymm hf.comap_uniformity_le hfc.le_comap⟩

lemma isUniformEmbedding {X Y : Type*} [EMetricSpace X] [PseudoEMetricSpace Y] {K : ℝ≥0} {f : X → Y}
    (hf : AntilipschitzWith K f) (hfc : UniformContinuous f) : IsUniformEmbedding f :=
  ⟨hf.isUniformInducing hfc, hf.injective⟩

theorem comap_nhds_le (hf : AntilipschitzWith K f) (x : X) : (𝓝 (f x)).comap f ≤ 𝓝 x := by
  simp only [nhds_eq_comap_uniformity]
  grw [← hf.comap_uniformity_le]
  simp [comap_comap, Function.comp_def]

theorem isInducing (hf : AntilipschitzWith K f) (hfc : Continuous f) : IsInducing f :=
  isInducing_iff_nhds.mpr fun x ↦ le_antisymm (hfc.tendsto x).le_comap <| hf.comap_nhds_le _

lemma isEmbedding {X Y : Type*} [EMetricSpace X] [PseudoEMetricSpace Y] {K : ℝ≥0} {f : X → Y}
    (hf : AntilipschitzWith K f) (hfc : Continuous f) : IsEmbedding f :=
  hf.isInducing hfc |>.isEmbedding

theorem isComplete_range [CompleteSpace X] (hf : AntilipschitzWith K f)
    (hfc : UniformContinuous f) : IsComplete (range f) :=
  (hf.isUniformInducing hfc).isComplete_range

theorem isClosed_range {X Y : Type*} [PseudoEMetricSpace X] [EMetricSpace Y] [CompleteSpace X]
    {f : X → Y} {K : ℝ≥0} (hf : AntilipschitzWith K f) (hfc : UniformContinuous f) :
    IsClosed (range f) :=
  (hf.isComplete_range hfc).isClosed

theorem isClosedEmbedding {X : Type*} {Y : Type*} [EMetricSpace X] [EMetricSpace Y] {K : ℝ≥0}
    {f : X → Y} [CompleteSpace X] (hf : AntilipschitzWith K f) (hfc : UniformContinuous f) :
    IsClosedEmbedding f :=
  { (hf.isUniformEmbedding hfc).isEmbedding with isClosed_range := hf.isClosed_range hfc }

end PseudoEMetricSpace

section WeakPseudoEMetricSpace

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]

theorem subtypeVal (s : Set X) : AntilipschitzWith 1 ((↑) : s → X) :=
  AntilipschitzWith.id.domRestrict s

@[deprecated (since := "2026-11-10")] alias subtype_coe := subtypeVal

@[nontriviality]
theorem of_subsingleton [Subsingleton X] {K : ℝ≥0} : AntilipschitzWith K f := fun x y => by
  simp [Subsingleton.elim x y]

/-- If `f : X → Y` is `0`-antilipschitz, then `X` is a `subsingleton`. -/
protected theorem subsingleton {X Y} [TopologicalSpace X] [WeakEMetricSpace X] [EDist Y] {f : X → Y}
    (h : AntilipschitzWith 0 f) : Subsingleton X :=
  ⟨fun x y => edist_le_zero.1 <| (h x y).trans_eq <| zero_mul _⟩

/-- If `f : X → Y` is `K`-antilipschitz and `X` is nontrivial, `K` is positive. -/
protected theorem pos {X} [TopologicalSpace X] [WeakEMetricSpace X] [Nontrivial X] {f : X → Y}
    (hf : AntilipschitzWith K f) : 0 < K := by
  by_contra! h₀
  obtain rfl := h₀.eq_zero
  exact not_subsingleton X hf.subsingleton

end WeakPseudoEMetricSpace

end AntilipschitzWith

namespace AntilipschitzWith

open Metric

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
variable {K : ℝ≥0} {f : X → Y}

theorem isBounded_preimage (hf : AntilipschitzWith K f) {s : Set Y} (hs : IsBounded s) :
    IsBounded (f ⁻¹' s) :=
  isBounded_iff_ediam_ne_top.2 <| ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hs.ediam_ne_top) (hf.ediam_preimage_le _)

theorem tendsto_cobounded (hf : AntilipschitzWith K f) : Tendsto f (cobounded X) (cobounded Y) :=
  compl_surjective.forall.2 fun _ ↦ hf.isBounded_preimage

/-- The image of a proper space under an expanding onto map is proper. -/
protected theorem properSpace {X : Type*} [MetricSpace X] {K : ℝ≥0} {f : X → Y} [ProperSpace X]
    (hK : AntilipschitzWith K f) (f_cont : Continuous f) (hf : Function.Surjective f) :
    ProperSpace Y := by
  refine ⟨fun x₀ r => ?_⟩
  let K := f ⁻¹' closedBall x₀ r
  have A : IsClosed K := isClosed_closedBall.preimage f_cont
  have B : IsBounded K := hK.isBounded_preimage isBounded_closedBall
  have : IsCompact K := isCompact_iff_isClosed_bounded.2 ⟨A, B⟩
  convert this.image f_cont
  exact (hf.image_preimage _).symm

theorem isBounded_of_image2_left (f : X → Y → Z) {K₁ : ℝ≥0}
    (hf : ∀ b, AntilipschitzWith K₁ fun a => f a b) {s : Set X} {t : Set Y}
    (hst : IsBounded (Set.image2 f s t)) : IsBounded s ∨ IsBounded t := by
  contrapose! hst
  obtain ⟨b, hb⟩ : t.Nonempty := nonempty_of_not_isBounded hst.2
  have : ¬IsBounded (Set.image2 f s {b}) := by
    intro h
    apply hst.1
    rw [Set.image2_singleton_right] at h
    replace h := (hf b).isBounded_preimage h
    exact h.subset (subset_preimage_image _ _)
  exact mt (IsBounded.subset · (image2_subset subset_rfl (singleton_subset_iff.mpr hb))) this

theorem isBounded_of_image2_right {f : X → Y → Z} {K₂ : ℝ≥0} (hf : ∀ a, AntilipschitzWith K₂ (f a))
    {s : Set X} {t : Set Y} (hst : IsBounded (Set.image2 f s t)) : IsBounded s ∨ IsBounded t :=
  Or.symm <| isBounded_of_image2_left (flip f) hf <| image2_swap f s t ▸ hst

end AntilipschitzWith

theorem LipschitzWith.to_rightInverse [EDist X] [EDist Y] {K : ℝ≥0}
    {f : X → Y} (hf : LipschitzWith K f) {g : Y → X} (hg : Function.RightInverse g f) :
    AntilipschitzWith K g := fun x y => by simpa only [hg _] using hf (g x) (g y)
