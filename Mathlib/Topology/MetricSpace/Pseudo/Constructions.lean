/-
Copyright (c) 2015 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Robert Y. Lewis, Johannes Hölzl, Mario Carneiro, Sébastien Gouëzel
-/
module

public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Nonneg
public import Mathlib.Topology.Order.Positive

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Products of pseudometric spaces and other constructions

This file constructs the supremum distance on binary products of pseudometric spaces and provides
instances for type synonyms.
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open scoped NNReal

variable {α β : Type*} [PseudoMetricSpace α]

/-- Pseudometric space structure pulled back by a function. -/
abbrev PseudoMetricSpace.induced {α β} (f : α → β) (m : PseudoMetricSpace β) :
    PseudoMetricSpace α where
  dist x y := dist (f x) (f y)
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _
  edist x y := edist (f x) (f y)
  edist_dist _ _ := edist_dist _ _
  toUniformSpace := UniformSpace.comap f m.toUniformSpace
  uniformity_dist := (uniformity_basis_dist.comap _).eq_biInf
  toBornology := Bornology.induced f
  cobounded_sets := Set.ext fun s => mem_comap_iff_compl.trans <| by
    simp only [← isBounded_def, isBounded_iff, forall_mem_image, mem_ofPred]

/-- Pull back a pseudometric space structure by an inducing map. This is a version of
`PseudoMetricSpace.induced` useful in case if the domain already has a `TopologicalSpace`
structure. -/
@[instance_reducible]
def Topology.IsInducing.comapPseudoMetricSpace {α β : Type*} [TopologicalSpace α]
    [m : PseudoMetricSpace β] {f : α → β} (hf : IsInducing f) : PseudoMetricSpace α :=
  .replaceTopology (.induced f m) hf.eq_induced

/-- Pull back a pseudometric space structure by a uniform inducing map. This is a version of
`PseudoMetricSpace.induced` useful in case if the domain already has a `UniformSpace`
structure. -/
@[instance_reducible]
def IsUniformInducing.comapPseudoMetricSpace {α β} [UniformSpace α] [m : PseudoMetricSpace β]
    (f : α → β) (h : IsUniformInducing f) : PseudoMetricSpace α :=
  .replaceUniformity (.induced f m) h.comap_uniformity.symm

namespace Subtype

variable {p : α → Prop}

instance pseudoMetricSpace : PseudoMetricSpace (Subtype p) :=
  PseudoMetricSpace.induced Subtype.val ‹_›

lemma dist_eq (x y : Subtype p) : dist x y = dist (x : α) y := rfl

lemma nnDist_eq (x y : Subtype p) : nnDist x y = nnDist (x : α) y := rfl

@[deprecated (since := "2026-11-07")] alias nndist_eq := nnDist_eq

@[simp]
theorem preimage_ball (a : {a // p a}) (r : ℝ) : Subtype.val ⁻¹' (ball a.val r) = ball a r :=
  rfl

@[simp]
theorem preimage_closedBall {p : α → Prop} (a : {a // p a}) (r : ℝ) :
    Subtype.val ⁻¹' (closedBall a.val r) = closedBall a r :=
  rfl

@[simp]
theorem image_ball {p : α → Prop} (a : {a // p a}) (r : ℝ) :
    Subtype.val '' (ball a r) = ball a.val r ∩ {a | p a} := by
  rw [← preimage_ball, image_preimage_eq_inter_range, range_val_subtype]

@[simp]
theorem image_closedBall {p : α → Prop} (a : {a // p a}) (r : ℝ) :
    Subtype.val '' (closedBall a r) = closedBall a.val r ∩ {a | p a} := by
  rw [← preimage_closedBall, image_preimage_eq_inter_range, range_val_subtype]

end Subtype

namespace Nonneg
variable {M : Type*} [Zero M] [LE M] [PseudoMetricSpace M]

instance : PseudoMetricSpace (Nonneg M) := isInducing_val.comapPseudoMetricSpace

lemma dist_def (x y : Nonneg M) : dist x y = dist (x : M) y := rfl
lemma nnDist_def (x y : Nonneg M) : nnDist x y = nnDist (x : M) y := rfl

lemma isUniformInducing_val : IsUniformInducing (val : Nonneg M → M) := ⟨rfl⟩

lemma isUniformEmbedding_val : IsUniformEmbedding (val : Nonneg M → M) :=
  ⟨isUniformInducing_val, val_injective⟩

@[fun_prop]
lemma uniformContinuous_val : UniformContinuous (val : Nonneg M → M) := uniformContinuous_comap

end Nonneg

@[fun_prop]
lemma UniformContinuous.nonnegMk {M X : Type*} [Zero M] [LE M] [PseudoMetricSpace M]
    [UniformSpace X] {f : X → M} (hf : UniformContinuous f) (hf₀ : ∀ x, 0 ≤ f x) :
    UniformContinuous fun x ↦ (⟨f x, hf₀ x⟩ : Nonneg M) :=
  uniformContinuous_comap' hf

namespace Positive
variable {M : Type*} [Zero M] [LT M] [PseudoMetricSpace M]

instance : PseudoMetricSpace (Positive M) := isInducing_val.comapPseudoMetricSpace

lemma dist_def (x y : Positive M) : dist x y = dist (x : M) y := rfl
lemma nnDist_def (x y : Positive M) : nnDist x y = nnDist (x : M) y := rfl

lemma isUniformInducing_val : IsUniformInducing (val : Positive M → M) := ⟨rfl⟩

lemma isUniformEmbedding_val : IsUniformEmbedding (val : Positive M → M) :=
  ⟨isUniformInducing_val, val_injective⟩

@[fun_prop]
lemma uniformContinuous_val : UniformContinuous (val : Positive M → M) := uniformContinuous_comap

end Positive

@[fun_prop]
lemma UniformContinuous.positiveMk {M X : Type*} [Zero M] [LT M] [PseudoMetricSpace M]
    [UniformSpace X] {f : X → M} (hf : UniformContinuous f) (hf₀ : ∀ x, 0 < f x) :
    UniformContinuous fun x ↦ (⟨f x, hf₀ x⟩ : Positive M) :=
  uniformContinuous_comap' hf

namespace MulOpposite

@[to_additive]
instance instPseudoMetricSpace : PseudoMetricSpace αᵐᵒᵖ :=
  PseudoMetricSpace.induced MulOpposite.unop ‹_›

@[to_additive (attr := simp)]
lemma dist_unop (x y : αᵐᵒᵖ) : dist (unop x) (unop y) = dist x y := rfl

@[to_additive (attr := simp)]
lemma dist_op (x y : α) : dist (op x) (op y) = dist x y := rfl

@[to_additive (attr := simp)]
lemma nnDist_unop (x y : αᵐᵒᵖ) : nnDist (unop x) (unop y) = nnDist x y := rfl

@[to_additive (attr := deprecated (since := "2026-11-07"))]
alias nndist_unop := nnDist_unop

@[to_additive (attr := simp)]
lemma nnDist_op (x y : α) : nnDist (op x) (op y) = nnDist x y := rfl

@[to_additive (attr := deprecated (since := "2026-11-07"))]
alias nndist_op := nnDist_op

end MulOpposite

section NNReal

instance : PseudoMetricSpace ℝ≥0 :=
  inferInstanceAs <| PseudoMetricSpace (Nonneg ℝ)

lemma NNReal.dist_eq (a b : ℝ≥0) : dist a b = |(a : ℝ) - b| := rfl

lemma NNReal.nnDist_eq (a b : ℝ≥0) : nnDist a b = max (a - b) (b - a) :=
  eq_of_forall_ge_iff fun _ => by
    simp only [max_le_iff, tsub_le_iff_right (α := ℝ≥0)]
    simp only [← NNReal.coe_le_coe, coe_nnDist, dist_eq, abs_sub_le_iff,
      tsub_le_iff_right, NNReal.coe_add]

@[deprecated (since := "2026-11-07")] alias NNReal.nndist_eq := NNReal.nnDist_eq

@[simp]
lemma NNReal.nnDist_zero_eq_val (z : ℝ≥0) : nnDist 0 z = z := by
  simp [NNReal.nnDist_eq]

@[deprecated (since := "2026-11-07")] alias NNReal.nndist_zero_eq_val := NNReal.nnDist_zero_eq_val

@[simp]
lemma NNReal.nnDist_zero_eq_val' (z : ℝ≥0) : nnDist z 0 = z := by
  rw [nnDist_comm]
  exact NNReal.nnDist_zero_eq_val z

@[deprecated (since := "2026-11-07")] alias NNReal.nndist_zero_eq_val' := NNReal.nnDist_zero_eq_val'

lemma NNReal.le_add_nnDist (a b : ℝ≥0) : a ≤ b + nnDist a b := by
  suffices (a : ℝ) ≤ (b : ℝ) + dist a b by
    rwa [← NNReal.coe_le_coe, NNReal.coe_add, coe_nnDist]
  rw [← sub_le_iff_le_add']
  exact le_of_abs_le (dist_eq a b).ge

@[deprecated (since := "2026-11-07")] alias NNReal.le_add_nndist := NNReal.le_add_nnDist

lemma NNReal.ball_zero_eq_Ico' (c : ℝ≥0) :
    Metric.ball (0 : ℝ≥0) c.toReal = Set.Ico 0 c := by ext x; simp

lemma NNReal.ball_zero_eq_Ico (c : ℝ) :
    Metric.ball (0 : ℝ≥0) c = Set.Ico 0 c.toNNReal := by
  by_cases! c_pos : 0 < c
  · convert! NNReal.ball_zero_eq_Ico' (NNReal.mk c c_pos.le)
    simp [Real.toNNReal, c_pos.le]
  simp [c_pos]

lemma NNReal.closedBall_zero_eq_Icc' (c : ℝ≥0) :
    Metric.closedBall (0 : ℝ≥0) c.toReal = Set.Icc 0 c := by ext x; simp

lemma NNReal.closedBall_zero_eq_Icc {c : ℝ} (c_nn : 0 ≤ c) :
    Metric.closedBall (0 : ℝ≥0) c = Set.Icc 0 c.toNNReal := by
  convert! NNReal.closedBall_zero_eq_Icc' (NNReal.mk c c_nn)
  simp [Real.toNNReal, c_nn]

end NNReal

namespace ULift
variable [PseudoMetricSpace β]

instance : PseudoMetricSpace (ULift β) :=
  fast_instance% PseudoMetricSpace.induced ULift.down ‹_›

lemma dist_eq (x y : ULift β) : dist x y = dist x.down y.down := rfl

lemma nnDist_eq (x y : ULift β) : nnDist x y = nnDist x.down y.down := rfl

@[deprecated (since := "2026-11-07")] alias nndist_eq := nnDist_eq

@[simp] lemma dist_up_up (x y : β) : dist (ULift.up x) (ULift.up y) = dist x y := rfl

@[simp] lemma nnDist_up_up (x y : β) : nnDist (ULift.up x) (ULift.up y) = nnDist x y := rfl

@[deprecated (since := "2026-11-07")] alias nndist_up_up := nnDist_up_up

end ULift

section Prod
variable [PseudoMetricSpace β]

instance Prod.pseudoMetricSpaceMax : PseudoMetricSpace (α × β) :=
  let i := PseudoEMetricSpace.toPseudoMetricSpaceOfDist
    (fun x y : α × β => dist x.1 y.1 ⊔ dist x.2 y.2)
    (fun x y ↦ by positivity) fun x y => by
      simp only [ENNReal.ofReal_max, Prod.edist_eq, edist_dist]
  i.replaceBornology fun s => by
    simp only [← isBounded_image_fst_and_snd, isBounded_iff_eventually, forall_mem_image, ←
      eventually_and, ← forall_and, ← max_le_iff]
    rfl

lemma Prod.dist_eq {x y : α × β} : dist x y = max (dist x.1 y.1) (dist x.2 y.2) := rfl

@[simp]
lemma dist_prod_same_left {x : α} {y₁ y₂ : β} : dist (x, y₁) (x, y₂) = dist y₁ y₂ := by
  simp [Prod.dist_eq]

@[simp]
lemma dist_prod_same_right {x₁ x₂ : α} {y : β} : dist (x₁, y) (x₂, y) = dist x₁ x₂ := by
  simp [Prod.dist_eq]

lemma ball_prod_same (x : α) (y : β) (r : ℝ) : ball x r ×ˢ ball y r = ball (x, y) r :=
  ext fun z => by simp [Prod.dist_eq]

lemma closedBall_prod_same (x : α) (y : β) (r : ℝ) :
    closedBall x r ×ˢ closedBall y r = closedBall (x, y) r := ext fun z => by simp [Prod.dist_eq]

lemma sphere_prod (x : α × β) (r : ℝ) :
    sphere x r = sphere x.1 r ×ˢ closedBall x.2 r ∪ closedBall x.1 r ×ˢ sphere x.2 r := by
  obtain hr | rfl | hr := lt_trichotomy r 0
  · simp [hr]
  · cases x
    simp_rw [← closedBall_eq_sphere_of_nonpos le_rfl, union_self, closedBall_prod_same]
  · ext ⟨x', y'⟩
    simp_rw [Set.mem_union, Set.mem_prod, Metric.mem_closedBall, Metric.mem_sphere, Prod.dist_eq,
      max_eq_iff]
    refine or_congr (and_congr_right ?_) (and_comm.trans (and_congr_left ?_))
    all_goals rintro rfl; rfl

end Prod

lemma uniformContinuous_dist : UniformContinuous fun p : α × α => dist p.1 p.2 :=
  Metric.uniformContinuous_iff.2 fun ε ε0 =>
    ⟨ε / 2, half_pos ε0, fun {a b} h =>
      calc dist (dist a.1 a.2) (dist b.1 b.2) ≤ dist a.1 b.1 + dist a.2 b.2 :=
        dist_dist_dist_le _ _ _ _
      _ ≤ dist a b + dist a b := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ < ε / 2 + ε / 2 := add_lt_add h h
      _ = ε := add_halves ε⟩

protected lemma UniformContinuous.dist [UniformSpace β] {f g : β → α} (hf : UniformContinuous f)
    (hg : UniformContinuous g) : UniformContinuous fun b => dist (f b) (g b) :=
  uniformContinuous_dist.comp (hf.prodMk hg)

@[continuity]
lemma continuous_dist : Continuous fun p : α × α ↦ dist p.1 p.2 := uniformContinuous_dist.continuous

@[continuity, fun_prop]
protected lemma Continuous.dist [TopologicalSpace β] {f g : β → α} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun b => dist (f b) (g b) :=
  continuous_dist.comp₂ hf hg

protected lemma Filter.Tendsto.dist {f g : β → α} {x : Filter β} {a b : α}
    (hf : Tendsto f x (𝓝 a)) (hg : Tendsto g x (𝓝 b)) :
    Tendsto (fun x => dist (f x) (g x)) x (𝓝 (dist a b)) :=
  (continuous_dist.tendsto (a, b)).comp (hf.prodMk_nhds hg)

lemma continuous_iff_continuous_dist [TopologicalSpace β] {f : β → α} :
    Continuous f ↔ Continuous fun x : β × β => dist (f x.1) (f x.2) :=
  ⟨fun h => h.fst'.dist h.snd', fun h =>
    continuous_iff_continuousAt.2 fun _ => tendsto_iff_dist_tendsto_zero.2 <|
      (h.comp (.prodMk_left _)).tendsto' _ _ <| dist_self _⟩

lemma uniformContinuous_nnDist : UniformContinuous fun p : α × α => nnDist p.1 p.2 :=
  uniformContinuous_comap' uniformContinuous_dist

@[deprecated (since := "2026-11-07")] alias uniformContinuous_nndist := uniformContinuous_nnDist

protected lemma UniformContinuous.nnDist [UniformSpace β] {f g : β → α} (hf : UniformContinuous f)
    (hg : UniformContinuous g) : UniformContinuous fun b => nnDist (f b) (g b) :=
  uniformContinuous_nnDist.comp (hf.prodMk hg)

@[deprecated (since := "2026-11-07")]
protected alias UniformContinuous.nndist := UniformContinuous.nnDist

lemma continuous_nnDist : Continuous fun p : α × α => nnDist p.1 p.2 :=
  uniformContinuous_nnDist.continuous

@[deprecated (since := "2026-11-07")] alias continuous_nndist := continuous_nnDist

@[fun_prop]
protected lemma Continuous.nnDist [TopologicalSpace β] {f g : β → α} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun b => nnDist (f b) (g b) :=
  continuous_nnDist.comp₂ hf hg

@[deprecated (since := "2026-11-07")] protected alias Continuous.nndist := Continuous.nnDist

protected lemma Filter.Tendsto.nnDist {f g : β → α} {x : Filter β} {a b : α}
    (hf : Tendsto f x (𝓝 a)) (hg : Tendsto g x (𝓝 b)) :
    Tendsto (fun x => nnDist (f x) (g x)) x (𝓝 (nnDist a b)) :=
  (continuous_nnDist.tendsto (a, b)).comp (hf.prodMk_nhds hg)

@[deprecated (since := "2026-11-07")] protected alias Filter.Tendsto.nndist := Filter.Tendsto.nnDist
