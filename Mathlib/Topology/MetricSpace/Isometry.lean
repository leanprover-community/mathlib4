/-
Copyright (c) 2018 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Isometries

We define isometries, i.e., maps between emetric spaces that preserve
the edistance (on metric spaces, these are exactly the maps that preserve distances),
and prove their basic properties. We also introduce isometric bijections.

Since a lot of elementary properties don't require `eq_of_dist_eq_zero` we start setting up the
theory for `PseudoMetricSpace` and we specialize to `MetricSpace` when needed.
-/

@[expose] public section

open Topology

noncomputable section

universe u v w

variable {F ι : Type*} {X : Type u} {Y : Type v} {Z : Type w}

open Function Set

open scoped Topology ENNReal

/-- An isometry (also known as isometric embedding) is a map preserving the edistance
between spaces with an extended distance. -/
def Isometry [EDist X] [EDist Y] (f : X → Y) : Prop :=
  ∀ x1 x2 : X, edist (f x1) (f x2) = edist x1 x2

/-- On pseudometric spaces, a map is an isometry if and only if it preserves nonnegative
distances. -/
theorem isometry_iff_nnDist_eq [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    Isometry f ↔ ∀ x y, nnDist (f x) (f y) = nnDist x y := by
  simp only [Isometry, eDist_nnDist, ENNReal.coe_inj]

@[deprecated (since := "2026-11-07")] alias isometry_iff_nndist_eq := isometry_iff_nnDist_eq

/-- On pseudometric spaces, a map is an isometry if and only if it preserves distances. -/
theorem isometry_iff_dist_eq [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    Isometry f ↔ ∀ x y, dist (f x) (f y) = dist x y := by
  simp only [isometry_iff_nnDist_eq, ← coe_nnDist, NNReal.coe_inj]

/-- An isometry preserves distances. -/
alias ⟨Isometry.dist_eq, _⟩ := isometry_iff_dist_eq

/-- A map that preserves distances is an isometry -/
alias ⟨_, Isometry.of_dist_eq⟩ := isometry_iff_dist_eq

/-- An isometry preserves non-negative distances. -/
alias ⟨Isometry.nnDist_eq, _⟩ := isometry_iff_nnDist_eq

@[deprecated (since := "2026-11-07")] alias Isometry.nndist_eq := Isometry.nnDist_eq

/-- A map that preserves non-negative distances is an isometry. -/
alias ⟨_, Isometry.of_nnDist_eq⟩ := isometry_iff_nnDist_eq

@[deprecated (since := "2026-11-07")] alias Isometry.of_nndist_eq := Isometry.of_nnDist_eq

namespace Isometry

variable {f : X → Y}

section EDist

variable [EDist X] [EDist Y] [EDist Z]

/-- An isometry preserves edistances. -/
theorem edist_eq (hf : Isometry f) (x y : X) : edist (f x) (f y) = edist x y :=
  hf x y

theorem lipschitzWith (h : Isometry f) : LipschitzWith 1 f :=
  fun x y => by simpa only [ENNReal.coe_one, one_mul] using (h x y).le

@[deprecated (since := "2026-08-16")] alias lipschitz := lipschitzWith

theorem antilipschitzWith (h : Isometry f) : AntilipschitzWith 1 f := fun x y => by
  simp only [h x y, ENNReal.coe_one, one_mul, le_refl]

@[deprecated (since := "2026-08-16")] alias antilipschitz := antilipschitzWith

/-- The identity is an isometry -/
theorem _root_.isometry_id : Isometry (id : X → X) := fun _ _ => rfl

protected theorem piMap {ι} [Fintype ι] {X Y : ι → Type*} [∀ i, EDist (X i)]
    [∀ i, EDist (Y i)] (f : ∀ i, X i → Y i) (hf : ∀ i, Isometry (f i)) :
    Isometry (Pi.map f) := fun x y => by
  simp only [edist_pi_def, (hf _).edist_eq, Pi.map_apply]

theorem _root_.isometry_swap {ι κ : Type*} [Fintype ι] [Fintype κ] {α : ι → κ → Type*}
    [∀ i j, EDist (α i j)] :
    Isometry (Function.swap : (∀ i j, α i j) → ∀ j i, α i j) := fun f g ↦ by
  simp only [edist_pi_def, Function.swap]
  exact Finset.sup_comm _ _ _

protected lemma single [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, WeakPseudoEMetricSpace (E i)] [∀ i, Zero (E i)] (i : ι) :
    Isometry (Pi.single (M := E) i) := by
  intro x y
  rw [edist_pi_def]
  refine le_antisymm (Finset.sup_le fun j ↦ ?_) (Finset.le_sup_of_le (Finset.mem_univ i) (by simp))
  obtain rfl | h := eq_or_ne i j
  · simp
  · simp [h]

/-- The composition of isometries is an isometry. -/
theorem comp {g : Y → Z} {f : X → Y} (hg : Isometry g) (hf : Isometry f) : Isometry (g ∘ f) :=
  fun _ _ => (hg _ _).trans (hf _ _)

omit [EDist X] in
lemma postcomp_pi [Fintype X] {g : Y → Z} (hg : Isometry g) : Isometry (fun f : X → Y ↦ g ∘ f) :=
  fun _ _ ↦ by simp [edist_pi_def, hg.edist_eq]

/-- The right inverse of an isometry is an isometry. -/
theorem right_inv {f : X → Y} {g : Y → X} (h : Isometry f) (hg : RightInverse g f) : Isometry g :=
  fun x y => by rw [← h, hg _, hg _]

theorem preimage_closedEBall (h : Isometry f) (x : X) (r : ℝ≥0∞) :
    f ⁻¹' Metric.closedEBall (f x) r = Metric.closedEBall x r := by
  ext y
  simp [h.edist_eq]

theorem preimage_eball (h : Isometry f) (x : X) (r : ℝ≥0∞) :
    f ⁻¹' Metric.eball (f x) r = Metric.eball x r := by
  ext y
  simp [h.edist_eq]

theorem mapsTo_eball (hf : Isometry f) (x : X) (r : ℝ≥0∞) :
    MapsTo f (Metric.eball x r) (Metric.eball (f x) r) :=
  (hf.preimage_eball x r).ge

theorem mapsTo_closedEBall (hf : Isometry f) (x : X) (r : ℝ≥0∞) :
    MapsTo f (Metric.closedEBall x r) (Metric.closedEBall (f x) r) :=
  (hf.preimage_closedEBall x r).ge

/-- The injection from a subtype is an isometry -/
theorem _root_.isometry_subtypeVal {s : Set X} : Isometry ((↑) : s → X) := fun _ _ => rfl

@[deprecated (since := "2026-11-10")]
alias _root_.isometry_subtype_coe := _root_.isometry_subtypeVal

theorem _root_.NNReal.isometry_coe : Isometry ((↑) : NNReal → ℝ) := fun _ _ ↦ rfl

end EDist

section WeakPseudoEMetricSpace

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]

/-- Any map on a subsingleton is an isometry -/
@[nontriviality]
theorem _root_.isometry_subsingleton [Subsingleton X] : Isometry f := fun x y => by
  rw [Subsingleton.elim x y]; simp

/-- Isometries preserve the diameter in weak pseudoemetric spaces. -/
theorem ediam_image (hf : Isometry f) (s : Set X) : Metric.ediam (f '' s) = Metric.ediam s :=
  eq_of_forall_ge_iff fun d => by simp only [Metric.ediam_le_iff, forall_mem_image, hf.edist_eq]

theorem ediam_range (hf : Isometry f) : Metric.ediam (range f) = Metric.ediam (univ : Set X) := by
  rw [← image_univ]
  exact hf.ediam_image univ

end WeakPseudoEMetricSpace

/-- An isometry is continuous. -/
protected theorem continuous [PseudoEMetricSpace X] [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    (hf : Isometry f) : Continuous f :=
  hf.lipschitzWith.continuous

section PseudoEMetricSpace

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

theorem prodMap {δ} [PseudoEMetricSpace δ] {f : X → Y} {g : Z → δ} (hf : Isometry f)
    (hg : Isometry g) : Isometry (Prod.map f g) := fun x y => by
  simp only [Prod.edist_eq, Prod.map_fst, hf.edist_eq, Prod.map_snd, hg.edist_eq]

protected lemma inl [AddZeroClass X] [AddZeroClass Y] : Isometry (AddMonoidHom.inl X Y) := by
  intro x y
  rw [Prod.edist_eq]
  simp

protected lemma inr [AddZeroClass X] [AddZeroClass Y] : Isometry (AddMonoidHom.inr X Y) := by
  intro x y
  rw [Prod.edist_eq]
  simp

/-- An isometry from a metric space is a uniform continuous map -/
protected theorem uniformContinuous (hf : Isometry f) : UniformContinuous f :=
  hf.lipschitzWith.uniformContinuous

/-- An isometry from a metric space is a uniform inducing map -/
theorem isUniformInducing (hf : Isometry f) : IsUniformInducing f :=
  hf.antilipschitzWith.isUniformInducing hf.uniformContinuous

theorem tendsto_nhds_iff {ι : Type*} {f : X → Y} {g : ι → X} {a : Filter ι} {b : X}
    (hf : Isometry f) : Filter.Tendsto g a (𝓝 b) ↔ Filter.Tendsto (f ∘ g) a (𝓝 (f b)) :=
  hf.isUniformInducing.isInducing.tendsto_nhds_iff

theorem comp_continuousOn_iff {Z} [TopologicalSpace Z] (hf : Isometry f) {g : Z → X} {s : Set Z} :
    ContinuousOn (f ∘ g) s ↔ ContinuousOn g s :=
  hf.isUniformInducing.isInducing.continuousOn_iff.symm

theorem comp_continuous_iff {Z} [TopologicalSpace Z] (hf : Isometry f) {g : Z → X} :
    Continuous (f ∘ g) ↔ Continuous g :=
  hf.isUniformInducing.isInducing.continuous_iff.symm

end PseudoEMetricSpace

--section
section EMetricIsometry

/-- An isometry from a weak emetric space is injective -/
protected theorem injective [TopologicalSpace X] [WeakEMetricSpace X] [TopologicalSpace Y]
    [WeakPseudoEMetricSpace Y] {f : X → Y} (h : Isometry f) : Injective f := fun x y hxy => by
  apply eq_of_edist_eq_zero
  rw [← h.edist_eq, hxy, edist_self]

variable [EMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y}

/-- An isometry from an emetric space is a uniform embedding -/
lemma isUniformEmbedding (hf : Isometry f) : IsUniformEmbedding f :=
  hf.antilipschitzWith.isUniformEmbedding hf.lipschitzWith.uniformContinuous

/-- An isometry from an emetric space is an embedding -/
theorem isEmbedding (hf : Isometry f) : IsEmbedding f := hf.isUniformEmbedding.isEmbedding

/-- An isometry from a complete emetric space is a closed embedding -/
theorem isClosedEmbedding [CompleteSpace X] [EMetricSpace Z] {f : X → Z} (hf : Isometry f) :
    IsClosedEmbedding f :=
  hf.antilipschitzWith.isClosedEmbedding hf.lipschitzWith.uniformContinuous

end EMetricIsometry

--section
section PseudoMetricIsometry

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- An isometry preserves the diameter in pseudometric spaces. -/
theorem diam_image (hf : Isometry f) (s : Set X) : Metric.diam (f '' s) = Metric.diam s := by
  rw [Metric.diam, Metric.diam, hf.ediam_image]

theorem diam_range (hf : Isometry f) : Metric.diam (range f) = Metric.diam (univ : Set X) := by
  rw [← image_univ]
  exact hf.diam_image univ

theorem preimage_setOfPred_dist (hf : Isometry f) (x : X) (p : ℝ → Prop) :
    f ⁻¹' { y | p (dist y (f x)) } = { y | p (dist y x) } := by
  simp [hf.dist_eq]

@[deprecated (since := "2026-07-09")] alias preimage_setOf_dist := preimage_setOfPred_dist

theorem preimage_closedBall (hf : Isometry f) (x : X) (r : ℝ) :
    f ⁻¹' Metric.closedBall (f x) r = Metric.closedBall x r :=
  hf.preimage_setOfPred_dist x (· ≤ r)

theorem preimage_ball (hf : Isometry f) (x : X) (r : ℝ) :
    f ⁻¹' Metric.ball (f x) r = Metric.ball x r :=
  hf.preimage_setOfPred_dist x (· < r)

theorem preimage_sphere (hf : Isometry f) (x : X) (r : ℝ) :
    f ⁻¹' Metric.sphere (f x) r = Metric.sphere x r :=
  hf.preimage_setOfPred_dist x (· = r)

theorem mapsTo_ball (hf : Isometry f) (x : X) (r : ℝ) :
    MapsTo f (Metric.ball x r) (Metric.ball (f x) r) :=
  (hf.preimage_ball x r).ge

theorem mapsTo_sphere (hf : Isometry f) (x : X) (r : ℝ) :
    MapsTo f (Metric.sphere x r) (Metric.sphere (f x) r) :=
  (hf.preimage_sphere x r).ge

theorem mapsTo_closedBall (hf : Isometry f) (x : X) (r : ℝ) :
    MapsTo f (Metric.closedBall x r) (Metric.closedBall (f x) r) :=
  (hf.preimage_closedBall x r).ge

end PseudoMetricIsometry

-- section
end Isometry

-- namespace
/-- A uniform embedding from a uniform space to a metric space is an isometry with respect to the
induced metric space structure on the source space. -/
theorem IsUniformEmbedding.to_isometry {X Y} [UniformSpace X] [MetricSpace Y] {f : X → Y}
    (h : IsUniformEmbedding f) : (letI := h.comapMetricSpace f; Isometry f) :=
  let _ := h.comapMetricSpace f
  Isometry.of_dist_eq fun _ _ => rfl

/-- An embedding from a topological space to a pseudometric space is an isometry with respect to the
induced pseudometric space structure on the source space. -/
theorem Topology.IsEmbedding.to_isometry {X Y} [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (h : IsEmbedding f) : (letI := h.comapPseudoMetricSpace; Isometry f) :=
  let _ := h.comapPseudoMetricSpace
  Isometry.of_dist_eq fun _ _ => rfl

theorem PseudoEMetricSpace.isometry_induced (f : X → Y) [m : PseudoEMetricSpace Y] :
    letI := m.induced f; Isometry f := fun _ _ ↦ rfl

theorem PseudoMetricSpace.isometry_induced (f : X → Y) [m : PseudoMetricSpace Y] :
    letI := m.induced f; Isometry f := fun _ _ ↦ rfl

theorem EMetricSpace.isometry_induced (f : X → Y) (hf : f.Injective) [m : EMetricSpace Y] :
    letI := m.induced f hf; Isometry f := fun _ _ ↦ rfl

theorem MetricSpace.isometry_induced (f : X → Y) (hf : f.Injective) [m : MetricSpace Y] :
    letI := m.induced f hf; Isometry f := fun _ _ ↦ rfl

/-- `IsometryClass F α β` states that `F` is a type of isometries. -/
class IsometryClass (F : Type*) (α β : outParam Type*)
    [EDist α] [EDist β] [FunLike F α β] : Prop where
  protected isometry (f : F) : Isometry f

namespace IsometryClass

section EDist

variable [EDist X] [EDist Y] [FunLike F X Y] [IsometryClass F X Y] (f : F)

protected theorem edist_eq (x y : X) : edist (f x) (f y) = edist x y :=
  (IsometryClass.isometry f).edist_eq x y

protected theorem lipschitzWith : LipschitzWith 1 f :=
  (IsometryClass.isometry f).lipschitzWith

@[deprecated (since := "2026-09-11")]
protected alias lipschitz := IsometryClass.lipschitzWith

protected theorem antilipschitzWith : AntilipschitzWith 1 f :=
  (IsometryClass.isometry f).antilipschitzWith

@[deprecated (since := "2026-09-11")]
protected alias antilipschitz := IsometryClass.antilipschitzWith

end EDist

section WeakPseudoEMetricSpace

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
  [FunLike F X Y] [IsometryClass F X Y] (f : F)

theorem ediam_image (s : Set X) : Metric.ediam (f '' s) = Metric.ediam s :=
  (IsometryClass.isometry f).ediam_image s

theorem ediam_range : Metric.ediam (range f) = Metric.ediam (univ : Set X) :=
  (IsometryClass.isometry f).ediam_range

end WeakPseudoEMetricSpace

section Continuous

variable [PseudoEMetricSpace X] [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
  [FunLike F X Y] [IsometryClass F X Y]

protected theorem continuous (f : F) : Continuous f :=
  (IsometryClass.isometry f).continuous

instance toContinuousMapClass : ContinuousMapClass F X Y where
  map_continuous := IsometryClass.continuous

end Continuous

instance toHomeomorphClass [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [EquivLike F X Y] [IsometryClass F X Y] : HomeomorphClass F X Y where
  map_continuous := IsometryClass.continuous
  inv_continuous f := ((IsometryClass.isometry f).right_inv (EquivLike.right_inv f)).continuous

section PseudoMetricSpace
variable [PseudoMetricSpace X] [PseudoMetricSpace Y] [FunLike F X Y] [IsometryClass F X Y] (f : F)

protected theorem dist_eq (x y : X) : dist (f x) (f y) = dist x y :=
  (IsometryClass.isometry f).dist_eq x y

protected theorem nnDist_eq (x y : X) : nnDist (f x) (f y) = nnDist x y :=
  (IsometryClass.isometry f).nnDist_eq x y

@[deprecated (since := "2026-11-07")] protected alias nndist_eq := IsometryClass.nnDist_eq

theorem diam_image (s : Set X) : Metric.diam (f '' s) = Metric.diam s :=
  (IsometryClass.isometry f).diam_image s

theorem diam_range : Metric.diam (range f) = Metric.diam (univ : Set X) :=
  (IsometryClass.isometry f).diam_range

end PseudoMetricSpace

end IsometryClass

-- such a bijection need not exist
/-- `X` and `Y` are isometric if there is an isometric bijection between them. -/
structure IsometryEquiv (X : Type u) (Y : Type v) [EDist X] [EDist Y]
    extends X ≃ Y where
  isometry_toFun : Isometry toFun

@[inherit_doc]
infixl:25 " ≃ᵢ " => IsometryEquiv

namespace IsometryEquiv

section EDist

variable [EDist X] [EDist Y] [EDist Z]

theorem toEquiv_injective : Injective (toEquiv : (X ≃ᵢ Y) → (X ≃ Y))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[simp] theorem toEquiv_inj {e₁ e₂ : X ≃ᵢ Y} : e₁.toEquiv = e₂.toEquiv ↔ e₁ = e₂ :=
  toEquiv_injective.eq_iff

@[macro_inline]
instance : EquivLike (X ≃ᵢ Y) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toEquiv_injective <| DFunLike.ext' h

instance : IsometryClass (IsometryEquiv X Y) X Y where
  isometry := isometry_toFun

theorem coe_eq_toEquiv (h : X ≃ᵢ Y) (a : X) : h a = h.toEquiv a := rfl

@[simp] theorem coe_toEquiv (h : X ≃ᵢ Y) : ⇑h.toEquiv = h := rfl

@[simp] theorem coe_mk (e : X ≃ Y) (h) : ⇑(mk e h) = e := rfl

protected theorem isometry (h : X ≃ᵢ Y) : Isometry h :=
  h.isometry_toFun

protected theorem bijective (h : X ≃ᵢ Y) : Bijective h :=
  h.toEquiv.bijective

protected theorem injective (h : X ≃ᵢ Y) : Injective h :=
  h.toEquiv.injective

protected theorem surjective (h : X ≃ᵢ Y) : Surjective h :=
  h.toEquiv.surjective

protected theorem edist_eq (h : X ≃ᵢ Y) (x y : X) : edist (h x) (h y) = edist x y :=
  h.isometry.edist_eq x y

protected theorem dist_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (h : X ≃ᵢ Y)
    (x y : X) : dist (h x) (h y) = dist x y :=
  h.isometry.dist_eq x y

protected theorem nnDist_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (h : X ≃ᵢ Y)
    (x y : X) : nnDist (h x) (h y) = nnDist x y :=
  h.isometry.nnDist_eq x y

@[deprecated (since := "2026-11-07")] protected alias nndist_eq := IsometryEquiv.nnDist_eq

@[ext]
theorem ext ⦃h₁ h₂ : X ≃ᵢ Y⦄ (H : ∀ x, h₁ x = h₂ x) : h₁ = h₂ :=
  DFunLike.ext _ _ H

/-- Alternative constructor for isometric bijections,
taking as input an isometry, and a right inverse. -/
def mk' {X : Type u} {Y : Type v} [TopologicalSpace X] [WeakEMetricSpace X]
    [TopologicalSpace Y] [WeakPseudoEMetricSpace Y] (f : X → Y) (g : Y → X)
    (hfg : ∀ x, f (g x) = x) (hf : Isometry f) : X ≃ᵢ Y where
  toFun := f
  invFun := g
  left_inv _ := hf.injective <| hfg _
  right_inv := hfg
  isometry_toFun := hf

/-- The identity isometry of a space. -/
protected def refl (X : Type*) [EDist X] : X ≃ᵢ X :=
  { Equiv.refl X with isometry_toFun := isometry_id }

/-- The composition of two isometric isomorphisms, as an isometric isomorphism. -/
protected def trans (h₁ : X ≃ᵢ Y) (h₂ : Y ≃ᵢ Z) : X ≃ᵢ Z :=
  { Equiv.trans h₁.toEquiv h₂.toEquiv with
    isometry_toFun := h₂.isometry_toFun.comp h₁.isometry_toFun }

@[simp]
theorem trans_apply (h₁ : X ≃ᵢ Y) (h₂ : Y ≃ᵢ Z) (x : X) : h₁.trans h₂ x = h₂ (h₁ x) :=
  rfl

/-- The inverse of an isometric isomorphism, as an isometric isomorphism. -/
protected def symm (h : X ≃ᵢ Y) : Y ≃ᵢ X where
  isometry_toFun := h.isometry.right_inv h.right_inv
  toEquiv := h.toEquiv.symm

/-- See {library_note}`custom simps projection`. We need to specify this projection explicitly
  in this case, because it is a composition of multiple projections. -/
def Simps.apply (h : X ≃ᵢ Y) : X → Y := h

/-- See {library_note}`custom simps projection` -/
def Simps.symm_apply (h : X ≃ᵢ Y) : Y → X :=
  h.symm

initialize_simps_projections IsometryEquiv (toFun → apply, invFun → symm_apply)

@[simp]
theorem coe_symm_toEquiv (h : X ≃ᵢ Y) : ⇑h.toEquiv.symm = h.symm := rfl

@[simp]
theorem symm_symm (h : X ≃ᵢ Y) : h.symm.symm = h := rfl

theorem symm_bijective : Bijective (IsometryEquiv.symm : (X ≃ᵢ Y) → Y ≃ᵢ X) :=
  Function.bijective_iff_has_inverse.mpr ⟨_, symm_symm, symm_symm⟩

@[simp]
theorem apply_symm_apply (h : X ≃ᵢ Y) (y : Y) : h (h.symm y) = y :=
  h.toEquiv.apply_symm_apply y

@[simp]
theorem symm_apply_apply (h : X ≃ᵢ Y) (x : X) : h.symm (h x) = x :=
  h.toEquiv.symm_apply_apply x

theorem symm_apply_eq (h : X ≃ᵢ Y) {x : X} {y : Y} : h.symm y = x ↔ y = h x :=
  h.toEquiv.symm_apply_eq

theorem eq_symm_apply (h : X ≃ᵢ Y) {x : X} {y : Y} : x = h.symm y ↔ h x = y :=
  h.toEquiv.eq_symm_apply

theorem symm_comp_self (h : X ≃ᵢ Y) : (h.symm : Y → X) ∘ h = id := funext h.left_inv

theorem self_comp_symm (h : X ≃ᵢ Y) : (h : X → Y) ∘ h.symm = id := funext h.right_inv

theorem range_eq_univ (h : X ≃ᵢ Y) : range h = univ := by simp

theorem image_symm (h : X ≃ᵢ Y) : image h.symm = preimage h :=
  image_eq_preimage_of_inverse h.symm.toEquiv.left_inv h.symm.toEquiv.right_inv

theorem preimage_symm (h : X ≃ᵢ Y) : preimage h.symm = image h :=
  (image_eq_preimage_of_inverse h.toEquiv.left_inv h.toEquiv.right_inv).symm

@[simp]
theorem symm_trans_apply (h₁ : X ≃ᵢ Y) (h₂ : Y ≃ᵢ Z) (z : Z) :
    (h₁.trans h₂).symm z = h₁.symm (h₂.symm z) :=
  rfl

@[simp]
theorem preimage_eball (h : X ≃ᵢ Y) (y : Y) (r : ℝ≥0∞) :
    h ⁻¹' Metric.eball y r = Metric.eball (h.symm y) r := by
  rw [← h.isometry.preimage_eball (h.symm y) r, h.apply_symm_apply]

@[simp]
theorem preimage_closedEBall (h : X ≃ᵢ Y) (y : Y) (r : ℝ≥0∞) :
    h ⁻¹' Metric.closedEBall y r = Metric.closedEBall (h.symm y) r := by
  rw [← h.isometry.preimage_closedEBall (h.symm y) r, h.apply_symm_apply]

@[simp]
theorem image_eball (h : X ≃ᵢ Y) (x : X) (r : ℝ≥0∞) :
    h '' Metric.eball x r = Metric.eball (h x) r := by
  rw [← h.preimage_symm, h.symm.preimage_eball, symm_symm]

@[simp]
theorem image_closedEBall (h : X ≃ᵢ Y) (x : X) (r : ℝ≥0∞) :
    h '' Metric.closedEBall x r = Metric.closedEBall (h x) r := by
  rw [← h.preimage_symm, h.symm.preimage_closedEBall, symm_symm]

end EDist

section WeakPseudoEMetricSpace

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]

@[simp]
theorem ediam_image (h : X ≃ᵢ Y) (s : Set X) : Metric.ediam (h '' s) = Metric.ediam s :=
  h.isometry.ediam_image s

theorem ediam_univ (h : X ≃ᵢ Y) : Metric.ediam (univ : Set X) = Metric.ediam (univ : Set Y) := by
  rw [← h.range_eq_univ, h.isometry.ediam_range]

@[simp]
theorem ediam_preimage (h : X ≃ᵢ Y) (s : Set Y) : Metric.ediam (h ⁻¹' s) = Metric.ediam s := by
  rw [← image_symm, ediam_image]

end WeakPseudoEMetricSpace

protected theorem continuous [PseudoEMetricSpace X] [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    (h : X ≃ᵢ Y) : Continuous h :=
  h.isometry.continuous

section PseudoEMetricSpace

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The (bundled) homeomorphism associated to an isometric isomorphism. -/
@[simps toEquiv]
protected def toHomeomorph (h : X ≃ᵢ Y) : X ≃ₜ Y where
  continuous_toFun := h.continuous
  continuous_invFun := h.symm.continuous
  toEquiv := h.toEquiv

@[simp]
theorem coe_toHomeomorph (h : X ≃ᵢ Y) : ⇑h.toHomeomorph = h :=
  rfl

@[simp]
theorem coe_toHomeomorph_symm (h : X ≃ᵢ Y) : ⇑h.toHomeomorph.symm = h.symm :=
  rfl

@[simp]
theorem comp_continuousOn_iff {Z} [TopologicalSpace Z] (h : X ≃ᵢ Y) {f : Z → X} {s : Set Z} :
    ContinuousOn (h ∘ f) s ↔ ContinuousOn f s :=
  h.toHomeomorph.comp_continuousOn_iff _ _

@[simp]
theorem comp_continuous_iff {Z} [TopologicalSpace Z] (h : X ≃ᵢ Y) {f : Z → X} :
    Continuous (h ∘ f) ↔ Continuous f :=
  h.toHomeomorph.comp_continuous_iff

@[simp]
theorem comp_continuous_iff' {Z} [TopologicalSpace Z] (h : X ≃ᵢ Y) {f : Y → Z} :
    Continuous (f ∘ h) ↔ Continuous f :=
  h.toHomeomorph.comp_continuous_iff'

theorem completeSpace_iff (e : X ≃ᵢ Y) : CompleteSpace X ↔ CompleteSpace Y := by
  simp only [completeSpace_iff_isComplete_univ, ← e.range_eq_univ, ← image_univ,
    isComplete_image_iff e.isometry.isUniformInducing]

protected theorem completeSpace [CompleteSpace Y] (e : X ≃ᵢ Y) : CompleteSpace X :=
  e.completeSpace_iff.2 ‹_›

end PseudoEMetricSpace

section Group

variable [EDist X]

/-- The group of isometries. -/
instance : Group (X ≃ᵢ X) where
  one := IsometryEquiv.refl _
  mul e₁ e₂ := e₂.trans e₁
  inv := IsometryEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  inv_mul_cancel e := ext e.symm_apply_apply

@[simp] theorem coe_one : ⇑(1 : X ≃ᵢ X) = id := rfl

@[simp] theorem coe_mul (e₁ e₂ : X ≃ᵢ X) : ⇑(e₁ * e₂) = e₁ ∘ e₂ := rfl

theorem mul_apply (e₁ e₂ : X ≃ᵢ X) (x : X) : (e₁ * e₂) x = e₁ (e₂ x) := rfl

@[simp] theorem inv_apply_self (e : X ≃ᵢ X) (x : X) : e⁻¹ (e x) = x := e.symm_apply_apply x

@[simp] theorem apply_inv_self (e : X ≃ᵢ X) (x : X) : e (e⁻¹ x) = x := e.apply_symm_apply x

end Group

/-- The natural isometry `∀ i, Y i ≃ᵢ ∀ j, Y (e.symm j)` obtained from a bijection `ι ≃ ι'` of
fintypes. `Equiv.piCongrLeft'` as an `IsometryEquiv`. -/
@[simps!]
def piCongrLeft' {ι' : Type*} [Fintype ι] [Fintype ι'] {Y : ι → Type*}
    [∀ j, EDist (Y j)] (e : ι ≃ ι') : (∀ i, Y i) ≃ᵢ ∀ j, Y (e.symm j) where
  toEquiv := Equiv.piCongrLeft' _ e
  isometry_toFun x1 x2 := by
    simp_rw [edist_pi_def, Finset.sup_univ_eq_iSup]
    exact (Equiv.iSup_comp (g := fun b ↦ edist (x1 b) (x2 b)) e.symm)

#adaptation_note
/-- `respectTransparency.types true` changes the auto-generated lemmas' signature -/
set_option backward.isDefEq.respectTransparency.types false in
/-- The natural isometry `∀ i, Y (e i) ≃ᵢ ∀ j, Y j` obtained from a bijection `ι ≃ ι'` of fintypes.
`Equiv.piCongrLeft` as an `IsometryEquiv`. -/
@[simps!]
def piCongrLeft {ι' : Type*} [Fintype ι] [Fintype ι'] {Y : ι' → Type*}
    [∀ j, EDist (Y j)] (e : ι ≃ ι') : (∀ i, Y (e i)) ≃ᵢ ∀ j, Y j :=
  (piCongrLeft' e.symm).symm

/-- The natural isometry `(X ⊕ Y → Z) ≃ᵢ (X → Z) × (Y → Z)` between the type of maps on a sum of
fintypes `X ⊕ Y` and the pairs of functions on the types `X` and `Y`.
`Equiv.sumArrowEquivProdArrow` as an `IsometryEquiv`. -/
@[simps!]
def sumArrowIsometryEquivProdArrow [Fintype X] [Fintype Y] [PseudoEMetricSpace Z] :
    (X ⊕ Y → Z) ≃ᵢ (X → Z) × (Y → Z) where
  toEquiv := Equiv.sumArrowEquivProdArrow _ _ _
  isometry_toFun _ _ := by simp [Prod.edist_eq, edist_pi_def, Finset.sup_univ_eq_iSup, iSup_sum]

@[simp]
theorem sumArrowIsometryEquivProdArrow_toHomeomorph {α β : Type*} [Fintype α] [Fintype β]
    [PseudoEMetricSpace Z] :
    sumArrowIsometryEquivProdArrow.toHomeomorph
    = Homeomorph.sumArrowHomeomorphProdArrow (ι := α) (ι' := β) (X := Z) :=
  rfl

theorem _root_.Fin.edist_append_eq_max_edist [EDist X] (m n : ℕ) {x x2 : Fin m → X}
    {y y2 : Fin n → X} :
    edist (Fin.append x y) (Fin.append x2 y2) = max (edist x x2) (edist y y2) := by
  simp [edist_pi_def, Finset.sup_univ_eq_iSup, ← Equiv.iSup_comp (e := finSumFinEquiv),
    iSup_sum]

section Fin

variable [PseudoEMetricSpace X]

/-- The natural `IsometryEquiv` between `(Fin m → X) × (Fin n → X)` and `Fin (m + n) → X`.
`Fin.appendEquiv` as an `IsometryEquiv`. -/
@[simps!]
def _root_.Fin.appendIsometry (m n : ℕ) : (Fin m → X) × (Fin n → X) ≃ᵢ (Fin (m + n) → X) where
  toEquiv := Fin.appendEquiv _ _
  isometry_toFun _ _ := by simp_rw [Fin.appendEquiv, Fin.edist_append_eq_max_edist, Prod.edist_eq]

@[simp]
theorem _root_.Fin.appendIsometry_toHomeomorph (m n : ℕ) :
    (Fin.appendIsometry m n).toHomeomorph = Fin.appendHomeomorph (X := X) m n :=
  rfl

#adaptation_note
/-- `respectTransparency.types true` changes the auto-generated lemmas' signature -/
set_option backward.isDefEq.respectTransparency.types false in
/-- The natural `IsometryEquiv` `(Fin m → ℝ) × (Fin l → ℝ) ≃ᵢ (Fin n → ℝ)` when `m + l = n`. -/
@[simps!]
def _root_.Fin.appendIsometryOfEq {n m l : ℕ} (hmln : m + l = n) :
    (Fin m → X) × (Fin l → X) ≃ᵢ (Fin n → X) :=
  (Fin.appendIsometry m l).trans (IsometryEquiv.piCongrLeft (Y := fun _ ↦ X) (finCongr hmln))

end Fin

variable (ι X) in
/-- `Equiv.funUnique` as an `IsometryEquiv`. -/
@[simps!]
def funUnique [EDist X] [Unique ι] [Fintype ι] : (ι → X) ≃ᵢ X where
  toEquiv := Equiv.funUnique ι X
  isometry_toFun x hx := by simp [edist_pi_def, Finset.univ_unique, Finset.sup_singleton]

/-- `piFinTwoEquiv` as an `IsometryEquiv`. -/
@[simps!]
def piFinTwo (X : Fin 2 → Type*) [∀ i, PseudoEMetricSpace (X i)] : (∀ i, X i) ≃ᵢ X 0 × X 1 where
  toEquiv := piFinTwoEquiv X
  isometry_toFun x hx := by simp [edist_pi_def, Fin.univ_succ, Prod.edist_eq]

section PseudoMetricSpace

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] (h : X ≃ᵢ Y)

@[simp]
theorem diam_image (s : Set X) : Metric.diam (h '' s) = Metric.diam s :=
  h.isometry.diam_image s

@[simp]
theorem diam_preimage (s : Set Y) : Metric.diam (h ⁻¹' s) = Metric.diam s := by
  rw [← image_symm, diam_image]

include h in
theorem diam_univ : Metric.diam (univ : Set X) = Metric.diam (univ : Set Y) :=
  congr($(h.ediam_univ).toReal)

@[simp]
theorem preimage_ball (h : X ≃ᵢ Y) (y : Y) (r : ℝ) :
    h ⁻¹' Metric.ball y r = Metric.ball (h.symm y) r := by
  rw [← h.isometry.preimage_ball (h.symm y) r, h.apply_symm_apply]

@[simp]
theorem preimage_sphere (h : X ≃ᵢ Y) (y : Y) (r : ℝ) :
    h ⁻¹' Metric.sphere y r = Metric.sphere (h.symm y) r := by
  rw [← h.isometry.preimage_sphere (h.symm y) r, h.apply_symm_apply]

@[simp]
theorem preimage_closedBall (h : X ≃ᵢ Y) (y : Y) (r : ℝ) :
    h ⁻¹' Metric.closedBall y r = Metric.closedBall (h.symm y) r := by
  rw [← h.isometry.preimage_closedBall (h.symm y) r, h.apply_symm_apply]

@[simp]
theorem image_ball (h : X ≃ᵢ Y) (x : X) (r : ℝ) : h '' Metric.ball x r = Metric.ball (h x) r := by
  rw [← h.preimage_symm, h.symm.preimage_ball, symm_symm]

@[simp]
theorem image_sphere (h : X ≃ᵢ Y) (x : X) (r : ℝ) :
    h '' Metric.sphere x r = Metric.sphere (h x) r := by
  rw [← h.preimage_symm, h.symm.preimage_sphere, symm_symm]

@[simp]
theorem image_closedBall (h : X ≃ᵢ Y) (x : X) (r : ℝ) :
    h '' Metric.closedBall x r = Metric.closedBall (h x) r := by
  rw [← h.preimage_symm, h.symm.preimage_closedBall, symm_symm]

end PseudoMetricSpace

end IsometryEquiv

/-- An isometry induces an isometric isomorphism between the source space and the
range of the isometry. -/
@[simps! +simpRhs toEquiv apply]
def Isometry.isometryEquivOnRange [TopologicalSpace X] [WeakEMetricSpace X] [TopologicalSpace Y]
    [WeakPseudoEMetricSpace Y] {f : X → Y} (h : Isometry f) : X ≃ᵢ range f where
  isometry_toFun := h
  toEquiv := Equiv.ofInjective f h.injective

open NNReal in
/-- Post-composition by an isometry does not change the Lipschitz-property of a function. -/
lemma Isometry.lipschitzWith_iff [EDist X] [EDist Y] [EDist Z] {f : X → Y} {g : Y → Z} (K : ℝ≥0)
    (h : Isometry g) : LipschitzWith K (g ∘ f) ↔ LipschitzWith K f := by
  simp [LipschitzWith, h.edist_eq]

/-- If `f` is locally Lipschitz on `s` after precomposition with an isometry `g`, then `f` is
locally Lipschitz on `g '' s`. -/
lemma Isometry.locallyLipschitzOn_image {X Y Z : Type*} [EMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {g : X → Y} {h : Y → Z} {s : Set X} (hg : Isometry g)
    (hL : LocallyLipschitzOn s (h ∘ g)) : LocallyLipschitzOn (g '' s) h := by
  rintro - ⟨x, hx, rfl⟩
  obtain ⟨K, t, ht, hK⟩ := hL hx
  refine ⟨K, g '' t, ?_, ?_⟩
  · rw [← hg.isEmbedding.map_nhdsWithin_eq]
    exact Filter.image_mem_map ht
  · rintro - ⟨a, ha, rfl⟩ - ⟨b, hb, rfl⟩
    simpa [hg.edist_eq] using hK ha hb

namespace IsometryClass

variable [EDist X] [EDist Y] [EquivLike F X Y] [IsometryClass F X Y]

/-- Turn an element of a type `F` satisfying `EquivLike F X Y` and `IsometryClass F X Y` into
an actual `IsometryEquiv`. This is declared as the default coercion from `F` to `X ≃ᵢ Y`. -/
@[coe]
def toIsometryEquiv (f : F) : X ≃ᵢ Y :=
  { (f : X ≃ Y) with
    isometry_toFun := IsometryClass.isometry f }

@[simp]
theorem coe_coe (f : F) : ⇑(toIsometryEquiv f) = ⇑f := rfl

instance : CoeOut F (X ≃ᵢ Y) :=
  ⟨toIsometryEquiv⟩

theorem toIsometryEquiv_injective : Function.Injective ((↑) : F → X ≃ᵢ Y) :=
  fun _ _ e ↦ DFunLike.ext _ _ fun a ↦ congr($e a)

end IsometryClass
