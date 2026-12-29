/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Bundle
public import Mathlib.Geometry.Manifold.ChartTarget
public import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# `C^n` manifolds (possibly with boundary or corners)

A `C^n` manifold is a manifold modelled on a normed vector space, or a subset like a
half-space (to get manifolds with boundaries) for which the changes of coordinates are `C^n` maps.
We define a model with corners as a map `I : H → E` embedding nicely the topological space `H` in
the vector space `E` (or more precisely as a structure containing all the relevant properties).
Given such a model with corners `I` on `(E, H)`, each chart of a charted space `M` over `H` gives an
extended chart with values in `E`, and we say that `M` is a `C^n` manifold if the transition maps
between the preferred extended charts are `C^n` (for any regularity `n : ℕ∞ω`).
This is equivalent to saying that the transition maps between the charts belong to the groupoid of
local homeomorphisms of `H` which are `C^n` when read in `E`, so we can use the general machinery of
charted spaces.

Some texts assume manifolds to be Hausdorff and second countable. We (in mathlib) assume neither,
but add these assumptions later as needed. (Quite a few results still do not require them.)

## Main definitions

* `ModelWithCorners 𝕜 E H` :
  a structure containing information on the way a space `H` embeds in a
  model vector space E over the field `𝕜`. This is all that is needed to
  define a `C^n` manifold with model space `H`, and model vector space `E`.
* `modelWithCornersSelf 𝕜 E` :
  trivial model with corners structure on the space `E` embedded in itself by the identity.
* `contDiffGroupoid n I` :
  when `I` is a model with corners on `(𝕜, E, H)`, this is the groupoid of partial homeos of `H`
  which are of class `C^n` over the normed field `𝕜`, when read in `E`.
* `IsManifold I n M` :
  a type class saying that the charted space `M`, modelled on the space `H`, has `C^n` changes of
  coordinates with respect to the model with corners `I` on `(𝕜, E, H)`. It is equivalent to
  `HasGroupoid M (contDiffGroupoid n I)`, see `isManifold_iff_hasGroupoid`.
* `VectChartedSpace I M` :
  a type class saying that the targets of the preferred extended charts are sets that are allowed as
  targets of charts on a manifold with corners, see `IsChartTarget`. It is a part of `IsManifold`.
* `extChartAt I x`:
  the preferred chart at `x`, extended to a `PartialEquiv` with values in `E`. Most of the API is in
  the file `Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean`.

We define a few constructions of smooth manifolds:

* every empty type is a smooth manifold
* `IsManifold.of_discreteTopology`: a discrete space is a smooth manifold
  (over the trivial model with corners on the trivial space)
* the product of two smooth manifolds
* the disjoint union of two manifolds (over the same charted space)

As specific examples of models with corners, we define (in `Geometry.Manifold.Instances.Real`)

* `modelWithCornersSelf n :
  ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace n)` for the model space used to
  define `n`-dimensional real manifolds without boundary
  (with notation `𝓡 n` in the scope `Manifold`)
* `modelWithCornersEuclideanHalfSpace n :
  ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n)` for the model space
  used to define `n`-dimensional real manifolds with boundary (with notation `𝓡∂ n` in the locale
  `Manifold`)
* `modelWithCornersEuclideanQuadrant n :
  ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanQuadrant n)` for the model space used
  to define `n`-dimensional real manifolds with corners

With these definitions at hand, to invoke an `n`-dimensional `C^∞` real manifold without boundary,
one could use

  `variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
   [IsManifold (𝓡 n) ∞ M]`.

However, this is not the recommended way: a theorem proved using this assumption would not apply
for instance to the tangent space of such a manifold, which is modelled on
`(EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin n))`
and not on `EuclideanSpace ℝ (Fin (2 * n))`!
In the same way, it would not apply to product manifolds, modelled on
`(EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin m))`.
The right invocation does not focus on one specific construction, but on all constructions sharing
the right properties, like

  `variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]`

Here, `I.Boundaryless` is a typeclass property ensuring that there is no boundary (this is for
instance the case for `modelWithCornersSelf`, or products of these). Note that one could consider
as a natural assumption to only use the trivial model with corners `modelWithCornersSelf ℝ E`,
but again in product manifolds the natural model with corners will not be this one but the product
one (and they are not defeq as `(fun p : E × F ↦ (p.1, p.2))` is not defeq to the identity).
So, it is important to use the above incantation to maximize the applicability of theorems.

Even better, if the result should apply in a parallel way to smooth manifolds and to analytic
manifolds, the last typeclass should be replaced with `[IsManifold I n M]`
for `n : ℕ∞ω`.

We also define `TangentSpace I (x : M)` as a type synonym of `E`, and `TangentBundle I M` as a
type synonym for `Π (x : M), TangentSpace I x` (in the form of an
abbrev of `Bundle.TotalSpace E (TangentSpace I : M → Type _)`). Apart from basic typeclasses on
`TangentSpace I x`, nothing is proved about them in this file, but it is useful to have them
available as definitions early on to get a clean import structure below. The smooth bundle structure
is defined in `VectorBundle.Tangent`, while the definition is used to talk about manifold
derivatives in `MFDeriv.Basic`, and neither file needs import the other.

## Implementation notes

We want to talk about manifolds modelled on a vector space, but also on manifolds with
boundary, modelled on a half space (or even manifolds with corners). For the latter examples,
we still want to define smooth functions, tangent bundles, and so on. As smooth functions are
well defined on vector spaces or subsets of these, one could take for model space a subtype of a
vector space. With the drawback that the whole vector space itself (which is the most basic
example) is not directly a subtype of itself: the inclusion of `univ : Set E` in `Set E` would
show up in the definition, instead of `id`.

A good abstraction covering both cases is to have a vector
space `E` (with basic example the Euclidean space), a model space `H` (with basic example the upper
half space), and an embedding of `H` into `E` (which can be the identity for `H = E`, or
`Subtype.val` for manifolds with corners). We say that the pair `(E, H)` with their embedding is a
model with corners, and we encompass all the relevant properties (in particular the fact that the
image of `H` in `E` should have unique differentials) in the definition of `ModelWithCorners`.

I have considered using the model with corners `I` as a typeclass argument, possibly `outParam`, to
get lighter notations later on, but it did not turn out right, as on `E × F` there are two natural
model with corners, the trivial (identity) one, and the product one, and they are not defeq and one
needs to indicate to Lean which one we want to use.
This means that when talking on objects on manifolds one will most often need to specify the model
with corners one is using. For instance, the tangent bundle will be `TangentBundle I M` and the
derivative will be `mfderiv I I' f`, instead of the more natural notations `TangentBundle 𝕜 M` and
`mfderiv 𝕜 f` (the field has to be explicit anyway, as some manifolds could be considered both as
real and complex manifolds).
-/

@[expose] public section

open Topology

noncomputable section

universe u v w u' v' w'

namespace PartialEquiv

/- This lemma is here in this file, because in `PartialEquiv.basic` it would
have required to import some topology, and it did not look right. -/
@[fun_prop]
lemma Continuous.invFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : PartialEquiv X Y) (he : Continuous e.symm) : Continuous e.invFun := he

end PartialEquiv

open Set Filter Function PartialEquiv

open scoped Manifold Topology ContDiff

/-! ### Models with corners. -/

open scoped Classical in
/-- A structure containing information on the way a space `H` embeds in a
model vector space `E` over the field `𝕜`. This is all that is needed to
define a `C^n` manifold with model space `H`, and model vector space `E`.

We require that, when the field is `ℝ` or `ℂ`, the range is `ℝ`-convex, as this is what is needed
to do calculus and covers the standard examples of manifolds with boundary. Over other fields,
we require that the range is `univ`, as there is no relevant notion of manifold with boundary there.
-/
@[ext]
structure ModelWithCorners (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (H : Type*) [TopologicalSpace H] extends
    PartialEquiv H E where
  source_eq : source = univ
  /-- To check this condition when the space already has a real normed space structure,
  use `Convex.convex_isRCLikeNormedField` which eliminates the `letI`s below, or the constructor
  `ModelWithCorners.ofConvexRange` -/
  convex_range' :
    if h : IsRCLikeNormedField 𝕜 then
      letI := h.rclike 𝕜
      letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
      Convex ℝ (range toPartialEquiv)
    else range toPartialEquiv = univ
  nonempty_interior' : (interior (range toPartialEquiv)).Nonempty
  continuous_toFun : Continuous toFun := by fun_prop
  continuous_invFun : Continuous invFun := by fun_prop

lemma ModelWithCorners.range_eq_target {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) :
    range I.toPartialEquiv = I.target := by
  rw [← I.image_source_eq_target, I.source_eq, image_univ.symm]

/-- If a model with corners has full range, the `convex_range'` condition is satisfied. -/
def ModelWithCorners.ofTargetUniv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (φ : PartialEquiv H E) (hsource : φ.source = univ) (htarget : φ.target = univ)
    (hcont : Continuous φ) (hcont_inv : Continuous φ.symm) : ModelWithCorners 𝕜 E H where
  toPartialEquiv := φ
  source_eq := hsource
  convex_range' := by
    have : range φ = φ.target := by rw [← φ.image_source_eq_target, hsource, image_univ.symm]
    simp only [this, htarget, dite_true_right]
    intro h
    let := h.rclike 𝕜
    let := NormedSpace.restrictScalars ℝ 𝕜 E
    exact convex_univ
  nonempty_interior' := by
    have : range φ = φ.target := by rw [← φ.image_source_eq_target, hsource, image_univ.symm]
    simp [this, htarget]

attribute [simp, mfld_simps] ModelWithCorners.source_eq

/-- A vector space is a model with corners, denoted as `𝓘(𝕜, E)` within the `Manifold` namespace. -/
def modelWithCornersSelf (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : ModelWithCorners 𝕜 E E :=
  ModelWithCorners.ofTargetUniv 𝕜 (PartialEquiv.refl E) rfl rfl continuous_id continuous_id

@[inherit_doc] scoped[Manifold] notation "𝓘(" 𝕜 ", " E ")" => modelWithCornersSelf 𝕜 E

/-- A normed field is a model with corners. -/
scoped[Manifold] notation "𝓘(" 𝕜 ")" => modelWithCornersSelf 𝕜 𝕜

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)

namespace ModelWithCorners

/-- Coercion of a model with corners to a function. We don't use `e.toFun` because it is actually
`e.toPartialEquiv.toFun`, so `simp` will apply lemmas about `toPartialEquiv`. While we may want to
switch to this behavior later, doing it mid-port will break a lot of proofs. -/
@[coe] def toFun' (e : ModelWithCorners 𝕜 E H) : H → E := e.toFun

instance : CoeFun (ModelWithCorners 𝕜 E H) fun _ => H → E := ⟨toFun'⟩

/-- The inverse to a model with corners, only registered as a `PartialEquiv`. -/
protected def symm : PartialEquiv E H :=
  I.toPartialEquiv.symm

/-- See {library_note}`custom simps projection`. We need to specify this projection explicitly
in this case, because it is a composition of multiple projections. -/
def Simps.apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) : H → E :=
  I

/-- See {library_note}`custom simps projection` -/
def Simps.symm_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) : E → H :=
  I.symm

initialize_simps_projections ModelWithCorners (toFun → apply, invFun → symm_apply)

-- Register a few lemmas to make sure that `simp` puts expressions in normal form
@[simp, mfld_simps]
theorem toPartialEquiv_coe : (I.toPartialEquiv : H → E) = I :=
  rfl

@[simp, mfld_simps]
theorem mk_coe (e : PartialEquiv H E) (a b c d d') :
    ((ModelWithCorners.mk e a b c d d' : ModelWithCorners 𝕜 E H) : H → E) = (e : H → E) :=
  rfl

@[simp, mfld_simps]
theorem toPartialEquiv_coe_symm : (I.toPartialEquiv.symm : E → H) = I.symm :=
  rfl

@[simp, mfld_simps]
theorem mk_symm (e : PartialEquiv H E) (a b c d d') :
    (ModelWithCorners.mk e a b c d d' : ModelWithCorners 𝕜 E H).symm = e.symm :=
  rfl

@[fun_prop]
protected theorem continuous : Continuous I :=
  I.continuous_toFun

protected theorem continuousAt {x} : ContinuousAt I x :=
  I.continuous.continuousAt

protected theorem continuousWithinAt {s x} : ContinuousWithinAt I s x :=
  I.continuousAt.continuousWithinAt

@[fun_prop]
theorem continuous_symm : Continuous I.symm :=
  I.continuous_invFun

theorem continuousAt_symm {x} : ContinuousAt I.symm x :=
  I.continuous_symm.continuousAt

theorem continuousWithinAt_symm {s x} : ContinuousWithinAt I.symm s x :=
  I.continuous_symm.continuousWithinAt

theorem continuousOn_symm {s} : ContinuousOn I.symm s :=
  I.continuous_symm.continuousOn

@[simp, mfld_simps]
theorem target_eq : I.target = range (I : H → E) := by
  rw [← image_univ, ← I.source_eq]
  exact I.image_source_eq_target.symm

theorem nonempty_interior : (interior (range I)).Nonempty :=
  I.nonempty_interior'

theorem range_eq_univ_of_not_isRCLikeNormedField (h : ¬ IsRCLikeNormedField 𝕜) :
    range I = univ := by
  simpa [h] using I.convex_range'

/-- Construct a model with corners over `ℝ` from a continuous partial equiv with convex range. -/
def ofConvexRange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (φ : PartialEquiv H E) (hsource : φ.source = univ) (htarget : Convex ℝ φ.target)
    (hcont : Continuous φ) (hcont_inv : Continuous φ.symm) (hint : (interior φ.target).Nonempty) :
    ModelWithCorners ℝ E H where
  toPartialEquiv := φ
  source_eq := hsource
  convex_range' := by
    have : range φ = φ.target := by rw [← φ.image_source_eq_target, hsource, image_univ.symm]
    simp only [instIsRCLikeNormedField, ↓reduceDIte, this]
    exact htarget.convex_isRCLikeNormedField
  nonempty_interior' := by
    have : range φ = φ.target := by rw [← φ.image_source_eq_target, hsource, image_univ.symm]
    simp [this, hint]

theorem convex_range [NormedSpace ℝ E] : Convex ℝ (range I) := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let : RCLike 𝕜 := h.rclike
    have W := I.convex_range'
    simp only [h, ↓reduceDIte, toPartialEquiv_coe] at W
    simp only [Convex, StarConvex] at W ⊢
    intro u hu v hv a b ha hb hab
    convert W hu hv ha hb hab using 2
    · rw [← @algebraMap_smul (R := ℝ) (A := 𝕜)]
      rfl
    · rw [← @algebraMap_smul (R := ℝ) (A := 𝕜)]
      rfl
  · simp [range_eq_univ_of_not_isRCLikeNormedField I h, convex_univ]

protected theorem uniqueDiffOn : UniqueDiffOn 𝕜 (range I) := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let := h.rclike 𝕜
    let := NormedSpace.restrictScalars ℝ 𝕜 E
    apply uniqueDiffOn_convex_of_isRCLikeNormedField _ I.nonempty_interior
    simpa [h] using I.convex_range
  · simp [range_eq_univ_of_not_isRCLikeNormedField I h, uniqueDiffOn_univ]

theorem range_subset_closure_interior : range I ⊆ closure (interior (range I)) := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let := h.rclike 𝕜
    let := NormedSpace.restrictScalars ℝ 𝕜 E
    rw [Convex.closure_interior_eq_closure_of_nonempty_interior (𝕜 := ℝ)]
    · apply subset_closure
    · apply I.convex_range
    · apply I.nonempty_interior
  · simp [range_eq_univ_of_not_isRCLikeNormedField I h]

@[simp, mfld_simps]
protected theorem left_inv (x : H) : I.symm (I x) = x := by refine I.left_inv' ?_; simp

protected theorem leftInverse : LeftInverse I.symm I :=
  I.left_inv

theorem injective : Injective I :=
  I.leftInverse.injective

@[simp, mfld_simps]
theorem symm_comp_self : I.symm ∘ I = id :=
  I.leftInverse.comp_eq_id

protected theorem rightInvOn : RightInvOn I.symm I (range I) :=
  I.leftInverse.rightInvOn_range

@[simp, mfld_simps]
protected theorem right_inv {x : E} (hx : x ∈ range I) : I (I.symm x) = x :=
  I.rightInvOn hx

theorem preimage_image (s : Set H) : I ⁻¹' I '' s = s :=
  I.injective.preimage_image s

protected theorem image_eq (s : Set H) : I '' s = I.symm ⁻¹' s ∩ range I := by
  refine (I.toPartialEquiv.image_eq_target_inter_inv_preimage ?_).trans ?_
  · rw [I.source_eq]; exact subset_univ _
  · rw [inter_comm, I.target_eq, I.toPartialEquiv_coe_symm]

theorem isClosedEmbedding : IsClosedEmbedding I :=
  I.leftInverse.isClosedEmbedding I.continuous_symm I.continuous

theorem isClosed_range : IsClosed (range I) :=
  I.isClosedEmbedding.isClosed_range

/-- The range of a model with corners satisfies `IsModelRange`.
See `isModelRange_iff_exists_range_eq` for the converse. -/
theorem isModelRange_range : IsModelRange 𝕜 (range I) where
  isClosed := I.isClosed_range
  nonempty_interior := I.nonempty_interior
  convex' := I.convex_range'

/-- The image of an open set under a model with corners can be the target of a chart. -/
theorem isChartTarget_image {s : Set H} (hs : IsOpen s) : IsChartTarget 𝕜 (I '' s) := by
  rw [I.image_eq, inter_comm]
  exact I.isModelRange_range.isChartTarget_inter (hs.preimage I.continuous_symm)

/-- A relatively open subset of the range of a model with corners can be the target of a chart.
This is a version of `ModelWithCorners.isChartTarget_image` in the form used for targets of extended
charts. -/
theorem isChartTarget_preimage_inter_range {s : Set H} (hs : IsOpen s) :
    IsChartTarget 𝕜 (I.symm ⁻¹' s ∩ range I) :=
  I.image_eq s ▸ I.isChartTarget_image hs

theorem range_eq_closure_interior : range I = closure (interior (range I)) :=
  Subset.antisymm I.range_subset_closure_interior I.isClosed_range.closure_interior_subset

theorem map_nhds_eq (x : H) : map I (𝓝 x) = 𝓝[range I] I x :=
  I.isClosedEmbedding.isEmbedding.map_nhds_eq x

theorem map_nhdsWithin_eq (s : Set H) (x : H) : map I (𝓝[s] x) = 𝓝[I '' s] I x :=
  I.isClosedEmbedding.isEmbedding.map_nhdsWithin_eq s x

theorem image_mem_nhdsWithin {x : H} {s : Set H} (hs : s ∈ 𝓝 x) : I '' s ∈ 𝓝[range I] I x :=
  I.map_nhds_eq x ▸ image_mem_map hs

theorem symm_map_nhdsWithin_image {x : H} {s : Set H} : map I.symm (𝓝[I '' s] I x) = 𝓝[s] x := by
  rw [← I.map_nhdsWithin_eq, map_map, I.symm_comp_self, map_id]

theorem symm_map_nhdsWithin_range (x : H) : map I.symm (𝓝[range I] I x) = 𝓝 x := by
  rw [← I.map_nhds_eq, map_map, I.symm_comp_self, map_id]

theorem uniqueDiffOn_preimage {s : Set H} (hs : IsOpen s) :
    UniqueDiffOn 𝕜 (I.symm ⁻¹' s ∩ range I) := by
  rw [inter_comm]
  exact I.uniqueDiffOn.inter (hs.preimage I.continuous_invFun)

theorem uniqueDiffOn_preimage_source {X : Type*} [TopologicalSpace X]
    {e : OpenPartialHomeomorph H X} : UniqueDiffOn 𝕜 (I.symm ⁻¹' e.source ∩ range I) :=
  I.uniqueDiffOn_preimage e.open_source

theorem uniqueDiffWithinAt_image {x : H} : UniqueDiffWithinAt 𝕜 (range I) (I x) :=
  I.uniqueDiffOn _ (mem_range_self _)

theorem symm_continuousWithinAt_comp_right_iff {X} [TopologicalSpace X] {f : H → X} {s : Set H}
    {x : H} :
    ContinuousWithinAt (f ∘ I.symm) (I.symm ⁻¹' s ∩ range I) (I x) ↔ ContinuousWithinAt f s x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.comp I.continuousWithinAt (mapsTo_preimage _ _)
    simp_rw [preimage_inter, preimage_preimage, I.left_inv, preimage_id', preimage_range,
      inter_univ] at this
    rwa [Function.comp_assoc, I.symm_comp_self] at this
  · rw [← I.left_inv x] at h; exact h.comp I.continuousWithinAt_symm inter_subset_left

protected theorem locallyCompactSpace [LocallyCompactSpace E] (I : ModelWithCorners 𝕜 E H) :
    LocallyCompactSpace H := by
  have : ∀ x : H, (𝓝 x).HasBasis (fun s => s ∈ 𝓝 (I x) ∧ IsCompact s)
      fun s => I.symm '' (s ∩ range I) := fun x ↦ by
    rw [← I.symm_map_nhdsWithin_range]
    exact ((compact_basis_nhds (I x)).inf_principal _).map _
  refine .of_hasBasis this ?_
  rintro x s ⟨-, hsc⟩
  exact (hsc.inter_right I.isClosed_range).image I.continuous_symm

open TopologicalSpace

protected theorem secondCountableTopology [SecondCountableTopology E] (I : ModelWithCorners 𝕜 E H) :
    SecondCountableTopology H :=
  I.isClosedEmbedding.isEmbedding.secondCountableTopology

include I in
/-- Every manifold is a Fréchet space (T1 space) -- regardless of whether it is
Hausdorff. -/
protected theorem t1Space (M : Type*) [TopologicalSpace M] [ChartedSpace H M] : T1Space M := by
  have : T2Space H := I.isClosedEmbedding.toIsEmbedding.t2Space
  exact ChartedSpace.t1Space H M

end ModelWithCorners

/-- The predicate `IsModelRange` describes precisely the ranges of models with corners. -/
theorem isModelRange_iff_exists_range_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {C : Set E} :
    IsModelRange 𝕜 C ↔ ∃ I : ModelWithCorners 𝕜 E C, range I = C := by
  refine ⟨fun hC ↦ ?_, fun ⟨I, hI⟩ ↦ hI ▸ I.isModelRange_range⟩
  obtain ⟨r, hr, hrC, hr_eq⟩ := hC.exists_continuous_retraction
  refine ⟨{
    toFun := (↑)
    invFun x := ⟨r x, hrC x⟩
    source := univ
    target := C
    map_source' x _ := x.property
    map_target' _ _ := mem_univ _
    left_inv' x _ := Subtype.ext (hr_eq x x.property)
    right_inv' x hx := hr_eq x hx
    source_eq := rfl
    convex_range' := ?_
    nonempty_interior' := ?_
    continuous_toFun := continuous_subtypeVal
    continuous_invFun := hr.subtype_mk _ }, Subtype.range_coe⟩
  · simpa using hC.convex'
  · simpa using hC.nonempty_interior

section

variable (𝕜 E)

/-- In the trivial model with corners, the associated `PartialEquiv` is the identity. -/
@[simp, mfld_simps]
theorem modelWithCornersSelf_partialEquiv : 𝓘(𝕜, E).toPartialEquiv = PartialEquiv.refl E :=
  rfl

@[simp, mfld_simps]
theorem modelWithCornersSelf_coe : (𝓘(𝕜, E) : E → E) = id :=
  rfl

@[simp, mfld_simps]
theorem modelWithCornersSelf_coe_symm : (𝓘(𝕜, E).symm : E → E) = id :=
  rfl

end

end

section ModelWithCornersProd

/-- Given two model_with_corners `I` on `(E, H)` and `I'` on `(E', H')`, we define the model with
corners `I.prod I'` on `(E × E', ModelProd H H')`. This appears in particular for the manifold
structure on the tangent bundle to a manifold modelled on `(E, H)`: it will be modelled on
`(E × E, H × E)`. See {library_note}`Manifold type tags` for explanation about `ModelProd H H'`
vs `H × H'`. -/
@[simps -isSimp]
def ModelWithCorners.prod {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type w} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {E' : Type v'} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type w'} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H') :
    ModelWithCorners 𝕜 (E × E') (ModelProd H H') :=
  { I.toPartialEquiv.prod I'.toPartialEquiv with
    toFun := fun x => (I x.1, I' x.2)
    invFun := fun x => (I.symm x.1, I'.symm x.2)
    source := { x | x.1 ∈ I.source ∧ x.2 ∈ I'.source }
    source_eq := by simp [mfld_simps]
    convex_range' := by
      have : range (fun (x : ModelProd H H') ↦ (I x.1, I' x.2)) = range (Prod.map I I') := rfl
      rw [this, Set.range_prodMap]
      split_ifs with h
      · let := h.rclike
        let := NormedSpace.restrictScalars ℝ 𝕜 E; let := NormedSpace.restrictScalars ℝ 𝕜 E'
        exact I.convex_range.prod I'.convex_range
      · simp [range_eq_univ_of_not_isRCLikeNormedField, h]
    nonempty_interior' := by
      have : range (fun (x : ModelProd H H') ↦ (I x.1, I' x.2)) = range (Prod.map I I') := rfl
      simp [this, interior_prod_eq, nonempty_interior]
    continuous_toFun := I.continuous_toFun.prodMap I'.continuous_toFun
    continuous_invFun := I.continuous_invFun.prodMap I'.continuous_invFun }

/-- Given a finite family of `ModelWithCorners` `I i` on `(E i, H i)`, we define the model with
corners `pi I` on `(Π i, E i, ModelPi H)`. See {library_note}`Manifold type tags` for explanation
about `ModelPi H`. -/
def ModelWithCorners.pi {𝕜 : Type u} [NontriviallyNormedField 𝕜] {ι : Type v} [Fintype ι]
    {E : ι → Type w} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {H : ι → Type u'}
    [∀ i, TopologicalSpace (H i)] (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i)) :
    ModelWithCorners 𝕜 (∀ i, E i) (ModelPi H) where
  toPartialEquiv := PartialEquiv.pi fun i => (I i).toPartialEquiv
  source_eq := by simp [mfld_simps]
  convex_range' := by
    rw [PartialEquiv.pi_apply, Set.range_piMap]
    split_ifs with h
    · let := h.rclike
      let := fun i ↦ NormedSpace.restrictScalars ℝ 𝕜 (E i)
      exact convex_pi fun i _hi ↦ (I i).convex_range
    · simp [range_eq_univ_of_not_isRCLikeNormedField, h]
  nonempty_interior' := by
    rw [PartialEquiv.pi_apply, Set.range_piMap]
    simp [interior_pi_set finite_univ, univ_pi_nonempty_iff, nonempty_interior]
  continuous_toFun := continuous_pi fun i => (I i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (I i).continuous_symm.comp (continuous_apply i)

/-- Special case of product model with corners, which is trivial on the second factor. This shows up
as the model to tangent bundles. -/
abbrev ModelWithCorners.tangent {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type w} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) : ModelWithCorners 𝕜 (E × E) (ModelProd H E) :=
  I.prod 𝓘(𝕜, E)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H'] {G : Type*}
  [TopologicalSpace G] {I : ModelWithCorners 𝕜 E H}
  {J : ModelWithCorners 𝕜 F G}

@[simp, mfld_simps]
theorem modelWithCorners_prod_toPartialEquiv :
    (I.prod J).toPartialEquiv = I.toPartialEquiv.prod J.toPartialEquiv :=
  rfl

@[simp, mfld_simps]
theorem modelWithCorners_prod_coe (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H') :
    (I.prod I' : _ × _ → _ × _) = Prod.map I I' :=
  rfl

@[simp, mfld_simps]
theorem modelWithCorners_prod_coe_symm (I : ModelWithCorners 𝕜 E H)
    (I' : ModelWithCorners 𝕜 E' H') :
    ((I.prod I').symm : _ × _ → _ × _) = Prod.map I.symm I'.symm :=
  rfl

/-- This lemma should be erased, or at least burn in hell, as it uses bad defeq: the left model
with corners is for `E times F`, the right one for `ModelProd E F`, and there's a good reason
we are distinguishing them. -/
theorem modelWithCornersSelf_prod : 𝓘(𝕜, E × F) = 𝓘(𝕜, E).prod 𝓘(𝕜, F) := by ext1 <;> simp

theorem ModelWithCorners.range_prod : range (I.prod J) = range I ×ˢ range J := by
  simp_rw [← ModelWithCorners.target_eq]; rfl

end ModelWithCornersProd

section Boundaryless

/-- Property ensuring that the model with corners `I` defines manifolds without boundary. This
differs from the more general `BoundarylessManifold`, which requires every point on the manifold
to be an interior point. -/
class ModelWithCorners.Boundaryless {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) : Prop where
  range_eq_univ : range I = univ

theorem ModelWithCorners.range_eq_univ {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] :
    range I = univ := ModelWithCorners.Boundaryless.range_eq_univ

/-- If `I` is a `ModelWithCorners.Boundaryless` model, then it is a homeomorphism. -/
@[simps +simpRhs]
def ModelWithCorners.toHomeomorph {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] : H ≃ₜ E where
  __ := I
  left_inv := I.left_inv
  right_inv _ := I.right_inv <| I.range_eq_univ.symm ▸ mem_univ _

/-- The trivial model with corners has no boundary -/
instance modelWithCornersSelf_boundaryless (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : (modelWithCornersSelf 𝕜 E).Boundaryless :=
  ⟨by simp⟩

/-- If two model with corners are boundaryless, their product also is -/
instance ModelWithCorners.range_eq_univ_prod {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type w} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] {E' : Type v'} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type w'} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
    [I'.Boundaryless] : (I.prod I').Boundaryless := by
  constructor
  dsimp
  rw [Set.range_prodMap, ModelWithCorners.Boundaryless.range_eq_univ,
    ModelWithCorners.Boundaryless.range_eq_univ, univ_prod_univ]

end Boundaryless

section contDiffGroupoid

/-! ### `C^n` functions on models with corners -/

variable {m n : ℕ∞ω} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]

variable (n I) in
/-- Given a model with corners `(E, H)`, we define the pregroupoid of `C^n` transformations of `H`
as the maps that are `C^n` when read in `E` through `I`. -/
def contDiffPregroupoid : Pregroupoid H where
  property f s := ContDiffOn 𝕜 n (I ∘ f ∘ I.symm) (I.symm ⁻¹' s ∩ range I)
  comp {f g u v} hf hg _ _ _ := by
    have : I ∘ (g ∘ f) ∘ I.symm = (I ∘ g ∘ I.symm) ∘ I ∘ f ∘ I.symm := by ext x; simp
    simp only [this]
    refine hg.comp (hf.mono fun x ⟨hx1, hx2⟩ ↦ ⟨hx1.1, hx2⟩) ?_
    rintro x ⟨hx1, _⟩
    simp only [mfld_simps] at hx1 ⊢
    exact hx1.2
  id_mem := by
    apply ContDiffOn.congr contDiff_id.contDiffOn
    rintro x ⟨_, hx2⟩
    rcases mem_range.1 hx2 with ⟨y, hy⟩
    rw [← hy]
    simp [mfld_simps]
  locality {f u} _ H := by
    apply contDiffOn_of_locally_contDiffOn
    rintro y ⟨hy1, hy2⟩
    rcases mem_range.1 hy2 with ⟨x, hx⟩
    rw [← hx] at hy1 ⊢
    simp only [mfld_simps] at hy1 ⊢
    rcases H x hy1 with ⟨v, v_open, xv, hv⟩
    have : I.symm ⁻¹' (u ∩ v) ∩ range I = I.symm ⁻¹' u ∩ range I ∩ I.symm ⁻¹' v := by
      rw [preimage_inter, inter_assoc, inter_assoc]
      congr 1
      rw [inter_comm]
    rw [this] at hv
    exact ⟨I.symm ⁻¹' v, v_open.preimage I.continuous_symm, by simpa, hv⟩
  congr {f g u} _ fg hf := by
    apply hf.congr
    rintro y ⟨hy1, hy2⟩
    rcases mem_range.1 hy2 with ⟨x, hx⟩
    rw [← hx] at hy1 ⊢
    simp only [mfld_simps] at hy1 ⊢
    rw [fg _ hy1]

variable (n I) in
/-- Given a model with corners `(E, H)`, we define the groupoid of invertible `C^n` transformations
of `H` as the invertible maps that are `C^n` when read in `E` through `I`. -/
def contDiffGroupoid : StructureGroupoid H :=
  Pregroupoid.groupoid (contDiffPregroupoid n I)

/-- Inclusion of the groupoid of `C^n` local diffeos in the groupoid of `C^m` local diffeos when
`m ≤ n` -/
theorem contDiffGroupoid_le (h : m ≤ n) : contDiffGroupoid n I ≤ contDiffGroupoid m I := by
  rw [contDiffGroupoid, contDiffGroupoid]
  apply groupoid_of_pregroupoid_le
  intro f s hfs
  exact ContDiffOn.of_le hfs h

/-- The groupoid of `0`-times continuously differentiable maps is just the groupoid of all
open partial homeomorphisms -/
theorem contDiffGroupoid_zero_eq : contDiffGroupoid 0 I = continuousGroupoid H := by
  apply le_antisymm le_top
  intro u _
  -- we have to check that every open partial homeomorphism belongs to `contDiffGroupoid 0 I`,
  -- by unfolding its definition
  change u ∈ contDiffGroupoid 0 I
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  simp only [contDiffOn_zero]
  constructor
  · refine I.continuous.comp_continuousOn (u.continuousOn.comp I.continuousOn_symm ?_)
    exact (mapsTo_preimage _ _).mono_left inter_subset_left
  · refine I.continuous.comp_continuousOn (u.symm.continuousOn.comp I.continuousOn_symm ?_)
    exact (mapsTo_preimage _ _).mono_left inter_subset_left

-- FIXME: does this generalise to other groupoids? The argument is not specific
-- to C^n functions, but uses something about the groupoid's property that is not easy to abstract.
/-- Any change of coordinates with empty source belongs to `contDiffGroupoid`. -/
lemma ContDiffGroupoid.mem_of_source_eq_empty (f : OpenPartialHomeomorph H H)
    (hf : f.source = ∅) : f ∈ contDiffGroupoid n I := by
  constructor
  · intro x ⟨hx, _⟩
    rw [mem_preimage] at hx
    simp_all only [mem_empty_iff_false]
  · intro x ⟨hx, _⟩
    have : f.target = ∅ := by simp [← f.image_source_eq_target, hf]
    simp_all

include I in
/-- Any change of coordinates with empty source belongs to `continuousGroupoid`. -/
lemma ContinuousGroupoid.mem_of_source_eq_empty (f : OpenPartialHomeomorph H H)
    (hf : f.source = ∅) : f ∈ continuousGroupoid H := by
  rw [← contDiffGroupoid_zero_eq (I := I)]
  exact ContDiffGroupoid.mem_of_source_eq_empty f hf

/-- An identity open partial homeomorphism belongs to the `C^n` groupoid. -/
theorem ofSet_mem_contDiffGroupoid {s : Set H} (hs : IsOpen s) :
    OpenPartialHomeomorph.ofSet s hs ∈ contDiffGroupoid n I := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  suffices h : ContDiffOn 𝕜 n (I ∘ I.symm) (I.symm ⁻¹' s ∩ range I) by
    simp [h, contDiffPregroupoid]
  have : ContDiffOn 𝕜 n id (univ : Set E) := contDiff_id.contDiffOn
  exact this.congr_mono (fun x hx => I.right_inv hx.2) (subset_univ _)

/-- The composition of an open partial homeomorphism from `H` to `M` and its inverse belongs to
the `C^n` groupoid. -/
theorem symm_trans_mem_contDiffGroupoid (e : OpenPartialHomeomorph M H) :
    e.symm.trans e ∈ contDiffGroupoid n I :=
  haveI : e.symm.trans e ≈ OpenPartialHomeomorph.ofSet e.target e.open_target :=
    OpenPartialHomeomorph.symm_trans_self _
  StructureGroupoid.mem_of_eqOnSource _ (ofSet_mem_contDiffGroupoid e.open_target) this

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']

/-- The product of two `C^n` open partial homeomorphisms is `C^n`. -/
theorem contDiffGroupoid_prod {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
    {e : OpenPartialHomeomorph H H} {e' : OpenPartialHomeomorph H' H'}
    (he : e ∈ contDiffGroupoid n I) (he' : e' ∈ contDiffGroupoid n I') :
    e.prod e' ∈ contDiffGroupoid n (I.prod I') := by
  obtain ⟨he, he_symm⟩ := he
  obtain ⟨he', he'_symm⟩ := he'
  constructor <;> simp only [OpenPartialHomeomorph.prod_toPartialHomeomorph,
    contDiffPregroupoid]
  · have h3 := ContDiffOn.prodMap he he'
    rw [← I.image_eq, ← I'.image_eq, prod_image_image_eq] at h3
    rw [← (I.prod I').image_eq]
    exact h3
  · have h3 := ContDiffOn.prodMap he_symm he'_symm
    rw [← I.image_eq, ← I'.image_eq, prod_image_image_eq] at h3
    rw [← (I.prod I').image_eq]
    exact h3

/-- The `C^n` groupoid is closed under restriction. -/
instance : ClosedUnderRestriction (contDiffGroupoid n I) :=
  (closedUnderRestriction_iff_id_le _).mpr
    (by
      rw [StructureGroupoid.le_iff]
      rintro e ⟨s, hs, hes⟩
      apply (contDiffGroupoid n I).mem_of_eqOnSource' _ _ _ hes
      exact ofSet_mem_contDiffGroupoid hs)

end contDiffGroupoid

section ExtendedCharts

/-! ### Extended charts

We define extended charts here, because we need them in the definition of `IsManifold`.
Most of the API is in the file `Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean`. -/

variable {n : ℕ∞ω} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]

namespace OpenPartialHomeomorph

variable (f : OpenPartialHomeomorph M H)

variable (I) in
/-- Given a chart `f` on a manifold with corners, `f.extend I` is the extended chart to the model
vector space. -/
@[simp, mfld_simps]
def extend : PartialEquiv M E :=
  f.toPartialEquiv ≫ I.toPartialEquiv

theorem extend_coe : ⇑(f.extend I) = I ∘ f :=
  rfl

theorem extend_coe_symm : ⇑(f.extend I).symm = f.symm ∘ I.symm :=
  rfl

theorem extend_source : (f.extend I).source = f.source := by
  rw [extend, PartialEquiv.trans_source, I.source_eq, preimage_univ, inter_univ]

theorem extend_target : (f.extend I).target = I.symm ⁻¹' f.target ∩ range I := by
  simp_rw [extend, PartialEquiv.trans_target, I.target_eq, I.toPartialEquiv_coe_symm, inter_comm]

/-- The target of an extended chart satisfies `IsChartTarget`. -/
theorem isChartTarget_extend_target : IsChartTarget 𝕜 (f.extend I).target := by
  rw [extend_target]
  exact I.isChartTarget_preimage_inter_range f.open_target

lemma extend_prod {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M']
    (f' : OpenPartialHomeomorph M' H') :
    (f.prod f').extend (I.prod I') = (f.extend I).prod (f'.extend I') := by
  simp only [mfld_simps]
  rw [PartialEquiv.prod_trans]

end OpenPartialHomeomorph

namespace ModelWithCorners

/-- The change of charts from `e` to `e'` in the model vector space `E`. -/
abbrev extendCoordChange (e e' : OpenPartialHomeomorph M H) : PartialEquiv E E :=
  (e.extend I).symm ≫ e'.extend I

variable {e e' : OpenPartialHomeomorph M H}

lemma extendCoordChange_symm : (I.extendCoordChange e e').symm = I.extendCoordChange e' e := by
  rfl

lemma extendCoordChange_source :
    (I.extendCoordChange e e').source = I '' (e.symm ≫ₕ e').source := by
  simp_rw [extendCoordChange, PartialEquiv.trans_source, I.image_eq, e'.extend_source,
    PartialEquiv.symm_source, e.extend_target, inter_right_comm _ (range I)]
  simp [Set.preimage_comp]

end ModelWithCorners

/-- A transition map belongs to `contDiffGroupoid n I` iff the corresponding change of extended
charts is `C^n` in both directions. -/
theorem symm_trans_mem_contDiffGroupoid_iff {e e' : OpenPartialHomeomorph M H} :
    e.symm ≫ₕ e' ∈ contDiffGroupoid n I ↔
      ContDiffOn 𝕜 n (I.extendCoordChange e e') (I.extendCoordChange e e').source ∧
      ContDiffOn 𝕜 n (I.extendCoordChange e' e) (I.extendCoordChange e' e).source := by
  rw [I.extendCoordChange_source, I.extendCoordChange_source, I.image_eq, I.image_eq]
  rfl

variable (I) in
/-- The preferred extended chart on a manifold with corners around a point `x`, from a neighborhood
of `x` to the model vector space. -/
@[simp, mfld_simps]
def extChartAt [ChartedSpace H M] (x : M) : PartialEquiv M E :=
  (chartAt H x).extend I

theorem extChartAt_prod {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H M]
    [ChartedSpace H' M'] (x : M × M') :
    extChartAt (I.prod I') x = (extChartAt I x.1).prod (extChartAt I' x.2) :=
  OpenPartialHomeomorph.extend_prod _ _

end ExtendedCharts

section IsManifold

/-! ### `C^n` manifolds (possibly with boundary or corners) -/

/-- Typeclass saying that the targets of the preferred extended charts of `M` can be targets of
charts on a manifold with boundary or corners, see `IsChartTarget`. In particular, they are sets of
unique differentiability, so derivatives of functions on `M` are well defined.

This class doesn't depend on a smoothness exponent. `IsManifold I n M` extends it.
A lemma that needs only the condition on targets should assume `VectChartedSpace I M`.

At the moment, any charted space satisfies this condition, see `instVectChartedSpace`. -/
class VectChartedSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : Prop where
  /-- The targets of the preferred extended charts can be targets of charts on a manifold
  with boundary or corners, see `IsChartTarget`. -/
  isChartTarget_extChartAt_target (x : M) : IsChartTarget 𝕜 (extChartAt I x).target

/-- The charts of a charted space have open targets in `H`, so the targets of the extended charts
satisfy `IsChartTarget` for any model with corners.

The priority is lower than the default, so that Lean uses instances for specific spaces first. -/
instance (priority := 500) instVectChartedSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] :
    VectChartedSpace I M where
  isChartTarget_extChartAt_target x := (chartAt H x).isChartTarget_extend_target

namespace VectChartedSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

instance prod {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [VectChartedSpace I M] [VectChartedSpace I' M'] :
    VectChartedSpace (I.prod I') (M × M') where
  isChartTarget_extChartAt_target x := by
    rw [extChartAt_prod, PartialEquiv.prod_target]
    exact (isChartTarget_extChartAt_target x.1).prod (isChartTarget_extChartAt_target x.2)

instance disjointUnion {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [VectChartedSpace I M] [VectChartedSpace I M'] : VectChartedSpace I (M ⊕ M') where
  isChartTarget_extChartAt_target
    | .inl x => by
      simpa [extChartAt, ChartedSpace.sum_chartAt_inl] using
        isChartTarget_extChartAt_target (I := I) x
    | .inr x => by
      simpa [extChartAt, ChartedSpace.sum_chartAt_inr] using
        isChartTarget_extChartAt_target (I := I) x

end VectChartedSpace

/-- Typeclass defining manifolds with respect to a model with corners, over a
field `𝕜`. This definition includes the model with corners `I` (which might allow boundary, corners,
or not, so this class covers both manifolds with boundary and manifolds without boundary), and
a smoothness parameter `n : ℕ∞ω` (where `n = 0` means topological manifold, `n = ∞` means
smooth manifold and `n = ω` means analytic manifold).

This is equivalent to `HasGroupoid M (contDiffGroupoid n I)`, see `isManifold_iff_hasGroupoid`. -/
class IsManifold {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : Prop extends VectChartedSpace I M where
  /-- The transition maps between the preferred extended charts are `C^n`.
  See also `contDiffOn_ext_coord_change`. -/
  contDiffOn_extChartAt_comp_symm (x y : M) :
    ContDiffOn 𝕜 n (extChartAt I y ∘ (extChartAt I x).symm)
      ((extChartAt I x).symm ≫ extChartAt I y).source

-- Avoid search for `IsManifold I ?n M` with unknown `?n`, unless other instances fail.
attribute [instance 100] IsManifold.toVectChartedSpace

/-- A charted space is a `C^n` manifold iff the changes of coordinates between its preferred charts
belong to `contDiffGroupoid n I`. This is true for manifolds with boundary and corners too. -/
theorem isManifold_iff_hasGroupoid {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] :
    IsManifold I n M ↔ HasGroupoid M (contDiffGroupoid n I) where
  mp h := ⟨fun x y ↦ symm_trans_mem_contDiffGroupoid_iff.2
    ⟨h.contDiffOn_extChartAt_comp_symm x y, h.contDiffOn_extChartAt_comp_symm y x⟩⟩
  mpr h :=
    { contDiffOn_extChartAt_comp_symm x y :=
        (symm_trans_mem_contDiffGroupoid_iff.1 (h.chartAt_symm_trans_chartAt_mem x y)).1 }

instance IsManifold.toHasGroupoid {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [h : IsManifold I n M] : HasGroupoid M (contDiffGroupoid n I) :=
  isManifold_iff_hasGroupoid.1 h

/-- Building a `C^n` manifold from a `HasGroupoid` assumption. -/
theorem IsManifold.mk' {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [gr : HasGroupoid M (contDiffGroupoid n I)] : IsManifold I n M :=
  isManifold_iff_hasGroupoid.2 gr

theorem isManifold_of_contDiffOn {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M]
    (h : ∀ x y : M, ContDiffOn 𝕜 n (I ∘ (chartAt H x).symm ≫ₕ chartAt H y ∘ I.symm)
      (I.symm ⁻¹' ((chartAt H x).symm ≫ₕ chartAt H y).source ∩ range I)) :
    IsManifold I n M where
  contDiffOn_extChartAt_comp_symm x y := by
    rw [extChartAt, extChartAt, I.extendCoordChange_source, I.image_eq]
    exact h x y

/-- For any model with corners, the model space is a `C^n` manifold -/
instance instIsManifoldModelSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} : IsManifold I n H :=
  .mk' I n H

end IsManifold

namespace IsManifold

/- We restate in the namespace `IsManifold` some lemmas that hold for general
charted space with a structure groupoid, avoiding the need to specify the groupoid
`contDiffGroupoid n I` explicitly. -/
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

protected theorem of_le {m n : ℕ∞ω} (hmn : m ≤ n)
    [IsManifold I n M] : IsManifold I m M where
  contDiffOn_extChartAt_comp_symm x y := (contDiffOn_extChartAt_comp_symm x y).of_le hmn

/-- A typeclass registering that a smoothness exponent is smaller than `∞`. Used to deduce that
some manifolds are `C^n` when they are `C^∞`. -/
class _root_.ENat.LEInfty (m : ℕ∞ω) where
  out : m ≤ ∞

open ENat

instance (n : ℕ∞) : LEInfty (n : ℕ∞ω) := ⟨mod_cast le_top⟩

instance (n : ℕ) : LEInfty (n : ℕ∞ω) := ⟨mod_cast le_top⟩

instance (n : ℕ) [n.AtLeastTwo] : LEInfty (no_index (OfNat.ofNat n) : ℕ∞ω) :=
  inferInstanceAs (LEInfty (n : ℕ∞ω))

instance : LEInfty (1 : ℕ∞ω) := inferInstanceAs (LEInfty ((1 : ℕ) : ℕ∞ω))

instance : LEInfty (0 : ℕ∞ω) := inferInstanceAs (LEInfty ((0 : ℕ) : ℕ∞ω))

instance {a : ℕ∞ω} [IsManifold I ∞ M] [h : LEInfty a] :
    IsManifold I a M :=
  IsManifold.of_le h.out

instance {a : ℕ∞ω} [IsManifold I ω M] :
    IsManifold I a M :=
  IsManifold.of_le le_top

instance [VectChartedSpace I M] : IsManifold I 0 M where
  contDiffOn_extChartAt_comp_symm x y :=
    (symm_trans_mem_contDiffGroupoid_iff.1 <| by rw [contDiffGroupoid_zero_eq]; trivial).1

instance [IsManifold I 2 M] :
    IsManifold I 1 M :=
  IsManifold.of_le one_le_two

instance [IsManifold I 3 M] : IsManifold I 2 M := IsManifold.of_le (n := 3) (by norm_cast)

variable (I n M) in
/-- The maximal atlas of `M` for the `C^n` manifold with corners structure corresponding to the
model with corners `I`: the set of all charts such that the transition maps
to and from the preferred charts are `C^n` when read in the model vector space.
See also `IsManifold.mem_maximalAtlas_iff`. -/
def maximalAtlas : Set (OpenPartialHomeomorph M H) :=
  { e | ∀ x : M,
    ContDiffOn 𝕜 n (I.extendCoordChange e (chartAt H x))
      (I.extendCoordChange e (chartAt H x)).source ∧
    ContDiffOn 𝕜 n (I.extendCoordChange (chartAt H x) e)
      (I.extendCoordChange (chartAt H x) e).source }

/-- The maximal atlas of a `C^n` manifold is the maximal atlas for the groupoid
`contDiffGroupoid n I`. -/
lemma mem_maximalAtlas_iff {e : OpenPartialHomeomorph M H} :
    e ∈ maximalAtlas I n M ↔ e ∈ (contDiffGroupoid n I).maximalAtlas M :=
  forall_congr' fun x ↦ by
    rw [symm_trans_mem_contDiffGroupoid_iff, symm_trans_mem_contDiffGroupoid_iff,
      and_comm (a := ContDiffOn 𝕜 n (I.extendCoordChange (chartAt H x) e) _), and_self]

theorem refl_mem_maximalAtlas : OpenPartialHomeomorph.refl H ∈ maximalAtlas I n H :=
  mem_maximalAtlas_iff.2 (contDiffGroupoid n I).id_mem_maximalAtlas

theorem chart_mem_maximalAtlas [IsManifold I n M] (x : M) :
    chartAt H x ∈ maximalAtlas I n M :=
  fun y ↦ ⟨contDiffOn_extChartAt_comp_symm x y, contDiffOn_extChartAt_comp_symm y x⟩

@[deprecated IsManifold.chart_mem_maximalAtlas +typeChanged (since := "2026-12-23")]
theorem subset_maximalAtlas [IsManifold I n M] : atlas H M ⊆ maximalAtlas I n M :=
  range_subset_iff.2 chart_mem_maximalAtlas

theorem compatible_of_mem_maximalAtlas {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ maximalAtlas I n M) (he' : e' ∈ maximalAtlas I n M) :
    e.symm.trans e' ∈ contDiffGroupoid n I :=
  StructureGroupoid.compatible_of_mem_maximalAtlas
    (mem_maximalAtlas_iff.1 he) (mem_maximalAtlas_iff.1 he')

lemma maximalAtlas_subset_of_le {m n : ℕ∞ω} (h : m ≤ n) :
    maximalAtlas I n M ⊆ maximalAtlas I m M :=
  fun _ he x ↦ ⟨(he x).1.of_le h, (he x).2.of_le h⟩

/-- The restriction of a chart from the maximal atlas to an open set
belongs to the maximal atlas. -/
theorem restr_mem_maximalAtlas {e : OpenPartialHomeomorph M H} (he : e ∈ maximalAtlas I n M)
    {s : Set M} (hs : IsOpen s) : e.restr s ∈ maximalAtlas I n M :=
  mem_maximalAtlas_iff.2 <|
    _root_.restr_mem_maximalAtlas (contDiffGroupoid n I) (mem_maximalAtlas_iff.1 he) hs

variable (n) in
/-- The empty set is a `C^n` manifold w.r.t. any charted space and model. -/
instance empty [IsEmpty M] : IsManifold I n M := by
  exact isManifold_of_contDiffOn I n M fun x ↦ isEmptyElim x

attribute [local instance] ChartedSpace.ofDiscreteTopology in
variable (n) in
/-- A discrete space `M` is a smooth manifold over the trivial model on a trivial normed space. -/
theorem of_discreteTopology [DiscreteTopology M] [Unique E] :
    IsManifold (modelWithCornersSelf 𝕜 E) n M := by
  apply isManifold_of_contDiffOn _ _ _ (fun _ _ ↦ contDiff_of_subsingleton.contDiffOn)

attribute [local instance] ChartedSpace.ofDiscreteTopology in
example [Unique E] : IsManifold (𝓘(𝕜, E)) n (Fin 2) := of_discreteTopology _

/-- The product of two `C^n` manifolds is naturally a `C^n` manifold. -/
instance prod {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I n M] (M' : Type*) [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' n M'] :
    IsManifold (I.prod I') n (M × M') where
  contDiffOn_extChartAt_comp_symm := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    simp only [extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_trans]
    exact (contDiffOn_extChartAt_comp_symm x1 y1).prodMap (contDiffOn_extChartAt_comp_symm x2 y2)

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

lemma mem_maximalAtlas_prod [IsManifold I n M] [IsManifold I' n M']
    {e : OpenPartialHomeomorph M H} (he : e ∈ maximalAtlas I n M)
    {e' : OpenPartialHomeomorph M' H'} (he' : e' ∈ maximalAtlas I' n M') :
    e.prod e' ∈ maximalAtlas (I.prod I') n (M × M') := by
  rw [mem_maximalAtlas_iff]
  rintro ⟨x, x'⟩
  simp only [prodChartedSpace_chartAt]
  rw [OpenPartialHomeomorph.prod_symm_trans_prod,
    OpenPartialHomeomorph.prod_symm_trans_prod]
  constructor <;>
    apply contDiffGroupoid_prod <;> grind [compatible_of_mem_maximalAtlas, chart_mem_maximalAtlas]

end

section DisjointUnion

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  [hM : IsManifold I n M] [hM' : IsManifold I n M']

/-- The disjoint union of two `C^n` manifolds modelled on `(E, H)`
is a `C^n` manifold modelled on `(E, H)`. -/
instance disjointUnion : IsManifold I n (M ⊕ M') :=
  isManifold_iff_hasGroupoid.2 <| .mk fun x y ↦ by
    obtain (h | h) := isEmpty_or_nonempty H
    · exact ContDiffGroupoid.mem_of_source_eq_empty _ (eq_empty_of_isEmpty _)
    obtain (x | x) := x <;> obtain (y | y) := y <;>
      simp only [ChartedSpace.sum_chartAt_inl, ChartedSpace.sum_chartAt_inr]
    · rw [(chartAt H x).liftOpenEmbedding_symm_trans (chartAt H y) IsOpenEmbedding.inl]
      exact hM.toHasGroupoid.chartAt_symm_trans_chartAt_mem x y
    · apply ContDiffGroupoid.mem_of_source_eq_empty
      ext z
      exact ⟨fun ⟨hz₁, hz₂⟩ ↦ by simp_all, fun hz ↦ hz.elim⟩
    · apply ContDiffGroupoid.mem_of_source_eq_empty
      ext z
      exact ⟨fun ⟨hz₁, hz₂⟩ ↦ by simp_all, fun hz ↦ hz.elim⟩
    · rw [(chartAt H x).liftOpenEmbedding_symm_trans (chartAt H y) IsOpenEmbedding.inr]
      exact hM'.toHasGroupoid.chartAt_symm_trans_chartAt_mem x y

end DisjointUnion

end IsManifold

theorem OpenPartialHomeomorph.isManifold_singleton
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M H) (h : e.source = Set.univ) :
    letI := e.singletonChartedSpace h
    IsManifold I n M :=
  let := e.singletonChartedSpace h
  IsManifold.mk' (gr := e.singleton_hasGroupoid h (contDiffGroupoid n I))

theorem Topology.IsOpenEmbedding.isManifold_singleton {𝕜 E H : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [Nonempty M] {f : M → H} (h : IsOpenEmbedding f) :
    letI := h.singletonChartedSpace
    IsManifold I n M :=
  (h.toOpenPartialHomeomorph f).isManifold_singleton (by simp)

namespace TopologicalSpace.Opens

open TopologicalSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  (s : Opens M)

instance : IsManifold I n s :=
  isManifold_iff_hasGroupoid.2 <| s.instHasGroupoid (contDiffGroupoid n I)

end TopologicalSpace.Opens

section TangentSpace

/- We define the tangent space to `M` modelled on `I : ModelWithCorners 𝕜 E H` as a type synonym
for `E`. This is enough to define linear maps between tangent spaces, for instance derivatives,
but the interesting part is to define a manifold structure on the whole tangent bundle, which
requires that `M` is a `C^n` manifold. The definition is put here to avoid importing
all the smooth bundle structure when defining manifold derivatives. -/

set_option linter.unusedVariables false in
/--
The tangent space at a point of the manifold `M`. It is just `E`. We could use instead
`(tangentBundleCore I M).toFiberBundleCore.fiber x`, but we use `E` to help the kernel.

The definition of `TangentSpace` is not reducible so that type class inference
does not pick wrong instances.
-/
@[nolint unusedArguments, wikidata Q909601]
def TangentSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (_x : M) : Type u := E
deriving
  TopologicalSpace, AddCommGroup, IsTopologicalAddGroup, Module 𝕜,
  ContinuousSMul 𝕜,
  -- the following instance derives from the previous one, but through an instance with priority 100
  -- which takes a long time to be found. We register a shortcut instance instead
  ContinuousConstSMul 𝕜, IsNormableSpace 𝕜

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- Definitional identification between the tangent space of a manifold at a point and the
model space. _Do not use_, unless when setting up foundational properties of the tangent space:
this definition is a technical detail related to our specific implementation of tangent spaces,
but it has no mathematical meaning. The mathematically meaningful version of this definition
is the derivative of the extended chart at `x`, in its `mvfderiv` version. -/
def tangentSpaceCastModel (x : M) : TangentSpace I x ≃L[𝕜] E where
  toFun v := v
  invFun v := v
  map_add' x y := rfl
  map_smul' c x := rfl

/-- Identifying the tangent space at a normed space with the normed space itself.
This canonical identification (which, in mathlib, is implemented using an abuse of definitional
equality) is very prevalent in a number of places: this device allows making it explicit. -/
def NormedSpace.fromTangentSpace (v : E) : TangentSpace 𝓘(𝕜, E) v ≃L[𝕜] E :=
  tangentSpaceCastModel 𝓘(𝕜, E) v

/-- Definitional identification between the tangent space of a manifold at two points. This only
makes sense mathematically when `x = y`. -/
def tangentSpaceCast (x y : M) : TangentSpace I x ≃L[𝕜] TangentSpace I y where
  toFun v := v
  invFun v := v
  map_add' x y := rfl
  map_smul' c x := rfl

instance : Inhabited (TangentSpace I x) := ⟨0⟩

instance : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)

variable (M) in
-- is empty if the base manifold is empty
/-- The tangent bundle to a manifold, as a Sigma type. Defined in terms of
`Bundle.TotalSpace` to be able to put a suitable topology on it. -/
@[wikidata Q746550]
abbrev TangentBundle := Bundle.TotalSpace E (TangentSpace I : M → Type _)

end TangentSpace

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

deriving instance PathConnectedSpace for TangentSpace I x

end Real
