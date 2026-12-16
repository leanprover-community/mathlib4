/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Patrick Massot, Yury Kudryashov
-/
module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.UniformSpace.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Hausdorff properties of uniform spaces. Separation quotient.

Two points of a topological space are called `Inseparable`,
if their neighborhoods filter are equal.
Equivalently, `Inseparable x y` means that any open set that contains `x` must contain `y`
and vice versa.

In a uniform space, points `x` and `y` are inseparable
if and only if `(x, y)` belongs to all entourages,
see `inseparable_iff_ker_uniformity`.

A uniform space is a regular topological space,
hence separation axioms `T0Space`, `T1Space`, `T2Space`, and `T3Space`
are equivalent for uniform spaces,
and Lean typeclass search can automatically convert from one assumption to another.
We say that a uniform space is _separated_, if it satisfies these axioms.
If you need an `Iff` statement (e.g., to rewrite),
then see `R1Space.t0Space_iff_t2Space` and `RegularSpace.t0Space_iff_t3Space`.

In this file we prove several facts
that relate `Inseparable` and `Specializes` to the uniformity filter.
Most of them are simple corollaries of `Filter.HasBasis.inseparable_iff_uniformity`
for different filter bases of `𝓤 X`.

Then we study the Kolmogorov quotient `SeparationQuotient X` of a uniform space.
For a general topological space,
this quotient is defined as the quotient by `Inseparable` equivalence relation.
It is the maximal T₀ quotient of a topological space.

In case of a uniform space, we equip this quotient with a `UniformSpace` structure
that agrees with the quotient topology.
We also prove that the quotient map induces uniformity on the original space.

Finally, we turn `SeparationQuotient` into a functor
(not in terms of `CategoryTheory.Functor` to avoid extra imports)
by defining `SeparationQuotient.lift'` and `SeparationQuotient.map` operations.

## Main definitions

* `SeparationQuotient.instUniformSpace`: uniform space structure on `SeparationQuotient X`,
  where `X` is a uniform space;
* `SeparationQuotient.lift'`: given a map `f : X → Y`
  from a uniform space to a separated uniform space,
  lift it to a map `SeparationQuotient X → Y`;
  if the original map is not uniformly continuous, then returns a constant map.
* `SeparationQuotient.map`: given a map `f : X → Y` between uniform spaces,
  returns a map `SeparationQuotient X → SeparationQuotient Y`.
  If the original map is not uniformly continuous, then returns a constant map.
  Otherwise, `SeparationQuotient.map f (SeparationQuotient.mk x) = SeparationQuotient.mk (f x)`.

## Main results

* `SeparationQuotient.uniformity_eq`: the uniformity filter on `SeparationQuotient X`
  is the push forward of the uniformity filter on `X`.
* `SeparationQuotient.comap_mk_uniformity`: the quotient map `X → SeparationQuotient X`
  induces uniform space structure on the original space.
* `SeparationQuotient.uniformContinuous_lift'`: factoring a uniformly continuous map through the
  separation quotient gives a uniformly continuous map.
* `SeparationQuotient.uniformContinuous_map`: maps induced between separation quotients are
  uniformly continuous.

## Implementation notes

This file used to contain definitions of `separationRel X` and `UniformSpace.SeparationQuotient X`.
These definitions were equal (but not definitionally equal)
to `{x : X × X | Inseparable x.1 x.2}` and `SeparationQuotient X`, respectively,
and were added to the library before their generalizations to topological spaces.

In https://github.com/leanprover-community/mathlib4/pull/10644, we migrated from these definitions
to more general `Inseparable` and `SeparationQuotient`.

## TODO

Definitions `SeparationQuotient.lift'` and `SeparationQuotient.map`
rely on `UniformSpace` structures in the domain and in the codomain.
We should generalize them to topological spaces.
This generalization will drop `UniformContinuous` assumptions in some lemmas,
and add these assumptions in other lemmas,
so it was not done in https://github.com/leanprover-community/mathlib4/pull/10644 to keep it reasonably sized.

## Tags

uniform space, separated space, Hausdorff space, separation quotient
-/

@[expose] public section

open Filter Set Function SetRel

open scoped Topology Uniformity

noncomputable section

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [UniformSpace X] [UniformSpace Y] [UniformSpace Z]

/-!
### Separated uniform spaces
-/

instance (priority := 100) UniformSpace.to_regularSpace : RegularSpace X :=
  .of_hasBasis
    (fun _ ↦ nhds_basis_uniformity uniformity_hasBasis_closed)
    fun a _V hV ↦ isClosed_ball a hV.2

/--
If the uniformity has a linearly ordered basis, then the space is completely normal.
-/
theorem UniformSpace.completelyNormalSpace_of_hasAntitoneBasis {ι : Type*} [LinearOrder ι]
    {B : ι → SetRel X X} (hB : (uniformity X).HasAntitoneBasis B) : CompletelyNormalSpace X where
  completely_normal s t hSt hsT := by
    let S (b : Bool) : Set X := b.casesOn (false := s) (true := t)
    have hx (b : Bool) (x : S b) : ∃ i, Disjoint (((B i).inv.comp (B i)).ball x.val) (S (!b)) := by
      have hST : Disjoint (S b) (closure (S !b)) := b.casesOn (false := hsT) (true := hSt.symm)
      rw [← disjoint_nhdsSet_principal, disjoint_principal_right] at hST
      obtain ⟨U, hUu, hU⟩ := UniformSpace.mem_nhds_iff.1 (nhds_le_nhdsSet x.property hST)
      obtain ⟨(V : SetRel X X), hV, hVs, hVU⟩ := comp_symm_mem_uniformity_sets hUu
      obtain ⟨i, hi⟩ := hB.mem_iff.1 hV
      refine ⟨i, subset_compl_iff_disjoint_right.1 (subset_trans (SetRel.ball_mono ?_ _) hU)⟩
      grw [hi, hi, V.inv_eq_self, hVU]
    choose U hU using hx
    have hUS (b : Bool) : ⋃ x, (B (U b x)).ball x.val ∈ nhdsSet (S b) := by
      rw [mem_nhdsSet_iff_forall]
      intro x hx
      apply mem_of_superset (SetRel.ball_mem_nhds x (hB.mem (U b ⟨x, hx⟩)))
      exact subset_iUnion (fun x => (B (U b x)).ball x.val) ⟨x, hx⟩
    rw [Filter.disjoint_iff]
    refine ⟨_, hUS false, _, hUS true, ?_⟩
    have hdj (b : Bool) (x : S b) (y : S (!b)) (hxy : U b x ≤ U (!b) y) :
        Disjoint ((B (U b x)).ball x.val) ((B (U (!b) y)).ball y.val) := by
      rw [Set.disjoint_iff]
      intro z hz
      have h₁ : (z, x.val) ∈ B (U b x) := hz.1
      have h₂ : (z, y.val) ∈ B (U b x) := hB.antitone hxy hz.2
      exact (hU b x).notMem_of_mem_left (SetRel.prodMk_mem_comp h₂ h₁) y.property
    simp_rw [disjoint_iUnion_left, disjoint_iUnion_right]
    intro x y
    exact (le_total (U false x) (U true y)).elim
      (fun h => hdj false x y h) (fun h => (hdj true y x h).symm)

instance (priority := 100) UniformSpace.completelyNormalSpace_of_isCountablyGenerated_uniformity
    [(uniformity X).IsCountablyGenerated] : CompletelyNormalSpace X :=
  (has_seq_basis X).elim fun _ hB =>
    UniformSpace.completelyNormalSpace_of_hasAntitoneBasis hB.1

theorem Filter.HasBasis.specializes_iff_uniformity {ι : Sort*} {p : ι → Prop} {s : ι → Set (X × X)}
    (h : (𝓤 X).HasBasis p s) {x y : X} : x ⤳ y ↔ ∀ i, p i → (x, y) ∈ s i :=
  (nhds_basis_uniformity h).specializes_iff

theorem Filter.HasBasis.inseparable_iff_uniformity {ι : Sort*} {p : ι → Prop} {s : ι → Set (X × X)}
    (h : (𝓤 X).HasBasis p s) {x y : X} : Inseparable x y ↔ ∀ i, p i → (x, y) ∈ s i :=
  specializes_iff_inseparable.symm.trans h.specializes_iff_uniformity

theorem inseparable_iff_ker_uniformity {x y : X} : Inseparable x y ↔ (x, y) ∈ (𝓤 X).ker :=
  (𝓤 X).basis_sets.inseparable_iff_uniformity

protected theorem Inseparable.nhds_le_uniformity {x y : X} (h : Inseparable x y) :
    𝓝 (x, y) ≤ 𝓤 X := by
  rw [h.prod rfl]
  apply nhds_le_uniformity

theorem inseparable_iff_clusterPt_uniformity {x y : X} :
    Inseparable x y ↔ ClusterPt (x, y) (𝓤 X) := by
  refine ⟨fun h ↦ .of_nhds_le h.nhds_le_uniformity, fun h ↦ ?_⟩
  simp_rw [uniformity_hasBasis_closed.inseparable_iff_uniformity, isClosed_iff_clusterPt]
  exact fun U ⟨hU, hUc⟩ ↦ hUc _ <| h.mono <| le_principal_iff.2 hU

theorem disjoint_nhds_uniformity_iff_not_inseparable {x : α × α} :
    Disjoint (𝓝 x) (𝓤 α) ↔ ¬Inseparable x.1 x.2 := by
  rw [inseparable_iff_clusterPt_uniformity, ClusterPt, not_neBot, disjoint_iff]

@[simp]
theorem disjoint_nhds_uniformity_iff_ne [T0Space α] {x : α × α} :
    Disjoint (𝓝 x) (𝓤 α) ↔ x.1 ≠ x.2 := by
  simp [disjoint_nhds_uniformity_iff_not_inseparable]

theorem disjoint_uniformity_nhds_iff_not_inseparable {x : α × α} :
    Disjoint (𝓤 α) (𝓝 x) ↔ ¬Inseparable x.1 x.2 :=
  disjoint_comm.trans disjoint_nhds_uniformity_iff_not_inseparable

@[simp]
theorem disjoint_uniformity_nhds_iff_ne [T0Space α] {x : α × α} :
    Disjoint (𝓤 α) (𝓝 x) ↔ x.1 ≠ x.2 :=
  disjoint_comm.trans disjoint_nhds_uniformity_iff_ne

theorem t0Space_iff_uniformity :
    T0Space X ↔ ∀ x y, (∀ r ∈ 𝓤 X, (x, y) ∈ r) → x = y := by
  simp only [t0Space_iff_inseparable, inseparable_iff_ker_uniformity, mem_ker]

theorem t0Space_iff_uniformity' :
    T0Space X ↔ Pairwise fun x y ↦ ∃ r ∈ 𝓤 X, (x, y) ∉ r := by
  simp [t0Space_iff_not_inseparable, inseparable_iff_ker_uniformity]

theorem t0Space_iff_ker_uniformity : T0Space X ↔ (𝓤 X).ker = diagonal X := by
  simp_rw [t0Space_iff_uniformity, subset_antisymm_iff, diagonal_subset_iff, subset_def,
    Prod.forall, Filter.mem_ker, mem_diagonal_iff, iff_self_and]
  exact fun _ x s hs ↦ refl_mem_uniformity hs

theorem eq_of_uniformity {X : Type*} [UniformSpace X] [T0Space X] {x y : X}
    (h : ∀ {V}, V ∈ 𝓤 X → (x, y) ∈ V) : x = y :=
  t0Space_iff_uniformity.mp ‹T0Space X› x y @h

theorem eq_of_uniformity_basis {X : Type*} [UniformSpace X] [T0Space X] {ι : Sort*}
    {p : ι → Prop} {s : ι → Set (X × X)} (hs : (𝓤 X).HasBasis p s) {x y : X}
    (h : ∀ {i}, p i → (x, y) ∈ s i) : x = y :=
  (hs.inseparable_iff_uniformity.2 @h).eq

theorem eq_of_forall_symmetric {X : Type*} [UniformSpace X] [T0Space X] {x y : X}
    (h : ∀ {V}, V ∈ 𝓤 X → SetRel.IsSymm V → (x, y) ∈ V) : x = y :=
  eq_of_uniformity_basis UniformSpace.hasBasis_symmetric (by simpa)

theorem eq_of_clusterPt_uniformity [T0Space X] {x y : X} (h : ClusterPt (x, y) (𝓤 X)) : x = y :=
  (inseparable_iff_clusterPt_uniformity.2 h).eq

theorem Filter.Tendsto.inseparable_iff_uniformity {Y} {l : Filter Y} [NeBot l] {f g : Y → X}
    {a b : X} (ha : Tendsto f l (𝓝 a)) (hb : Tendsto g l (𝓝 b)) :
    Inseparable a b ↔ Tendsto (fun x ↦ (f x, g x)) l (𝓤 X) := by
  refine ⟨fun h ↦ (ha.prodMk_nhds hb).mono_right h.nhds_le_uniformity, fun h ↦ ?_⟩
  rw [inseparable_iff_clusterPt_uniformity]
  exact (ClusterPt.of_le_nhds (ha.prodMk_nhds hb)).mono h

theorem isClosed_of_spaced_out [T0Space X] {V₀ : Set (X × X)} (V₀_in : V₀ ∈ 𝓤 X) {s : Set X}
    (hs : s.Pairwise fun x y => (x, y) ∉ V₀) : IsClosed s := by
  rcases comp_symm_mem_uniformity_sets V₀_in with ⟨V₁, V₁_in, V₁_symm, h_comp⟩
  apply isClosed_of_closure_subset
  intro x hx
  rw [UniformSpace.mem_closure_iff_ball] at hx
  rcases hx V₁_in with ⟨y, hy, hy'⟩
  suffices x = y by rwa [this]
  apply eq_of_forall_symmetric
  intro V V_in _
  rcases hx (inter_mem V₁_in V_in) with ⟨z, hz, hz'⟩
  obtain ⟨hz₁, hz₂⟩ : (z, x) ∈ V₁ ∧ (z, x) ∈ V := hz
  obtain rfl : z = y := by
    by_contra hzy
    exact hs hz' hy' hzy (h_comp <| SetRel.prodMk_mem_comp hz₁ (SetRel.symm V₁ hy))
  exact SetRel.symm V hz₂

theorem isClosed_range_of_spaced_out {ι} [T0Space X] {V₀ : Set (X × X)} (V₀_in : V₀ ∈ 𝓤 X)
    {f : ι → X} (hf : Pairwise fun x y => (f x, f y) ∉ V₀) : IsClosed (range f) :=
  isClosed_of_spaced_out V₀_in <| by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact hf (ne_of_apply_ne f h)

/-- Consider two functions `f g : X → α` from a topological space to a uniform space.
Suppose that `f` and `g` are continuous on a compact set `s`.
If `f x` isn't inseparable from `g x` for all `x ∈ s`,
then there is an entourage in `α` that separates them for all `x`.

This is a version with a basis of entourages in the codomain.
 -/
theorem ContinuousOn.exists_mem_uniformity_basis_of_forall_not_inseparable
    {X : Type*} [TopologicalSpace X]
    {ι : Sort*} {p : ι → Prop} {U : ι → Set (α × α)} {f g : X → α} {s : Set X}
    (hU : (𝓤 α).HasBasis p U) (hs : IsCompact s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hne : ∀ x ∈ s, ¬Inseparable (f x) (g x)) :
    ∃ i, p i ∧ ∀ x ∈ s, (f x, g x) ∉ U i := by
  set K := (fun x ↦ (f x, g x)) '' s
  have hKc : IsCompact K := hs.image_of_continuousOn (hf.prodMk hg)
  have : Disjoint (𝓤 α) (𝓝ˢ K) := by
    simpa [hKc.disjoint_nhdsSet_right, K, disjoint_uniformity_nhds_iff_not_inseparable]
  rcases hU.disjoint_iff_left.mp this with ⟨i, hpi, hi⟩
  refine ⟨i, hpi, ?_⟩
  simpa [K, subset_def] using subset_of_mem_nhdsSet hi

/-- Consider two functions `f g : X → α` from a topological space to a uniform space.
Suppose that `f` and `g` are continuous on a compact set `s`.
If `f x` isn't inseparable from `g x` for all `x ∈ s`,
then there is an entourage in `α` that separates them for all `x`.
-/
theorem ContinuousOn.exists_mem_uniformity_of_forall_not_inseparable
    {X : Type*} [TopologicalSpace X] {f g : X → α} {s : Set X} (hs : IsCompact s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hne : ∀ x ∈ s, ¬Inseparable (f x) (g x)) :
    ∃ U ∈ 𝓤 α, ∀ x ∈ s, (f x, g x) ∉ U :=
  hf.exists_mem_uniformity_basis_of_forall_not_inseparable (𝓤 α).basis_sets hs hg hne

/-- Consider two functions `f g : X → α` from a topological space to a separated uniform space.
Suppose that `f` and `g` are continuous on a compact set `s`.
If `f x ≠ g x` for all `x ∈ s`, then there is an entourage in `α` that separates them for all `x`.

This is a version with a basis of entourages in the codomain.
-/
theorem ContinuousOn.exists_mem_uniformity_basis_of_forall_ne [T0Space α]
    {X : Type*} [TopologicalSpace X]
    {ι : Sort*} {p : ι → Prop} {U : ι → Set (α × α)} {f g : X → α} {s : Set X}
    (hU : (𝓤 α).HasBasis p U) (hs : IsCompact s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hne : ∀ x ∈ s, f x ≠ g x) :
    ∃ i, p i ∧ ∀ x ∈ s, (f x, g x) ∉ U i :=
  hf.exists_mem_uniformity_basis_of_forall_not_inseparable hU hs hg <| by simpa

/-- Consider two functions `f g : X → α` from a topological space to a separated uniform space.
Suppose that `f` and `g` are continuous on a compact set `s`.
If `f x ≠ g x` for all `x ∈ s`, then there is an entourage in `α` that separates them for all `x`.
-/
theorem ContinuousOn.exists_mem_uniformity_of_forall_ne [T0Space α]
    {X : Type*} [TopologicalSpace X] {f g : X → α} {s : Set X} (hs : IsCompact s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hne : ∀ x ∈ s, f x ≠ g x) :
    ∃ U ∈ 𝓤 α, ∀ x ∈ s, (f x, g x) ∉ U :=
  hf.exists_mem_uniformity_basis_of_forall_ne (𝓤 α).basis_sets hs hg hne

/-- Consider two continuous functions `f g : X → α`
from a compact topological space to a uniform space.
If `f x` isn't inseparable from `g x` for all `x`,
then there is an entourage in `α` that separates them for all `x`.

This is a version with a basis of entourages in the codomain.
-/
theorem Continuous.exists_mem_uniformity_basis_of_forall_not_inseparable
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ι : Sort*} {p : ι → Prop} {U : ι → Set (α × α)} {f g : X → α}
    (hU : (𝓤 α).HasBasis p U) (hf : Continuous f) (hg : Continuous g)
    (hne : ∀ x, ¬Inseparable (f x) (g x)) :
    ∃ i, p i ∧ ∀ x, (f x, g x) ∉ U i := by
  simpa using hf.continuousOn.exists_mem_uniformity_basis_of_forall_not_inseparable hU
    isCompact_univ hg.continuousOn <| by simpa using hne

/-- Consider two continuous functions `f g : X → α`
from a compact topological space to a uniform space.
If `f x` isn't inseparable from `g x` for all `x`,
then there is an entourage in `α` that separates them for all `x`.
-/
theorem Continuous.exists_mem_uniformity_of_forall_not_inseparable
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {f g : X → α}
    (hf : Continuous f) (hg : Continuous g) (hne : ∀ x, ¬Inseparable (f x) (g x)) :
    ∃ U ∈ 𝓤 α, ∀ x, (f x, g x) ∉ U :=
  hf.exists_mem_uniformity_basis_of_forall_not_inseparable (𝓤 α).basis_sets hg hne

/-- Consider two continuous functions `f g : X → α`
from a compact topological space to a separated uniform space.
If `f x ≠ g x` for all `x`, then there is an entourage in `α` that separates them for all `x`.

This is a version with a basis of entourages in the codomain.
-/
theorem Continuous.exists_mem_uniformity_basis_of_forall_ne [T0Space α]
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ι : Sort*} {p : ι → Prop} {U : ι → Set (α × α)} {f g : X → α}
    (hU : (𝓤 α).HasBasis p U)
    (hf : Continuous f) (hg : Continuous g) (hne : ∀ x, f x ≠ g x) :
    ∃ i, p i ∧ ∀ x, (f x, g x) ∉ U i :=
  hf.exists_mem_uniformity_basis_of_forall_not_inseparable hU hg <| by simpa

/-- Consider two continuous functions `f g : X → α`
from a topological space to a separated uniform space.
If `f x ≠ g x` for all `x`, then there is an entourage in `α` that separates them for all `x`.
-/
theorem Continuous.exists_mem_uniformity_of_forall_ne [T0Space α]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {f g : X → α}
    (hf : Continuous f) (hg : Continuous g) (hne : ∀ x, f x ≠ g x) :
    ∃ U ∈ 𝓤 α, ∀ x, (f x, g x) ∉ U :=
  hf.exists_mem_uniformity_basis_of_forall_ne (𝓤 α).basis_sets hg hne

/-!
### Separation quotient
-/

namespace SeparationQuotient

theorem comap_map_mk_uniformity : comap (Prod.map mk mk) (map (Prod.map mk mk) (𝓤 X)) = 𝓤 X := by
  refine le_antisymm ?_ le_comap_map
  refine ((((𝓤 X).basis_sets.map _).comap _).le_basis_iff uniformity_hasBasis_open).2 fun U hU ↦ ?_
  refine ⟨U, hU.1, fun (x₁, x₂) ⟨(y₁, y₂), hyU, hxy⟩ ↦ ?_⟩
  simp only [Prod.map, Prod.ext_iff, mk_eq_mk] at hxy
  exact ((hxy.1.prod hxy.2).mem_open_iff hU.2).1 hyU

instance instUniformSpace : UniformSpace (SeparationQuotient X) where
  uniformity := map (Prod.map mk mk) (𝓤 X)
  symm := tendsto_map' <| tendsto_map.comp tendsto_swap_uniformity
  comp := fun t ht ↦ by
    rcases comp_open_symm_mem_uniformity_sets ht with ⟨U, hU, hUo, -, hUt⟩
    refine mem_of_superset (mem_lift' <| image_mem_map hU) ?_
    simp only [subset_def, Prod.forall, SetRel.mem_comp, Set.mem_image, Prod.ext_iff]
    rintro _ _ ⟨_, ⟨⟨x, y⟩, hxyU, rfl, rfl⟩, ⟨⟨y', z⟩, hyzU, hy, rfl⟩⟩
    have : y' ⤳ y := (mk_eq_mk.1 hy).specializes
    exact @hUt (x, z) ⟨y', this.mem_open (hUo.preimage (Continuous.prodMk_right x)) hxyU, hyzU⟩
  nhds_eq_comap_uniformity := surjective_mk.forall.2 fun x ↦ comap_injective surjective_mk <| by
    conv_lhs => rw [comap_mk_nhds_mk, nhds_eq_comap_uniformity, ← comap_map_mk_uniformity]
    simp only [Filter.comap_comap, Function.comp_def, Prod.map_apply]

theorem uniformity_eq : 𝓤 (SeparationQuotient X) = (𝓤 X).map (Prod.map mk mk) := rfl

@[fun_prop]
theorem uniformContinuous_mk : UniformContinuous (mk : X → SeparationQuotient X) :=
  le_rfl

theorem uniformContinuous_dom {f : SeparationQuotient X → Y} :
    UniformContinuous f ↔ UniformContinuous (f ∘ mk) :=
  .rfl

theorem uniformContinuous_dom₂ {f : SeparationQuotient X × SeparationQuotient Y → Z} :
    UniformContinuous f ↔ UniformContinuous fun p : X × Y ↦ f (mk p.1, mk p.2) := by
  simp only [UniformContinuous, uniformity_prod_eq_prod, uniformity_eq, prod_map_map_eq,
    tendsto_map'_iff]
  rfl

theorem uniformContinuous_lift {f : X → Y} (h : ∀ a b, Inseparable a b → f a = f b) :
    UniformContinuous (lift f h) ↔ UniformContinuous f :=
  .rfl

theorem uniformContinuous_uncurry_lift₂ {f : X → Y → Z}
    (h : ∀ a c b d, Inseparable a b → Inseparable c d → f a c = f b d) :
    UniformContinuous (uncurry <| lift₂ f h) ↔ UniformContinuous (uncurry f) :=
  uniformContinuous_dom₂

theorem comap_mk_uniformity : (𝓤 (SeparationQuotient X)).comap (Prod.map mk mk) = 𝓤 X :=
  comap_map_mk_uniformity

open scoped Classical in
/--
Factoring functions to a separated space through the separation quotient.

TODO: unify with `SeparationQuotient.lift`.
-/
def lift' [T0Space Y] (f : X → Y) : SeparationQuotient X → Y :=
  if hc : UniformContinuous f then lift f fun _ _ h => (h.map hc.continuous).eq
  else fun x => f (Nonempty.some ⟨x.out⟩)

theorem lift'_mk [T0Space Y] {f : X → Y} (h : UniformContinuous f) (a : X) :
    lift' f (mk a) = f a := by rw [lift', dite_eq_left h, lift_mk]

@[fun_prop]
theorem uniformContinuous_lift' [T0Space Y] (f : X → Y) : UniformContinuous (lift' f) := by
  by_cases hf : UniformContinuous f
  · rwa [lift', dite_eq_left hf, uniformContinuous_lift]
  · rw [lift', dite_eq_right hf]
    exact uniformContinuous_of_const fun a _ => rfl

/-- The separation quotient functor acting on functions. -/
def map (f : X → Y) : SeparationQuotient X → SeparationQuotient Y := lift' (mk ∘ f)

theorem map_mk {f : X → Y} (h : UniformContinuous f) (a : X) : map f (mk a) = mk (f a) := by
  rw [map, lift'_mk (uniformContinuous_mk.comp h)]; rfl

@[fun_prop]
theorem uniformContinuous_map (f : X → Y) : UniformContinuous (map f) :=
  uniformContinuous_lift' _

theorem map_unique {f : X → Y} (hf : UniformContinuous f)
    {g : SeparationQuotient X → SeparationQuotient Y} (comm : mk ∘ f = g ∘ mk) : map f = g := by
  ext ⟨a⟩
  calc
    map f ⟦a⟧ = ⟦f a⟧ := map_mk hf a
    _ = g ⟦a⟧ := congr($comm a)

@[simp]
theorem map_id : map (@id X) = id := map_unique uniformContinuous_id rfl

theorem map_comp {f : X → Y} {g : Y → Z} (hf : UniformContinuous f) (hg : UniformContinuous g) :
    map g ∘ map f = map (g ∘ f) :=
  (map_unique (hg.comp hf) <| by simp only [Function.comp_def, map_mk, hf, hg]).symm

end SeparationQuotient

namespace IndiscreteTopology

variable {X : Type*} [u : UniformSpace X]

theorem of_uniformity_eq_top (h : uniformity X = ⊤) : IndiscreteTopology X :=
  ⟨(UniformSpace.ext h.symm : ⊤ = u) ▸ rfl⟩

lemma eq_top_uniformSpace [IndiscreteTopology X] : u = ⊤ := by
  refine UniformSpace.ext ?_
  rw [top_uniformity, ← Filter.ker_eq_univ]
  ext x
  rw [← inseparable_iff_ker_uniformity]
  simp

lemma eq_top_iff_indiscrete : u = ⊤ ↔ IndiscreteTopology X :=
  ⟨fun h ↦ IndiscreteTopology.mk <| h ▸ UniformSpace.toTopologicalSpace_top (X := X),
  fun _ ↦ eq_top_uniformSpace⟩

@[fun_prop]
lemma uniformContinuous [IndiscreteTopology Y] {f : X → Y} : UniformContinuous f := by
  rw [UniformContinuous, eq_top_uniformSpace (X := Y), top_uniformity]
  exact Filter.tendsto_top

end IndiscreteTopology
