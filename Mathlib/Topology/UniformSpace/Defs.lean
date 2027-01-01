/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Patrick Massot
-/
module

public import Mathlib.Basic.Rel.Cover
public import Mathlib.Topology.Order

/-!
# Uniform spaces

Uniform spaces are a generalization of metric spaces and topological groups. Many concepts directly
generalize to uniform spaces, e.g.

* uniform continuity (in this file)
* completeness (in `Cauchy.lean`)
* extension of uniform continuous functions to complete spaces (in `IsUniformEmbedding.lean`)
* totally bounded sets (in `Cauchy.lean`)
* totally bounded complete sets are compact (in `Cauchy.lean`)

A uniform structure on a type `X` is a filter `𝓤 X` on `X × X` satisfying some conditions
which makes it reasonable to say that `∀ᶠ (p : X × X) in 𝓤 X, ...` means
"for all p.1 and p.2 in X close enough, ...". Elements of this filter are called entourages
of `X`. The two main examples are:

* If `X` is a metric space, `V ∈ 𝓤 X ↔ ∃ ε > 0, { p | dist p.1 p.2 < ε } ⊆ V`
* If `G` is an additive topological group, `V ∈ 𝓤 G ↔ ∃ U ∈ 𝓝 (0 : G), {p | p.2 - p.1 ∈ U} ⊆ V`

Those examples are generalizations in two different directions of the elementary example where
`X = ℝ` and `V ∈ 𝓤 ℝ ↔ ∃ ε > 0, { p | |p.2 - p.1| < ε } ⊆ V` which features both the topological
group structure on `ℝ` and its metric space structure.

Each uniform structure on `X` induces a topology on `X` characterized by

> `nhds_eq_comap_uniformity : ∀ {x : X}, 𝓝 x = comap (Prod.mk x) (𝓤 X)`

where `Prod.mk x : X → X × X := (fun y ↦ (x, y))` is the partial evaluation of the product
constructor.

The dictionary with metric spaces includes:

* an upper bound for `dist x y` translates into `(x, y) ∈ V` for some `V ∈ 𝓤 X`
* a ball `ball x r` roughly corresponds to `SetRel.ball V x := {y | (y, x) ∈ V}`
  for some `V ∈ 𝓤 X`, but the later is more general (it includes in
  particular both open and closed balls for suitable `V`).
  In particular we have:
  `isOpen_iff_ball_subset {s : Set X} : IsOpen s ↔ ∀ x ∈ s, ∃ V ∈ 𝓤 X, ball x V ⊆ s`

The triangle inequality is abstracted to a statement involving the composition of relations in `X`.
First note that the triangle inequality in a metric space is equivalent to
`∀ (x y z : X) (r r' : ℝ), dist x y ≤ r → dist y z ≤ r' → dist x z ≤ r + r'`.
Then, for any `V` and `W` with type `Set (X × X)`, the composition `V ○ W : Set (X × X)` is
defined as `{ p : X × X | ∃ z, (p.1, z) ∈ V ∧ (z, p.2) ∈ W }`.
In the metric space case, if `V = { p | dist p.1 p.2 ≤ r }` and `W = { p | dist p.1 p.2 ≤ r' }`
then the triangle inequality, as reformulated above, says `V ○ W` is contained in
`{p | dist p.1 p.2 ≤ r + r'}` which is the entourage associated to the radius `r + r'`.
In general we have `mem_ball_comp (h : y ∈ ball x V) (h' : z ∈ ball y W) : z ∈ ball x (V ○ W)`.
Note that this discussion does not depend on any axiom imposed on the uniformity filter,
it is simply captured by the definition of composition.

The uniform space axioms ask the filter `𝓤 X` to satisfy the following:

* every `V ∈ 𝓤 X` contains the diagonal `idRel = { p | p.1 = p.2 }`. This abstracts the fact
  that `dist x x ≤ r` for every non-negative radius `r` in the metric space case and also that
  `x - x` belongs to every neighborhood of zero in the topological group case.
* `V ∈ 𝓤 X → Prod.swap '' V ∈ 𝓤 X`. This is tightly related the fact that `dist x y = dist y x`
  in a metric space, and to continuity of negation in the topological group case.
* `∀ V ∈ 𝓤 X, ∃ W ∈ 𝓤 X, W ○ W ⊆ V`. In the metric space case, it corresponds
  to cutting the radius of a ball in half and applying the triangle inequality.
  In the topological group case, it comes from continuity of addition at `(0, 0)`.

These three axioms are stated more abstractly in the definition below, in terms of
operations on filters, without directly manipulating entourages.

## Main definitions

* `UniformSpace X` is a uniform space structure on a type `X`
* `UniformContinuous f` is a predicate saying a function `f : X → Y` between uniform spaces
  is uniformly continuous : `∀ r ∈ 𝓤 Y, ∀ᶠ (x : X × X) in 𝓤 X, (f x.1, f x.2) ∈ r`

## Notation

Localized in `Uniformity`, we have the notation `𝓤 X` for the uniformity on a uniform space `X`.
This file also uses a lot the notation `○` for composition of relations, seen as terms with
type `SetRel X X`. This notation (defined in the file `Mathlib/Basic/Rel.lean`) is
localized in `SetRel`.

## Implementation notes

We use the theory of relations as sets developed in `Mathlib/Basic/Rel.lean`.
The relevant definition is `SetRel X X := Set (X × X)`, which is the type of elements of
the uniformity filter `𝓤 X : Filter (X × X)`.

The structure `UniformSpace X` bundles a uniform structure on `X`, a topology on `X` and
an assumption saying those are compatible. This may not seem mathematically reasonable at first,
but is in fact an instance of the {library_note}`forgetful inheritance` pattern.

## References

The formalization uses the books:

* {cite "bourbaki1966"}[N. Bourbaki, _General Topology_]
* {cite "james1999"}[I. M. James, _Topologies and Uniformities_]

But it makes a more systematic use of the filter library.
-/

@[expose] public section

open Set Filter

open scoped Topology

universe u v ua ub uc ud

/-!
### Relations, seen as `SetRel X X`
-/

variable {X : Type ua} {Y : Type ub} {Z : Type uc} {ι : Sort*}

open scoped SetRel

lemma SetRel.mem_filter_prod_comm (R : SetRel X X) {f g : Filter X} [R.IsSymm] :
    R ∈ f ×ˢ g ↔ R ∈ g ×ˢ f := by
  rw [← R.inv_eq_self, SetRel.inv, ← mem_map, ← prod_comm, ← SetRel.inv, R.inv_eq_self]

/-- This core description of a uniform space is outside of the type class hierarchy. It is useful
  for constructions of uniform spaces, when the topology is derived from the uniform space. -/
structure UniformSpace.Core (X : Type u) where
  /-- The uniformity filter. Once `UniformSpace` is defined, `𝓤 X` (`_root_.uniformity`) becomes the
  normal form. -/
  uniformity : Filter (X × X)
  /-- Every set in the uniformity filter includes the diagonal. -/
  refl : 𝓟 SetRel.id ≤ uniformity
  /-- If `s ∈ uniformity`, then `Prod.swap ⁻¹' s ∈ uniformity`. -/
  symm : Tendsto Prod.swap uniformity uniformity
  /-- For every set `u ∈ uniformity`, there exists `v ∈ uniformity` such that `v ○ v ⊆ u`. -/
  comp : (uniformity.lift' fun s => s ○ s) ≤ uniformity

protected theorem UniformSpace.Core.comp_mem_uniformity_sets {c : Core X} {s : SetRel X X}
    (hs : s ∈ c.uniformity) : ∃ t ∈ c.uniformity, t ○ t ⊆ s :=
  (mem_lift'_sets <| monotone_id.relComp monotone_id).mp <| c.comp hs

/-- An alternative constructor for `UniformSpace.Core`. This version unfolds various
`Filter`-related definitions. -/
def UniformSpace.Core.mk' {X : Type u} (U : Filter (X × X)) (refl : ∀ r ∈ U, ∀ (x), (x, x) ∈ r)
    (symm : ∀ r ∈ U, Prod.swap ⁻¹' r ∈ U) (comp : ∀ r ∈ U, ∃ t ∈ U, t ○ t ⊆ r) :
    UniformSpace.Core X where
  uniformity := U
  refl _r ru := SetRel.id_subset_iff.2 ⟨refl _ ru⟩
  symm
  comp _r ru := let ⟨_s, hs, hsr⟩ := comp _ ru; mem_of_superset (mem_lift' hs) hsr

/-- Defining a `UniformSpace.Core` from a filter basis satisfying some uniformity-like axioms. -/
def UniformSpace.Core.mkOfBasis {X : Type u} (B : FilterBasis (X × X))
    (refl : ∀ r ∈ B, ∀ (x), (x, x) ∈ r) (symm : ∀ r ∈ B, ∃ t ∈ B, t ⊆ Prod.swap ⁻¹' r)
    (comp : ∀ r ∈ B, ∃ t ∈ B, t ○ t ⊆ r) : UniformSpace.Core X where
  uniformity := B.filter
  refl := B.hasBasis.ge_iff.mpr fun _r ru => SetRel.id_subset_iff.2 ⟨refl _ ru⟩
  symm := (B.hasBasis.tendsto_iff B.hasBasis).mpr symm
  comp := ((B.hasBasis.lift' (monotone_id.relComp monotone_id)).le_basis_iff B.hasBasis).2 comp

/-- A uniform space generates a topological space -/
@[instance_reducible]
def UniformSpace.Core.toTopologicalSpace {X : Type u} (u : UniformSpace.Core X) :
    TopologicalSpace X :=
  .mkOfNhds fun x ↦ .comap (Prod.mk x) u.uniformity

theorem UniformSpace.Core.ext :
    ∀ {u₁ u₂ : UniformSpace.Core X}, u₁.uniformity = u₂.uniformity → u₁ = u₂
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

theorem UniformSpace.Core.nhds_toTopologicalSpace {X : Type u} (u : Core X) (x : X) :
    @nhds X u.toTopologicalSpace x = comap (Prod.mk x) u.uniformity := by
  apply TopologicalSpace.nhds_mkOfNhds_of_hasBasis (fun _ ↦ (basis_sets _).comap _)
  · exact fun a U hU ↦ u.refl hU rfl
  · intro a U hU
    rcases u.comp_mem_uniformity_sets hU with ⟨V, hV, hVU⟩
    filter_upwards [preimage_mem_comap hV] with b hb
    filter_upwards [preimage_mem_comap hV] with c hc
    exact hVU ⟨b, hb, hc⟩

-- the topological structure is embedded in the uniform structure
-- to avoid instance diamond issues. See note [forgetful inheritance].
/-- A uniform space is a generalization of the "uniform" topological aspects of a
  metric space. It consists of a filter on `X × X` called the "uniformity", which
  satisfies properties analogous to the reflexivity, symmetry, and triangle properties
  of a metric.

  A metric space has a natural uniformity, and a uniform space has a natural topology.
  A topological group also has a natural uniformity, even when it is not metrizable. -/
@[wikidata Q652446]
class UniformSpace (X : Type u) extends TopologicalSpace X where
  /-- The uniformity filter. -/
  protected uniformity : Filter (X × X)
  /-- If `s ∈ uniformity`, then `Prod.swap ⁻¹' s ∈ uniformity`. -/
  protected symm : Tendsto Prod.swap uniformity uniformity
  /-- For every set `u ∈ uniformity`, there exists `v ∈ uniformity` such that `v ○ v ⊆ u`. -/
  protected comp : (uniformity.lift' fun s => s ○ s) ≤ uniformity
  /-- The uniformity agrees with the topology: the neighborhoods filter of each point `x`
  is equal to `Filter.comap (Prod.mk x) (𝓤 X)`. -/
  protected nhds_eq_comap_uniformity (x : X) : 𝓝 x = comap (Prod.mk x) uniformity

/-- The uniformity is a filter on X × X (inferred from an ambient uniform space
  structure on X). -/
def uniformity (X : Type u) [UniformSpace X] : Filter (X × X) :=
  @UniformSpace.uniformity X _

/-- Notation for the uniformity filter with respect to a non-standard `UniformSpace` instance. -/
scoped[Uniformity] notation "𝓤[" u "]" => @uniformity _ u

@[inherit_doc]
scoped[Uniformity] notation "𝓤" => uniformity

open scoped Uniformity

/-- Construct a `UniformSpace` from a `u : UniformSpace.Core` and a `TopologicalSpace` structure
that is equal to `u.toTopologicalSpace`. -/
abbrev UniformSpace.ofCoreEq {X : Type u} (u : UniformSpace.Core X) (t : TopologicalSpace X)
    (h : t = u.toTopologicalSpace) : UniformSpace X where
  __ := u
  toTopologicalSpace := t
  nhds_eq_comap_uniformity x := by rw [h, u.nhds_toTopologicalSpace]

/-- Construct a `UniformSpace` from a `UniformSpace.Core`. -/
abbrev UniformSpace.ofCore {X : Type u} (u : UniformSpace.Core X) : UniformSpace X :=
  .ofCoreEq u _ rfl

/-- Construct a `UniformSpace.Core` from a `UniformSpace`. -/
abbrev UniformSpace.toCore (u : UniformSpace X) : UniformSpace.Core X where
  __ := u
  refl := by
    rintro U hU ⟨x, y⟩ (rfl : x = y)
    have : Prod.mk x ⁻¹' U ∈ 𝓝 x := by
      rw [UniformSpace.nhds_eq_comap_uniformity]
      exact preimage_mem_comap hU
    convert! mem_of_mem_nhds this

theorem UniformSpace.toCore_toTopologicalSpace (u : UniformSpace X) :
    u.toCore.toTopologicalSpace = u.toTopologicalSpace :=
  TopologicalSpace.ext_nhds fun a ↦ by
    rw [u.nhds_eq_comap_uniformity, u.toCore.nhds_toTopologicalSpace]

lemma UniformSpace.mem_uniformity_ofCore_iff {u : UniformSpace.Core X} {s : SetRel X X} :
    s ∈ 𝓤[.ofCore u] ↔ s ∈ u.uniformity :=
  Iff.rfl

@[ext (iff := false)]
protected theorem UniformSpace.ext {u₁ u₂ : UniformSpace X} (h : 𝓤[u₁] = 𝓤[u₂]) : u₁ = u₂ := by
  have : u₁.toTopologicalSpace = u₂.toTopologicalSpace := TopologicalSpace.ext_nhds fun x ↦ by
    rw [u₁.nhds_eq_comap_uniformity, u₂.nhds_eq_comap_uniformity]
    congrm comap _ $h
  cases u₁; cases u₂; congr

protected theorem UniformSpace.ext_iff {u₁ u₂ : UniformSpace X} :
    u₁ = u₂ ↔ ∀ s, s ∈ 𝓤[u₁] ↔ s ∈ 𝓤[u₂] :=
  ⟨fun h _ => h ▸ Iff.rfl, fun h => by ext; exact h _⟩

theorem UniformSpace.ofCoreEq_toCore (u : UniformSpace X) (t : TopologicalSpace X)
    (h : t = u.toCore.toTopologicalSpace) : .ofCoreEq u.toCore t h = u :=
  UniformSpace.ext rfl

/-- Replace topology in a `UniformSpace` instance with a propositionally (but possibly not
definitionally) equal one. -/
abbrev UniformSpace.replaceTopology {X : Type*} [i : TopologicalSpace X] (u : UniformSpace X)
    (h : i = u.toTopologicalSpace) : UniformSpace X where
  __ := u
  toTopologicalSpace := i
  nhds_eq_comap_uniformity x := by rw [h, u.nhds_eq_comap_uniformity]

theorem UniformSpace.replaceTopology_eq {X : Type*} [i : TopologicalSpace X] (u : UniformSpace X)
    (h : i = u.toTopologicalSpace) : u.replaceTopology h = u :=
  UniformSpace.ext rfl

section UniformSpace

variable [UniformSpace X]

theorem nhds_eq_comap_uniformity {x : X} : 𝓝 x = (𝓤 X).comap (Prod.mk x) :=
  UniformSpace.nhds_eq_comap_uniformity x

theorem isOpen_uniformity {s : Set X} :
    IsOpen s ↔ ∀ x ∈ s, { p : X × X | p.1 = x → p.2 ∈ s } ∈ 𝓤 X := by
  simp only [isOpen_iff_mem_nhds, nhds_eq_comap_uniformity, mem_comap_prodMk]

theorem refl_le_uniformity : 𝓟 SetRel.id ≤ 𝓤 X :=
  (@UniformSpace.toCore X _).refl

instance uniformity.neBot [Nonempty X] : NeBot (𝓤 X) :=
  diagonalUniv_nonempty.principal_neBot.mono refl_le_uniformity

theorem refl_mem_uniformity {x : X} {s : SetRel X X} (h : s ∈ 𝓤 X) : (x, x) ∈ s :=
  refl_le_uniformity h rfl

theorem isRefl_of_mem_uniformity {s : SetRel X X} (h : s ∈ 𝓤 X) : s.IsRefl :=
  ⟨fun _ => refl_mem_uniformity h⟩

theorem mem_uniformity_of_eq {x y : X} {s : SetRel X X} (h : s ∈ 𝓤 X) (hx : x = y) : (x, y) ∈ s :=
  refl_le_uniformity h hx

theorem symm_le_uniformity : map (@Prod.swap X X) (𝓤 _) ≤ 𝓤 _ :=
  UniformSpace.symm

theorem comp_le_uniformity : ((𝓤 X).lift' fun s : SetRel X X => s ○ s) ≤ 𝓤 X :=
  UniformSpace.comp

theorem lift'_comp_uniformity : ((𝓤 X).lift' fun s : SetRel X X => s ○ s) = 𝓤 X :=
  comp_le_uniformity.antisymm <| le_lift'.2 fun _s hs ↦ mem_of_superset hs <|
    have := isRefl_of_mem_uniformity hs; SetRel.left_subset_comp

protected theorem Filter.HasBasis.comp_uniformity {ι : Sort*} {p : ι → Prop}
    {s : ι → SetRel X X} (hs : (𝓤 X).HasBasis p s) : (𝓤 X).HasBasis p (fun i ↦ s i ○ s i) := by
  rw [← lift'_comp_uniformity]
  exact hs.lift' <| monotone_id.relComp monotone_id

theorem tendsto_swap_uniformity : Tendsto (@Prod.swap X X) (𝓤 X) (𝓤 X) :=
  symm_le_uniformity

theorem comp_mem_uniformity_sets {s : SetRel X X} (hs : s ∈ 𝓤 X) : ∃ t ∈ 𝓤 X, t ○ t ⊆ s :=
  (𝓤 X).basis_sets.comp_uniformity.mem_iff.mp hs

/-- Relation `fun f g ↦ Tendsto (fun x ↦ (f x, g x)) l (𝓤 X)` is transitive. -/
theorem Filter.Tendsto.uniformity_trans {l : Filter Y} {f₁ f₂ f₃ : Y → X}
    (h₁₂ : Tendsto (fun x => (f₁ x, f₂ x)) l (𝓤 X))
    (h₂₃ : Tendsto (fun x => (f₂ x, f₃ x)) l (𝓤 X)) : Tendsto (fun x => (f₁ x, f₃ x)) l (𝓤 X) := by
  refine le_trans (le_lift'.2 fun s hs => mem_map.2 ?_) comp_le_uniformity
  filter_upwards [mem_map.1 (h₁₂ hs), mem_map.1 (h₂₃ hs)] with x hx₁₂ hx₂₃ using ⟨_, hx₁₂, hx₂₃⟩

/-- Relation `fun f g ↦ Tendsto (fun x ↦ (f x, g x)) l (𝓤 X)` is symmetric. -/
theorem Filter.Tendsto.uniformity_symm {l : Filter Y} {f : Y → X × X} (h : Tendsto f l (𝓤 X)) :
    Tendsto (fun x => ((f x).2, (f x).1)) l (𝓤 X) :=
  tendsto_swap_uniformity.comp h

/-- Relation `fun f g ↦ Tendsto (fun x ↦ (f x, g x)) l (𝓤 X)` is reflexive. -/
theorem tendsto_diagonal_uniformity (f : Y → X) (l : Filter Y) :
    Tendsto (fun x => (f x, f x)) l (𝓤 X) := fun _s hs =>
  mem_map.2 <| univ_mem' fun _ => refl_mem_uniformity hs

@[deprecated (since := "2026-09-06")] alias tendsto_diag_uniformity := tendsto_diagonal_uniformity

theorem tendsto_const_uniformity {a : X} {f : Filter Y} : Tendsto (fun _ => (a, a)) f (𝓤 X) :=
  tendsto_diagonal_uniformity (fun _ => a) f

theorem symm_of_uniformity {s : SetRel X X} (hs : s ∈ 𝓤 X) :
    ∃ t ∈ 𝓤 X, SetRel.IsSymm t ∧ t ⊆ s :=
  have : preimage Prod.swap s ∈ 𝓤 X := symm_le_uniformity hs
  ⟨s ∩ preimage Prod.swap s, inter_mem hs this, ⟨fun _ _ ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩⟩, inter_subset_left⟩

theorem comp_symm_of_uniformity {s : SetRel X X} (hs : s ∈ 𝓤 X) :
    ∃ t ∈ 𝓤 X, (∀ {a b}, (a, b) ∈ t → (b, a) ∈ t) ∧ t ○ t ⊆ s :=
  let ⟨_t, ht₁, ht₂⟩ := comp_mem_uniformity_sets hs
  let ⟨t', ht', _, ht'₂⟩ := symm_of_uniformity ht₁
  ⟨t', ht', SetRel.symm _, Subset.trans (monotone_id.relComp monotone_id ht'₂) ht₂⟩

theorem uniformity_le_symm : 𝓤 X ≤ map Prod.swap (𝓤 X) := by
  rw [map_swap_eq_comap_swap]; exact tendsto_swap_uniformity.le_comap

theorem uniformity_eq_symm : 𝓤 X = map Prod.swap (𝓤 X) :=
  le_antisymm uniformity_le_symm symm_le_uniformity

@[simp]
theorem comap_swap_uniformity : comap (@Prod.swap X X) (𝓤 X) = 𝓤 X :=
  (congr_arg _ uniformity_eq_symm).trans <| comap_map Prod.swap_injective

theorem symmetrize_mem_uniformity {V : SetRel X X} (h : V ∈ 𝓤 X) : SetRel.symmetrize V ∈ 𝓤 X := by
  apply (𝓤 X).inter_sets h
  rw [← comap_swap_uniformity]
  exact preimage_mem_comap h

/-- Symmetric entourages form a basis of `𝓤 X` -/
theorem UniformSpace.hasBasis_symmetric :
    (𝓤 X).HasBasis (fun s : SetRel X X => s ∈ 𝓤 X ∧ SetRel.IsSymm s) id :=
  hasBasis_self.2 fun t t_in =>
    ⟨SetRel.symmetrize t, symmetrize_mem_uniformity t_in, inferInstance,
      SetRel.symmetrize_subset_self⟩

theorem uniformity_lift_le_swap {g : SetRel X X → Filter Y} {f : Filter Y} (hg : Monotone g)
    (h : ((𝓤 X).lift fun s => g (preimage Prod.swap s)) ≤ f) : (𝓤 X).lift g ≤ f :=
  calc
    (𝓤 X).lift g ≤ (Filter.map (@Prod.swap X X) <| 𝓤 X).lift g :=
      lift_mono uniformity_le_symm le_rfl
    _ ≤ _ := by rw [map_lift_eq2 hg, image_swap_eq_preimage_swap]; exact h

theorem uniformity_lift_le_comp {f : SetRel X X → Filter Y} (h : Monotone f) :
    ((𝓤 X).lift fun s => f (s ○ s)) ≤ (𝓤 X).lift f :=
  calc
    ((𝓤 X).lift fun s => f (s ○ s)) = ((𝓤 X).lift' fun s : SetRel X X => s ○ s).lift f := by
      rw [lift_lift'_assoc]
      · exact monotone_id.relComp monotone_id
      · exact h
    _ ≤ (𝓤 X).lift f := lift_mono comp_le_uniformity le_rfl

theorem comp3_mem_uniformity {s : SetRel X X} (hs : s ∈ 𝓤 X) : ∃ t ∈ 𝓤 X, t ○ (t ○ t) ⊆ s :=
  let ⟨_t', ht', ht's⟩ := comp_mem_uniformity_sets hs
  let ⟨t, ht, htt'⟩ := comp_mem_uniformity_sets ht'
  have := isRefl_of_mem_uniformity ht
  ⟨t, ht, (SetRel.comp_subset_comp (SetRel.left_subset_comp.trans htt') htt').trans ht's⟩

/-- See also `comp3_mem_uniformity`. -/
theorem comp_le_uniformity3 : ((𝓤 X).lift' fun s : SetRel X X => s ○ (s ○ s)) ≤ 𝓤 X := fun _ h =>
  let ⟨_t, htU, ht⟩ := comp3_mem_uniformity h
  mem_of_superset (mem_lift' htU) ht

/-- See also `comp_open_symm_mem_uniformity_sets`. -/
theorem comp_symm_mem_uniformity_sets {s : SetRel X X} (hs : s ∈ 𝓤 X) :
    ∃ t ∈ 𝓤 X, SetRel.IsSymm t ∧ t ○ t ⊆ s := by
  obtain ⟨w, w_in, w_sub⟩ : ∃ w ∈ 𝓤 X, w ○ w ⊆ s := comp_mem_uniformity_sets hs
  use SetRel.symmetrize w, symmetrize_mem_uniformity w_in, inferInstance
  have : SetRel.symmetrize w ⊆ w := SetRel.symmetrize_subset_self
  calc SetRel.symmetrize w ○ SetRel.symmetrize w
    _ ⊆ w ○ w := by gcongr
    _ ⊆ s := w_sub

theorem subset_comp_self_of_mem_uniformity {s : SetRel X X} (h : s ∈ 𝓤 X) : s ⊆ s ○ s :=
  have := isRefl_of_mem_uniformity h; SetRel.left_subset_comp

theorem comp_comp_symm_mem_uniformity_sets {s : SetRel X X} (hs : s ∈ 𝓤 X) :
    ∃ t ∈ 𝓤 X, SetRel.IsSymm t ∧ t ○ t ○ t ⊆ s := by
  rcases comp_symm_mem_uniformity_sets hs with ⟨w, w_in, -, w_sub⟩
  rcases comp_symm_mem_uniformity_sets w_in with ⟨t, t_in, t_symm, t_sub⟩
  use t, t_in, t_symm
  have : t ⊆ t ○ t := subset_comp_self_of_mem_uniformity t_in
  calc
    t ○ t ○ t ⊆ w ○ (t ○ t) := by gcongr
    _ ⊆ w ○ w := by gcongr
    _ ⊆ s := w_sub

/-!
### Balls in uniform spaces
-/

namespace UniformSpace

/-- The ball around `(x : Y)` with respect to `(V : Set (Y × Y))`. Intended to be
used for `V ∈ 𝓤 Y`, but this is not needed for the definition. Recovers the
notions of metric space ball when `V = {p | dist p.1 p.2 < r }`. -/
@[deprecated SetRel.ball +typeChanged (since := "2026-09-01")]
def ball (x : Y) (V : Set (Y × Y)) : Set Y := SetRel.ball (SetRel.inv V) x

@[deprecated SetRel.refl +typeChanged (since := "2026-09-01")]
lemma mem_ball_self (x : X) {V : SetRel X X} : V ∈ 𝓤 X → x ∈ ball x V := refl_mem_uniformity

/-- The triangle inequality for `UniformSpace.ball` -/
@[deprecated SetRel.prodMk_mem_comp +typeChanged (since := "2026-09-01")]
theorem mem_ball_comp {V W : Set (Y × Y)} {x y z} (h : y ∈ ball x V) (h' : z ∈ ball y W) :
    z ∈ ball x (V ○ W) :=
  SetRel.prodMk_mem_comp h h'

@[deprecated SetRel.ball_subset_ball_of_comp_subset +typeChanged (since := "2026-09-01")]
theorem ball_subset_of_comp_subset {V W : Set (Y × Y)} {x y} (h : x ∈ ball y W) (h' : W ○ W ⊆ V) :
    ball x W ⊆ ball y V := fun _z z_in => h' (mem_ball_comp h z_in)

@[deprecated SetRel.ball_mono +typeChanged (since := "2026-09-01")]
theorem ball_mono {V W : Set (Y × Y)} (h : V ⊆ W) (x : Y) : ball x V ⊆ ball x W :=
  fun _ hy ↦ h hy

@[deprecated SetRel.ball_inter +typeChanged (since := "2026-09-01")]
theorem ball_inter (x : Y) (V W : Set (Y × Y)) : ball x (V ∩ W) = ball x V ∩ ball x W :=
  preimage_inter

@[deprecated SetRel.ball_mono +typeChanged (since := "2026-09-01")]
theorem ball_inter_left (x : Y) (V W : Set (Y × Y)) : ball x (V ∩ W) ⊆ ball x V :=
  ball_mono inter_subset_left x

@[deprecated SetRel.ball_mono +typeChanged (since := "2026-09-01")]
theorem ball_inter_right (x : Y) (V W : Set (Y × Y)) : ball x (V ∩ W) ⊆ ball x W :=
  ball_mono inter_subset_right x

@[deprecated SetRel.ball_iInter +typeChanged (since := "2026-09-01")]
theorem ball_iInter {x : Y} {V : ι → Set (Y × Y)} : ball x (⋂ i, V i) = ⋂ i, ball x (V i) :=
  preimage_iInter

@[deprecated SetRel.symm +typeChanged (since := "2026-09-01")]
theorem mem_ball_symmetry {V : SetRel Y Y} [V.IsSymm] {x y} : x ∈ ball y V ↔ y ∈ ball x V := V.comm

@[deprecated SetRel.inv_eq_self +typeChanged (since := "2026-09-01")]
theorem ball_eq_of_symmetry {V : SetRel Y Y} [V.IsSymm] {x} : ball x V = { y | (y, x) ∈ V } := by
  ext y
  rw [mem_ball_symmetry]
  exact Iff.rfl

@[deprecated SetRel.prodMk_mem_comp +typeChanged (since := "2026-09-01")]
theorem mem_comp_of_mem_ball {V W : SetRel Y Y} {x y z : Y} [V.IsSymm] (hx : x ∈ ball z V)
    (hy : y ∈ ball z W) : (x, y) ∈ V ○ W := by
  rw [mem_ball_symmetry] at hx
  exact ⟨z, hx, hy⟩

@[deprecated SetRel.mem_comp_comp +typeChanged (since := "2026-09-01")]
theorem mem_comp_comp {V W M : SetRel Y Y} [W.IsSymm] {p : Y × Y} :
    p ∈ V ○ M ○ W ↔ (ball p.1 V ×ˢ ball p.2 W ∩ M).Nonempty := by
  obtain ⟨x, y⟩ := p
  constructor
  · rintro ⟨z, ⟨w, hpw, hwz⟩, hzy⟩
    exact ⟨(w, z), ⟨hpw, by rwa [mem_ball_symmetry]⟩, hwz⟩
  · rintro ⟨⟨w, z⟩, ⟨w_in, z_in⟩, hwz⟩
    rw [mem_ball_symmetry] at z_in
    exact ⟨z, ⟨w, w_in, hwz⟩, z_in⟩

@[deprecated SetRel.isCover_iff_subset_iUnion_ball +typeChanged (since := "2026-09-01")]
lemma isCover_iff_subset_iUnion_ball {U : SetRel Y Y} [U.IsSymm] {s N : Set Y} :
    U.IsCover s N ↔ s ⊆ ⋃ y ∈ N, ball y U := by
  simp [SetRel.IsCover, subset_def, ball]

end UniformSpace

/-!
### Neighborhoods in uniform spaces
-/

open SetRel

theorem mem_nhds_uniformity_iff_right {x : X} {s : Set X} :
    s ∈ 𝓝 x ↔ { p : X × X | p.1 = x → p.2 ∈ s } ∈ 𝓤 X := by
  simp only [nhds_eq_comap_uniformity, mem_comap_prodMk]

theorem mem_nhds_uniformity_iff_left {x : X} {s : Set X} :
    s ∈ 𝓝 x ↔ { p : X × X | p.2 = x → p.1 ∈ s } ∈ 𝓤 X := by
  rw [uniformity_eq_symm, mem_nhds_uniformity_iff_right]
  simp only [mem_map, preimage_ofPred_eq, Prod.snd_swap, Prod.fst_swap]

theorem nhdsWithin_eq_comap_uniformity_of_mem {x : X} {T : Set X} (hx : x ∈ T) (S : Set X) :
    𝓝[S] x = (𝓤 X ⊓ 𝓟 (T ×ˢ S)).comap (Prod.mk x) := by
  simp [nhdsWithin, nhds_eq_comap_uniformity, hx]

theorem nhdsWithin_eq_comap_uniformity {x : X} (S : Set X) :
    𝓝[S] x = (𝓤 X ⊓ 𝓟 (univ ×ˢ S)).comap (Prod.mk x) :=
  nhdsWithin_eq_comap_uniformity_of_mem (mem_univ _) S

theorem nhds_basis_uniformity' {p : ι → Prop} {s : ι → SetRel X X} (h : (𝓤 X).HasBasis p s)
    {x : X} : (𝓝 x).HasBasis p fun i => (s i).inv.ball x := by
  rw [nhds_eq_comap_uniformity]
  exact h.comap (Prod.mk x)

theorem nhds_basis_uniformity {p : ι → Prop} {s : ι → SetRel X X} (h : (𝓤 X).HasBasis p s)
    {x : X} : (𝓝 x).HasBasis p fun i => (s i).ball x := by
  replace h := h.comap Prod.swap
  rw [comap_swap_uniformity] at h
  exact nhds_basis_uniformity' h

theorem nhds_eq_comap_uniformity' {x : X} : 𝓝 x = (𝓤 X).comap fun y => (y, x) :=
  (nhds_basis_uniformity (𝓤 X).basis_sets).eq_of_same_basis <| (𝓤 X).basis_sets.comap _

theorem nhdsWithin_eq_comap_uniformity_of_mem' {x : X} {T : Set X} (hx : x ∈ T) (S : Set X) :
    𝓝[S] x = (𝓤 X ⊓ 𝓟 (S ×ˢ T)).comap fun y => (y, x) := by
  simp [nhdsWithin, nhds_eq_comap_uniformity', hx]

theorem UniformSpace.mem_nhds_iff {x : X} {s : Set X} :
    s ∈ 𝓝 x ↔ ∃ V ∈ 𝓤 X, SetRel.ball V x ⊆ s := by
  simp [nhds_eq_comap_uniformity', SetRel.ball, Set.preimage]

/-- See also `isOpen_iff_isOpen_ball_subset`. -/
lemma isOpen_iff_ball_subset {s : Set X} :
    IsOpen s ↔ ∀ x ∈ s, ∃ V ∈ 𝓤 X, SetRel.ball V x ⊆ s := by
  simp_rw [isOpen_iff_mem_nhds, UniformSpace.mem_nhds_iff]

theorem SetRel.ball_mem_nhds (x : X) ⦃V : SetRel X X⦄ (V_in : V ∈ 𝓤 X) : V.ball x ∈ 𝓝 x := by
  rw [UniformSpace.mem_nhds_iff]
  exact ⟨V, V_in, Subset.rfl⟩

lemma SetRel.ball_mem_nhdsWithin {x : X} {S : Set X} ⦃V : SetRel X X⦄ (x_in : x ∈ S)
    (V_in : V ∈ 𝓤 X ⊓ 𝓟 (S ×ˢ S)) : V.ball x ∈ 𝓝[S] x := by
  rw [nhdsWithin_eq_comap_uniformity_of_mem' x_in, mem_comap]
  exact ⟨V, V_in, Subset.rfl⟩

lemma SetRel.inv_ball_mem_nhdsWithin {x : X} {S : Set X} ⦃V : SetRel X X⦄ (x_in : x ∈ S)
    (V_in : V ∈ 𝓤 X ⊓ 𝓟 (S ×ˢ S)) : V.inv.ball x ∈ 𝓝[S] x := by
  rw [nhdsWithin_eq_comap_uniformity_of_mem x_in, mem_comap]
  exact ⟨V, V_in, Subset.rfl⟩

@[deprecated SetRel.ball_mem_nhds +typeChanged (since := "2026-09-01")]
lemma UniformSpace.ball_mem_nhds (x : X) ⦃V : SetRel X X⦄ (V_in : V ∈ 𝓤 X) :
    UniformSpace.ball x V ∈ 𝓝 x := by
  rw [nhds_eq_comap_uniformity]
  exact preimage_mem_comap V_in

@[deprecated SetRel.inv_ball_mem_nhdsWithin +typeChanged (since := "2026-09-01")]
theorem UniformSpace.ball_mem_nhdsWithin {x : X} {S : Set X} ⦃V : SetRel X X⦄ (x_in : x ∈ S)
    (V_in : V ∈ 𝓤 X ⊓ 𝓟 (S ×ˢ S)) : UniformSpace.ball x V ∈ 𝓝[S] x := by
  rw [nhdsWithin_eq_comap_uniformity_of_mem x_in, mem_comap]
  exact ⟨V, V_in, Subset.rfl⟩

theorem UniformSpace.mem_nhds_iff_symm {x : X} {s : Set X} :
    s ∈ 𝓝 x ↔ ∃ V ∈ 𝓤 X, SetRel.IsSymm V ∧ SetRel.ball V x ⊆ s := by
  rw [UniformSpace.mem_nhds_iff]
  constructor
  · rintro ⟨V, V_in, V_sub⟩
    use SetRel.symmetrize V, symmetrize_mem_uniformity V_in, inferInstance
    exact Subset.trans (SetRel.ball_mono SetRel.symmetrize_subset_self x) V_sub
  · rintro ⟨V, V_in, -, V_sub⟩
    exact ⟨V, V_in, V_sub⟩

theorem UniformSpace.hasBasis_nhds (x : X) :
    HasBasis (𝓝 x) (fun s : SetRel X X => s ∈ 𝓤 X ∧ s.IsSymm) fun s => s.ball x :=
  ⟨fun t => by simp [UniformSpace.mem_nhds_iff_symm, and_assoc]⟩

theorem UniformSpace.mem_closure_iff_symm_ball {s : Set X} {x} :
    x ∈ closure s ↔ ∀ {V : SetRel X X}, V ∈ 𝓤 X → V.IsSymm → (s ∩ V.ball x).Nonempty := by
  simp [mem_closure_iff_nhds_basis (hasBasis_nhds x), Set.Nonempty]

theorem UniformSpace.mem_closure_iff_ball {s : Set X} {x} :
    x ∈ closure s ↔ ∀ {V : SetRel X X}, V ∈ 𝓤 X → (V.ball x ∩ s).Nonempty := by
  simp [mem_closure_iff_nhds_basis' (nhds_basis_uniformity (𝓤 X).basis_sets)]

theorem UniformSpace.closure_subset_image
    {U : SetRel X X} (hU : U ∈ 𝓤 X) (s : Set X) : closure s ⊆ U.image s := by
  intro x hx
  obtain ⟨y, hyx, hy⟩ := mem_closure_iff_ball.mp hx hU
  exact ⟨y, hy, hyx⟩

theorem UniformSpace.closure_subset_preimage
    {U : SetRel X X} (hU : U ∈ 𝓤 X) (s : Set X) : closure s ⊆ U.preimage s :=
  closure_subset_image (symm_le_uniformity hU) s

theorem nhds_eq_uniformity {x : X} : 𝓝 x = (𝓤 X).lift' fun s : SetRel X X => s.inv.ball x :=
  (nhds_basis_uniformity' (𝓤 X).basis_sets).eq_biInf

theorem nhds_eq_uniformity' {x : X} : 𝓝 x = (𝓤 X).lift' fun s : SetRel X X => s.ball x :=
  (nhds_basis_uniformity (𝓤 X).basis_sets).eq_biInf

theorem mem_nhds_right (y : X) {s : SetRel X X} (h : s ∈ 𝓤 X) : { x : X | (x, y) ∈ s } ∈ 𝓝 y :=
  ball_mem_nhds y h

lemma mem_nhds_left (x : X) {s : SetRel X X} (h : s ∈ 𝓤 X) : { y : X | (x, y) ∈ s } ∈ 𝓝 x :=
  mem_nhds_right _ (symm_le_uniformity h)

theorem exists_mem_nhds_ball_subset_of_mem_nhds {a : X} {U : Set X} (h : U ∈ 𝓝 a) :
    ∃ V ∈ 𝓝 a, ∃ t ∈ 𝓤 X, ∀ a' ∈ V, SetRel.ball t a' ⊆ U :=
  let ⟨t, ht, htU⟩ := comp_mem_uniformity_sets (mem_nhds_uniformity_iff_left.1 h)
  ⟨_, mem_nhds_right a ht, t, ht, fun a₁ h₁ a₂ h₂ => @htU (a₂, a) ⟨a₁, h₂, h₁⟩ rfl⟩

theorem tendsto_right_nhds_uniformity {a : X} : Tendsto (fun a' => (a', a)) (𝓝 a) (𝓤 X) := fun _ =>
  mem_nhds_right a

theorem tendsto_left_nhds_uniformity {a : X} : Tendsto (fun a' => (a, a')) (𝓝 a) (𝓤 X) := fun _ =>
  mem_nhds_left a

theorem lift_nhds_left {x : X} {g : Set X → Filter Y} (hg : Monotone g) :
    (𝓝 x).lift g = (𝓤 X).lift fun s : SetRel X X => g (s.inv.ball x) := by
  simp [nhds_eq_comap_uniformity, comap_lift_eq2 hg, SetRel.ball, Function.comp_def, Set.preimage]

theorem lift_nhds_right {x : X} {g : Set X → Filter Y} (hg : Monotone g) :
    (𝓝 x).lift g = (𝓤 X).lift fun s : SetRel X X => g (s.ball x) := by
  rw [nhds_eq_comap_uniformity', comap_lift_eq2 hg]
  rfl

theorem nhds_nhds_eq_uniformity_uniformity_prod {a b : X} :
    𝓝 a ×ˢ 𝓝 b = (𝓤 X).lift fun s : SetRel X X =>
      (𝓤 X).lift' fun t : SetRel X X => s.ball a ×ˢ t.inv.ball b := by
  rw [nhds_eq_uniformity', nhds_eq_uniformity, prod_lift'_lift']
  exacts [fun _ _ h ↦ SetRel.ball_mono h a, fun _ _ h ↦ SetRel.ball_mono (SetRel.inv_mono h) b]

theorem Filter.HasBasis.biInter_biUnion_ball {p : ι → Prop} {U : ι → SetRel X X}
    (h : HasBasis (𝓤 X) p U) (s : Set X) :
    (⋂ (i) (_ : p i), ⋃ x ∈ s, (U i).ball x) = closure s := by
  ext x
  simp [mem_closure_iff_nhds_basis (nhds_basis_uniformity' h), SetRel.ball]

/-! ### Uniform continuity -/

variable [UniformSpace Y]

/-- A function `f : X → Y` is _uniformly continuous_ if `(f x, f y)` tends to the diagonal
as `(x, y)` tends to the diagonal. In other words, if `x` is sufficiently close to `y`, then
`f x` is close to `f y` no matter where `x` and `y` are located in `X`. -/
@[fun_prop]
def UniformContinuous (f : X → Y) :=
  Tendsto (fun x : X × X => (f x.1, f x.2)) (𝓤 X) (𝓤 Y)

/-- Notation for uniform continuity with respect to non-standard `UniformSpace` instances. -/
scoped[Uniformity] notation "UniformContinuous[" u₁ ", " u₂ "]" => @UniformContinuous _ _ u₁ u₂

/-- A function `f : X → Y` is _uniformly continuous_ on `s : Set X` if `(f x, f y)` tends to
the diagonal as `(x, y)` tends to the diagonal while remaining in `s ×ˢ s`.
In other words, if `x` is sufficiently close to `y`, then `f x` is close to
`f y` no matter where `x` and `y` are located in `s`. -/
@[fun_prop]
def UniformContinuousOn (f : X → Y) (s : Set X) : Prop :=
  Tendsto (fun x : X × X => (f x.1, f x.2)) (𝓤 X ⊓ 𝓟 (s ×ˢ s)) (𝓤 Y)

theorem uniformContinuous_def {f : X → Y} :
    UniformContinuous f ↔ ∀ r ∈ 𝓤 Y, { x : X × X | (f x.1, f x.2) ∈ r } ∈ 𝓤 X :=
  Iff.rfl

theorem uniformContinuous_iff_eventually {f : X → Y} :
    UniformContinuous f ↔ ∀ r ∈ 𝓤 Y, ∀ᶠ x : X × X in 𝓤 X, (f x.1, f x.2) ∈ r :=
  Iff.rfl

theorem uniformContinuousOn_univ {f : X → Y} :
    UniformContinuousOn f univ ↔ UniformContinuous f := by
  rw [UniformContinuousOn, UniformContinuous, univ_prod_univ, principal_univ, inf_top_eq]

theorem uniformContinuous_of_const {c : X → Y} (h : ∀ a b, c a = c b) :
    UniformContinuous c :=
  have : (fun x : X × X => (c x.fst, c x.snd)) ⁻¹' SetRel.id = univ :=
    eq_univ_iff_forall.2 fun ⟨a, b⟩ => h a b
  le_trans (map_le_iff_le_comap.2 <| by simp [comap_principal, this]) refl_le_uniformity

@[fun_prop]
theorem uniformContinuous_id : UniformContinuous (@id X) := tendsto_id

@[fun_prop]
theorem uniformContinuous_const {b : Y} : UniformContinuous fun _ : X => b :=
  uniformContinuous_of_const fun _ _ => rfl

@[fun_prop]
nonrec theorem UniformContinuous.comp [UniformSpace Z] {g : Y → Z} {f : X → Y}
    (hg : UniformContinuous g) (hf : UniformContinuous f) : UniformContinuous (g ∘ f) :=
  hg.comp hf

/-- If a function `T` is uniformly continuous in a uniform space `Y`,
then its `n`-th iterate `T^[n]` is also uniformly continuous. -/
@[fun_prop]
theorem UniformContinuous.iterate (T : Y → Y) (n : ℕ) (h : UniformContinuous T) :
    UniformContinuous T^[n] := by
  induction n with
  | zero => exact uniformContinuous_id
  | succ n hn => exact Function.iterate_succ _ _ ▸ UniformContinuous.comp hn h

theorem Filter.HasBasis.uniformContinuous_iff {ι'} {p : ι → Prop}
    {s : ι → SetRel X X} (ha : (𝓤 X).HasBasis p s) {q : ι' → Prop} {t : ι' → Set (Y × Y)}
    (hb : (𝓤 Y).HasBasis q t) {f : X → Y} :
    UniformContinuous f ↔ ∀ i, q i → ∃ j, p j ∧ ∀ x y, (x, y) ∈ s j → (f x, f y) ∈ t i :=
  (ha.tendsto_iff hb).trans <| by simp only [Prod.forall]

theorem Filter.HasBasis.uniformContinuousOn_iff {ι'} {p : ι → Prop}
    {s : ι → SetRel X X} (ha : (𝓤 X).HasBasis p s) {q : ι' → Prop} {t : ι' → Set (Y × Y)}
    (hb : (𝓤 Y).HasBasis q t) {f : X → Y} {S : Set X} :
    UniformContinuousOn f S ↔
      ∀ i, q i → ∃ j, p j ∧ ∀ x, x ∈ S → ∀ y, y ∈ S → (x, y) ∈ s j → (f x, f y) ∈ t i :=
  ((ha.inf_principal (S ×ˢ S)).tendsto_iff hb).trans <| by
    simp_rw [Prod.forall, Set.inter_comm (s _), forall_mem_comm, mem_inter_iff, mem_prod, and_imp]

/-- A map `f : X → Y` between uniform spaces is called _uniform inducing_ if the uniformity filter
on `X` is the pullback of the uniformity filter on `Y` under `Prod.map f f`. If `X` is a separated
space, then this implies that `f` is injective, hence it is a `IsUniformEmbedding`. -/
@[mk_iff, fun_prop]
structure IsUniformInducing (f : X → Y) : Prop where
  /-- The uniformity filter on the domain is the pullback of the uniformity filter on the codomain
  under `Prod.map f f`. -/
  comap_uniformity : comap (fun x : X × X ↦ (f x.1, f x.2)) (𝓤 Y) = 𝓤 X

/-- A map `f : X → Y` between uniform spaces is a _uniform embedding_ if it is uniform inducing and
injective. If `X` is a separated space, then the latter assumption follows from the former. -/
@[mk_iff, fun_prop]
structure IsUniformEmbedding (f : X → Y) : Prop extends IsUniformInducing f where
  /-- A uniform embedding is injective. -/
  injective : Function.Injective f

lemma IsUniformEmbedding.isUniformInducing {f : X → Y} (hf : IsUniformEmbedding f) :
    IsUniformInducing f :=
  hf.toIsUniformInducing

end UniformSpace
