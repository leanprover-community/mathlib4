/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Defs.Induced

/-!
# Ordering on topologies and (co)induced topologies

Topologies on a fixed type `α` are ordered, by reverse inclusion.  That is, for topologies `t₁` and
`t₂` on `α`, we write `t₁ ≤ t₂` if every set open in `t₂` is also open in `t₁`.  (One also calls
`t₁` _finer_ than `t₂`, and `t₂` _coarser_ than `t₁`.)

Any function `f : α → β` induces

* `TopologicalSpace.induced f : TopologicalSpace β → TopologicalSpace α`;
* `TopologicalSpace.coinduced f : TopologicalSpace α → TopologicalSpace β`.

Continuity, the ordering on topologies and (co)induced topologies are related as follows:

* The identity map `(α, t₁) → (α, t₂)` is continuous iff `t₁ ≤ t₂`.
* A map `f : (α, t) → (β, u)` is continuous
  * iff `t ≤ TopologicalSpace.induced f u` (`continuous_iff_le_induced`)
  * iff `TopologicalSpace.coinduced f t ≤ u` (`continuous_iff_coinduced_le`).

Topologies on `α` form a complete lattice, with `⊥` the discrete topology and `⊤` the indiscrete
topology.

For a function `f : α → β`, `(TopologicalSpace.coinduced f, TopologicalSpace.induced f)` is a Galois
connection between topologies on `α` and topologies on `β`.

## Implementation notes

There is a Galois insertion between topologies on `α` (with the inclusion ordering) and all
collections of sets in `α`. The complete lattice structure on topologies on `α` is defined as the
reverse of the one obtained via this Galois insertion. More precisely, we use the corresponding
Galois coinsertion between topologies on `α` (with the reversed inclusion ordering) and collections
of sets in `α` (with the reversed inclusion ordering).

## Tags

finer, coarser, induced topology, coinduced topology
-/

@[expose] public section

open Function Set Filter

open scoped Topology

universe u v w

namespace TopologicalSpace

variable {α : Type u}

/-- The open sets of the least topology containing a collection of basic sets. -/
inductive GenerateOpen (g : Set (Set α)) : Set α → Prop
  | basic : ∀ s ∈ g, GenerateOpen g s
  | univ : GenerateOpen g univ
  | inter : ∀ s t, GenerateOpen g s → GenerateOpen g t → GenerateOpen g (s ∩ t)
  | sUnion : ∀ S : Set (Set α), (∀ s ∈ S, GenerateOpen g s) → GenerateOpen g (⋃₀ S)

/-- The smallest topological space containing the collection `g` of basic sets -/
@[instance_reducible]
def generateFrom (g : Set (Set α)) : TopologicalSpace α where
  IsOpen := GenerateOpen g
  isOpen_univ := GenerateOpen.univ
  isOpen_inter := GenerateOpen.inter
  isOpen_sUnion := GenerateOpen.sUnion

theorem isOpen_generateFrom_of_mem {g : Set (Set α)} {s : Set α} (hs : s ∈ g) :
    IsOpen[generateFrom g] s :=
  GenerateOpen.basic s hs

theorem nhds_generateFrom {g : Set (Set α)} {a : α} :
    @nhds α (generateFrom g) a = ⨅ s ∈ { s | a ∈ s ∧ s ∈ g }, 𝓟 s := by
  let := generateFrom g
  rw [nhds_def]
  refine le_antisymm (biInf_mono fun s ⟨as, sg⟩ => ⟨as, .basic _ sg⟩) <| le_iInf₂ ?_
  rintro s ⟨ha, hs⟩
  induction hs with
  | basic _ hs => exact iInf₂_le _ ⟨ha, hs⟩
  | univ => exact le_top.trans_eq principal_univ.symm
  | inter _ _ _ _ hs ht => exact (le_inf (hs ha.1) (ht ha.2)).trans_eq inf_principal
  | sUnion _ _ hS =>
    let ⟨t, htS, hat⟩ := ha
    exact (hS t htS hat).trans (principal_mono.2 <| subset_sUnion_of_mem htS)

lemma tendsto_nhds_generateFrom_iff {β : Type*} {m : α → β} {f : Filter α} {g : Set (Set β)}
    {b : β} : Tendsto m f (@nhds β (generateFrom g) b) ↔ ∀ s ∈ g, b ∈ s → m ⁻¹' s ∈ f := by
  simp only [nhds_generateFrom, @forall_comm (b ∈ _), tendsto_iInf, mem_ofPred_eq, and_imp,
    tendsto_principal]; rfl

/-- Construct a topology on α given the filter of neighborhoods of each point of α. -/
@[instance_reducible]
protected def mkOfNhds (n : α → Filter α) : TopologicalSpace α where
  IsOpen s := ∀ a ∈ s, s ∈ n a
  isOpen_univ _ _ := univ_mem
  isOpen_inter := fun _s _t hs ht x ⟨hxs, hxt⟩ => inter_mem (hs x hxs) (ht x hxt)
  isOpen_sUnion := fun _s hs _a ⟨x, hx, hxa⟩ =>
    mem_of_superset (hs x hx _ hxa) (subset_sUnion_of_mem hx)

theorem nhds_mkOfNhds_of_hasBasis {n : α → Filter α} {ι : α → Sort*} {p : ∀ a, ι a → Prop}
    {s : ∀ a, ι a → Set α} (hb : ∀ a, (n a).HasBasis (p a) (s a))
    (hpure : ∀ a i, p a i → a ∈ s a i) (hopen : ∀ a i, p a i → ∀ᶠ x in n a, s a i ∈ n x) (a : α) :
    @nhds α (.mkOfNhds n) a = n a := by
  let t : TopologicalSpace α := .mkOfNhds n
  apply le_antisymm
  · intro U hU
    replace hpure : pure ≤ n := fun x ↦ (hb x).ge_iff.2 (hpure x)
    refine mem_nhds_iff.2 ⟨{x | U ∈ n x}, fun x hx ↦ hpure x hx, fun x hx ↦ ?_, hU⟩
    rcases (hb x).mem_iff.1 hx with ⟨i, hpi, hi⟩
    exact (hopen x i hpi).mono fun y ↦ by gcongr
  · exact (nhds_basis_opens a).ge_iff.2 fun U ⟨haU, hUo⟩ ↦ hUo a haU

theorem nhds_mkOfNhds (n : α → Filter α) (a : α) (h₀ : pure ≤ n)
    (h₁ : ∀ a, ∀ s ∈ n a, ∀ᶠ y in n a, s ∈ n y) :
    @nhds α (TopologicalSpace.mkOfNhds n) a = n a :=
  nhds_mkOfNhds_of_hasBasis (fun a ↦ (n a).basis_sets) h₀ h₁ _

theorem nhds_mkOfNhds_single [DecidableEq α] {a₀ : α} {l : Filter α} (h : pure a₀ ≤ l) (b : α) :
    @nhds α (TopologicalSpace.mkOfNhds (update pure a₀ l)) b =
      (update pure a₀ l : α → Filter α) b := by
  refine nhds_mkOfNhds _ _ (le_update_iff.mpr ⟨h, fun _ _ => le_rfl⟩) fun a s hs => ?_
  rcases eq_or_ne a a₀ with (rfl | ha)
  · filter_upwards [hs] with b hb
    rcases eq_or_ne b a with (rfl | hb)
    · exact hs
    · rwa [update_of_ne hb]
  · simpa only [update_of_ne ha, mem_pure, eventually_pure] using hs

theorem nhds_mkOfNhds_filterBasis (B : α → FilterBasis α) (a : α) (h₀ : ∀ x, ∀ n ∈ B x, x ∈ n)
    (h₁ : ∀ x, ∀ n ∈ B x, ∃ n₁ ∈ B x, ∀ x' ∈ n₁, ∃ n₂ ∈ B x', n₂ ⊆ n) :
    @nhds α (TopologicalSpace.mkOfNhds fun x => (B x).filter) a = (B a).filter :=
  nhds_mkOfNhds_of_hasBasis (fun a ↦ (B a).hasBasis) h₀ h₁ a

section Lattice

variable {X : Type u}

/-- The ordering on topologies on the type `X`. `t ≤ s` if every set open in `s` is also open in `t`
(`t` is finer than `s`). -/
instance : PartialOrder (TopologicalSpace X) :=
  { PartialOrder.lift (fun t => OrderDual.toDual IsOpen[t]) (fun _ _ => TopologicalSpace.ext) with
    le := fun s t => ∀ U, IsOpen[t] U → IsOpen[s] U }

protected theorem le_def {X} {t s : TopologicalSpace X} : t ≤ s ↔ IsOpen[s] ≤ IsOpen[t] :=
  Iff.rfl

theorem le_generateFrom_iff_subset_isOpen {g : Set (Set X)} {t : TopologicalSpace X} :
    t ≤ generateFrom g ↔ g ⊆ { s | IsOpen[t] s } :=
  ⟨fun ht s hs => ht _ <| .basic s hs, fun hg _s hs =>
    hs.recOn (fun _ h => hg h) isOpen_univ (fun _ _ _ _ => IsOpen.inter) fun _ _ => isOpen_sUnion⟩

/-- If `s` equals the collection of open sets in the topology it generates, then `s` defines a
topology. -/
@[instance_reducible]
protected def mkOfClosure (s : Set (Set X)) (hs : { u | GenerateOpen s u } = s) :
    TopologicalSpace X where
  IsOpen u := u ∈ s
  isOpen_univ := hs ▸ TopologicalSpace.GenerateOpen.univ
  isOpen_inter := hs ▸ TopologicalSpace.GenerateOpen.inter
  isOpen_sUnion := hs ▸ TopologicalSpace.GenerateOpen.sUnion

theorem mkOfClosure_sets {s : Set (Set X)} {hs : {u | GenerateOpen s u} = s} :
    TopologicalSpace.mkOfClosure s hs = generateFrom s :=
  TopologicalSpace.ext (by ext U; exact Set.ext_iff.mp hs.symm U)

theorem gc_generateFrom (X) :
    GaloisConnection (fun t : TopologicalSpace X => OrderDual.toDual { s | IsOpen[t] s })
      (generateFrom ∘ OrderDual.ofDual) := fun _ _ =>
  le_generateFrom_iff_subset_isOpen.symm

/-- The Galois coinsertion between `TopologicalSpace X` and `(Set (Set X))ᵒᵈ` whose lower part sends
  a topology to its collection of open subsets, and whose upper part sends a collection of subsets
  of `X` to the topology they generate. -/
def gciGenerateFrom (X : Type*) :
    GaloisCoinsertion (fun t : TopologicalSpace X => OrderDual.toDual { s | IsOpen[t] s })
      (generateFrom ∘ OrderDual.ofDual) where
  gc := gc_generateFrom X
  u_l_le _ s hs := TopologicalSpace.GenerateOpen.basic s hs
  choice g hg := TopologicalSpace.mkOfClosure g
    (Subset.antisymm hg <| le_generateFrom_iff_subset_isOpen.1 le_rfl)
  choice_eq _ _ := mkOfClosure_sets

/-- Topologies on `X` form a complete lattice, with `⊥` the discrete topology
  and `⊤` the indiscrete topology. The infimum of a collection of topologies
  is the topology generated by all their open sets, while the supremum is the
  topology whose open sets are those sets open in every member of the collection. -/
instance : CompleteLattice (TopologicalSpace X) := (gciGenerateFrom X).liftCompleteLattice

@[mono, gcongr]
theorem generateFrom_anti {X} {g₁ g₂ : Set (Set X)} (h : g₁ ⊆ g₂) :
    generateFrom g₂ ≤ generateFrom g₁ :=
  (gc_generateFrom _).monotone_u h

theorem generateFrom_setOfPred_isOpen (t : TopologicalSpace X) :
    generateFrom { s | IsOpen[t] s } = t :=
  (gciGenerateFrom X).u_l_eq t

@[deprecated (since := "2026-07-09")]
alias generateFrom_setOf_isOpen := generateFrom_setOfPred_isOpen

theorem leftInverse_generateFrom :
    LeftInverse generateFrom fun t : TopologicalSpace X => { s | IsOpen[t] s } :=
  (gciGenerateFrom X).leftInverse_u_l

theorem generateFrom_surjective : Surjective (generateFrom : Set (Set X) → TopologicalSpace X) :=
  (gciGenerateFrom X).u_surjective

theorem setOfPred_isOpen_injective : Injective fun t : TopologicalSpace X => { s | IsOpen[t] s } :=
  (gciGenerateFrom X).l_injective

@[deprecated (since := "2026-07-09")] alias setOf_isOpen_injective := setOfPred_isOpen_injective

end Lattice

end TopologicalSpace

section Lattice

variable {X : Type*} {t t₁ t₂ : TopologicalSpace X} {s : Set X}

theorem IsOpen.mono (hs : IsOpen[t₂] s) (h : t₁ ≤ t₂) : IsOpen[t₁] s := h s hs

theorem IsClosed.mono (hs : IsClosed[t₂] s) (h : t₁ ≤ t₂) : IsClosed[t₁] s :=
  (@isOpen_compl_iff X s t₁).mp <| hs.isOpen_compl.mono h

theorem closure.mono (h : t₁ ≤ t₂) : closure[t₁] s ⊆ closure[t₂] s :=
  @closure_minimal _ t₁ s (@closure _ t₂ s) subset_closure (IsClosed.mono isClosed_closure h)

theorem isOpen_implies_isOpen_iff : (∀ s, IsOpen[t₁] s → IsOpen[t₂] s) ↔ t₂ ≤ t₁ :=
  Iff.rfl

theorem nhds_mono {t₁ t₂ : TopologicalSpace X} {a : X} (h : t₁ ≤ t₂) :
    @nhds X t₁ a ≤ @nhds X t₂ a :=
  le_nhds_iff.2 fun s ha hs => @IsOpen.mem_nhds X t₁ a s (hs.mono h) ha

theorem le_of_nhds_le_nhds (h : ∀ x, @nhds X t₁ x ≤ @nhds X t₂ x) : t₁ ≤ t₂ := fun s => by
  rw [@isOpen_iff_mem_nhds _ t₁, @isOpen_iff_mem_nhds _ t₂]
  exact fun hs a ha => h _ (hs _ ha)

theorem le_iff_nhds {X : Type*} (t t' : TopologicalSpace X) :
    t ≤ t' ↔ ∀ x, @nhds X t x ≤ @nhds X t' x :=
  ⟨fun h _ => nhds_mono h, le_of_nhds_le_nhds⟩

section nontriviality

/--
A topological space is indiscrete if the only open sets are the empty set and the whole space,
that is that its topology equals the indiscrete topology `⊤`.

This can also go by the name "trivial topology" or "codiscrete topology".
-/
@[pibase topology P000129]
class IndiscreteTopology (X) [TopologicalSpace X] where
  eq_top (X) : ‹TopologicalSpace X› = ⊤

instance : @IndiscreteTopology X ⊤ := @IndiscreteTopology.mk _ ⊤ rfl

theorem indiscreteTopology_iff_eq_top : IndiscreteTopology X ↔ ‹TopologicalSpace X› = ⊤ :=
  ⟨@IndiscreteTopology.eq_top _ _, IndiscreteTopology.mk⟩

@[deprecated (since := "2026-12-26")] alias indiscreteTopology_iff := indiscreteTopology_iff_eq_top

/-- A topological space is nontrivial if it is not the indiscrete topology. -/
class NontrivialTopology (X) [TopologicalSpace X] where
  ne_top (X) : ‹TopologicalSpace X› ≠ ⊤

theorem nontrivialTopology_iff_ne_top : NontrivialTopology X ↔ ‹TopologicalSpace X› ≠ ⊤ :=
  ⟨@NontrivialTopology.ne_top _ _, NontrivialTopology.mk⟩

@[deprecated (since := "2026-12-26")] alias nontrivialTopology_iff := nontrivialTopology_iff_ne_top

theorem TopologicalSpace.indiscrete_or_nontrivial (X) [TopologicalSpace X] :
    IndiscreteTopology X ∨ NontrivialTopology X :=
  (eq_or_ne ‹TopologicalSpace X› ⊤).imp .mk .mk

@[simp, push]
theorem TopologicalSpace.not_indiscrete_iff [TopologicalSpace X] :
    ¬IndiscreteTopology X ↔ NontrivialTopology X :=
  ⟨fun h => ⟨fun x => h ⟨x⟩⟩, fun h x => h.ne_top x.eq_top⟩

@[simp, push]
theorem TopologicalSpace.not_nontrivial_iff [TopologicalSpace X] :
    ¬NontrivialTopology X ↔ IndiscreteTopology X :=
  TopologicalSpace.not_indiscrete_iff.not_right.symm

end nontriviality

/-- The only open sets in the indiscrete topology are the empty set and the whole space. -/
theorem IndiscreteTopology.isOpen_iff [IndiscreteTopology X] (U : Set X) :
    IsOpen U ↔ U = ∅ ∨ U = univ := by
  cases IndiscreteTopology.eq_top X
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | basic _ h => exact False.elim h
    | univ => exact .inr rfl
    | inter _ _ _ _ h₁ h₂ =>
      rcases h₁ with (rfl | rfl) <;> rcases h₂ with (rfl | rfl) <;> simp
    | sUnion _ _ ih => exact sUnion_mem_empty_univ ih
  · rintro (rfl | rfl)
    exacts [@isOpen_empty _ ⊤, @isOpen_univ _ ⊤]

theorem TopologicalSpace.isOpen_top_iff {X} (U : Set X) : IsOpen[⊤] U ↔ U = ∅ ∨ U = univ :=
  letI : TopologicalSpace X := ⊤; IndiscreteTopology.isOpen_iff _

theorem IndiscreteTopology.isClosed_iff [IndiscreteTopology X] (C : Set X) :
    IsClosed C ↔ C = ∅ ∨ C = Set.univ := by
  simp [← isOpen_compl_iff, IndiscreteTopology.isOpen_iff, Or.comm]

theorem dense_indiscrete [IndiscreteTopology X] {s : Set X} (h : s.Nonempty) : Dense s := by
  simp [dense_iff_inter_open, IndiscreteTopology.isOpen_iff, h]

theorem closure_indiscrete [IndiscreteTopology X] {s : Set X} (h : s.Nonempty) :
    closure s = Set.univ := Dense.closure_eq (dense_indiscrete h)

/-- Every function to the indiscrete topology is continuous -/
@[fun_prop]
theorem continuous_of_indiscreteTopology {β} [TopologicalSpace β] [IndiscreteTopology β]
    {f : X → β} : Continuous f where
  isOpen_preimage := by simp [IndiscreteTopology.isOpen_iff]

theorem nhds_indiscrete [TopologicalSpace X] [IndiscreteTopology X] (a : X) :
    nhds a = ⊤ := by
  rw [← top_le_iff, le_nhds_iff]
  simp [IndiscreteTopology.isOpen_iff, or_imp]

@[deprecated (since := "2026-12-26")]
alias IndiscreteTopology.nhds_eq := nhds_indiscrete

theorem nhds_top {a : X} : @nhds X ⊤ a = ⊤ :=
  letI : TopologicalSpace X := ⊤; nhds_indiscrete _

theorem indiscreteTopology_iff_nhds [TopologicalSpace X] :
    IndiscreteTopology X ↔ ∀ a : X, nhds a = ⊤ := by
  refine ⟨@nhds_indiscrete _ _, fun h => ⟨?_⟩⟩
  rw [← top_le_iff, le_iff_nhds]
  simp [h]

theorem indiscreteTopology_of_le {t₁ t₂ : TopologicalSpace X} (h : t₁ ≤ t₂)
    (ht₁ : @IndiscreteTopology X t₁) : @IndiscreteTopology X t₂ := by
  rw [indiscreteTopology_iff_eq_top, ← top_le_iff] at ht₁ ⊢
  exact ht₁.trans h

theorem IndiscreteTopology.of_continuous_surjective
    {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [IndiscreteTopology X] {f : X → Y}
    (hc : Continuous f) (hsurj : Surjective f) : IndiscreteTopology Y :=
  indiscreteTopology_iff_nhds.2 (hsurj.forall.2 fun x => top_le_iff.1 <|
    hc.continuousAt.trans' (by simp [nhds_indiscrete, hsurj.range_eq]))

theorem nontrivialTopology_of_le {t₁ t₂ : TopologicalSpace X} (h : t₁ ≤ t₂)
    (ht₂ : @NontrivialTopology X t₂) : @NontrivialTopology X t₁ := by
  rw [nontrivialTopology_iff_ne_top, ← lt_top_iff_ne_top] at ht₂ ⊢
  exact h.trans_lt ht₂

/-- A topological space is discrete if every set is open, that is,
  its topology equals the discrete topology `⊥`. -/
@[pibase topology P000052]
class DiscreteTopology (X : Type*) [t : TopologicalSpace X] : Prop where
  /-- The `TopologicalSpace` structure on a type with discrete topology is equal to `⊥`. -/
  eq_bot : t = ⊥

theorem discreteTopology_bot (α : Type*) : @DiscreteTopology α ⊥ :=
  @DiscreteTopology.mk α ⊥ rfl

section DiscreteTopology

variable [TopologicalSpace X] [DiscreteTopology X] {Y : Type*}

@[simp]
theorem isOpen_discrete (s : Set X) : IsOpen s := (@DiscreteTopology.eq_bot X _).symm ▸ trivial

@[simp] theorem isClosed_discrete (s : Set X) : IsClosed s := ⟨isOpen_discrete _⟩

theorem closure_discrete (s : Set X) : closure s = s := (isClosed_discrete _).closure_eq

@[simp] theorem dense_discrete {s : Set X} : Dense s ↔ s = univ := by simp [dense_iff_closure_eq]

@[simp]
theorem denseRange_discrete {ι : Type*} {f : ι → X} : DenseRange f ↔ Surjective f := by
  rw [DenseRange, dense_discrete, range_eq_univ]

@[nontriviality, continuity, fun_prop]
theorem continuous_of_discreteTopology [TopologicalSpace Y] {f : X → Y} : Continuous f :=
  continuous_def.2 fun _ _ => isOpen_discrete _

/-- A function to a discrete topological space is continuous if and only if the preimage of every
singleton is open. -/
theorem continuous_discrete_rng {X} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y]
    {f : X → Y} : Continuous f ↔ ∀ b : Y, IsOpen (f ⁻¹' {b}) :=
  ⟨fun h _ => (isOpen_discrete _).preimage h, fun h => ⟨fun s _ => by
    rw [← biUnion_of_singleton s, preimage_iUnion₂]
    exact isOpen_biUnion fun _ _ => h _⟩⟩

@[simp]
theorem nhds_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X] : @nhds X _ = pure :=
  le_antisymm (fun _ s hs => (isOpen_discrete s).mem_nhds hs) pure_le_nhds

theorem mem_nhds_discrete {x : X} {s : Set X} :
    s ∈ 𝓝 x ↔ x ∈ s := by rw [nhds_discrete, mem_pure]

end DiscreteTopology

theorem eq_bot_of_singletons_open {t : TopologicalSpace X} (h : ∀ x, IsOpen[t] {x}) : t = ⊥ :=
  bot_unique fun s _ => biUnion_of_singleton s ▸ isOpen_biUnion fun x _ => h x

theorem discreteTopology_iff_eq_bot : @DiscreteTopology X t ↔ t = ⊥ :=
  ⟨@DiscreteTopology.eq_bot X t, DiscreteTopology.mk⟩

theorem discreteTopology_iff_forall_isOpen [TopologicalSpace X] :
    DiscreteTopology X ↔ ∀ s : Set X, IsOpen s :=
  ⟨@isOpen_discrete _ _, fun h ↦ ⟨eq_bot_of_singletons_open fun _ ↦ h _⟩⟩

theorem discreteTopology_iff_forall_isClosed [TopologicalSpace X] :
    DiscreteTopology X ↔ ∀ s : Set X, IsClosed s :=
  discreteTopology_iff_forall_isOpen.trans <| compl_surjective.forall.trans <| forall_congr' fun _ ↦
    isOpen_compl_iff

theorem discreteTopology_iff_isOpen_singleton [TopologicalSpace X] :
    DiscreteTopology X ↔ (∀ a : X, IsOpen ({a} : Set X)) :=
  ⟨fun _ _ ↦ isOpen_discrete _, fun h ↦ ⟨eq_bot_of_singletons_open h⟩⟩

theorem discreteTopology_iff_singleton_mem_nhds [TopologicalSpace X] :
    DiscreteTopology X ↔ ∀ x : X, {x} ∈ 𝓝 x := by
  simp only [discreteTopology_iff_isOpen_singleton,
    isOpen_iff_mem_nhds, mem_singleton_iff, forall_eq]

/-- This lemma characterizes discrete topological spaces as those whose singletons are
neighbourhoods. -/
theorem discreteTopology_iff_nhds [TopologicalSpace X] :
    DiscreteTopology X ↔ ∀ x : X, 𝓝 x = pure x := by
  simp only [discreteTopology_iff_singleton_mem_nhds]
  apply forall_congr' (fun x ↦ ?_)
  simp [le_antisymm_iff, pure_le_nhds x]

theorem discreteTopology_iff_nhds_ne [TopologicalSpace X] :
    DiscreteTopology X ↔ ∀ x : X, 𝓝[≠] x = ⊥ := by
  simp only [discreteTopology_iff_singleton_mem_nhds, nhdsWithin, inf_principal_eq_bot, compl_compl]

theorem discreteTopology_of_le {t₁ t₂ : TopologicalSpace X} (h : t₁ ≤ t₂)
    (ht₂ : @DiscreteTopology X t₂) : @DiscreteTopology X t₁ := by
  rw [discreteTopology_iff_eq_bot, ← le_bot_iff] at ht₂ ⊢
  exact h.trans ht₂

/--
If the codomain of a continuous injective function has discrete topology,
then so does the domain.

See also `Topology.IsEmbedding.discreteTopology` for an important special case.
-/
theorem DiscreteTopology.of_continuous_injective
    {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y] {f : X → Y}
    (hc : Continuous f) (hinj : Injective f) : DiscreteTopology X :=
  discreteTopology_iff_forall_isOpen.2 fun s ↦
    hinj.preimage_image s ▸ (isOpen_discrete _).preimage hc

end Lattice

section GaloisConnection

variable {X Y Z : Type*}

theorem isOpen_induced_iff [t : TopologicalSpace Y] {s : Set X} {f : X → Y} :
    IsOpen[t.induced f] s ↔ ∃ t, IsOpen t ∧ f ⁻¹' t = s :=
  Iff.rfl

theorem isClosed_induced_iff [t : TopologicalSpace Y] {s : Set X} {f : X → Y} :
    IsClosed[t.induced f] s ↔ ∃ t, IsClosed t ∧ f ⁻¹' t = s := by
  let := t.induced f
  simp only [← isOpen_compl_iff, isOpen_induced_iff]
  exact compl_surjective.exists.trans (by simp only [preimage_compl, compl_inj_iff])

theorem isOpen_coinduced {t : TopologicalSpace X} {s : Set Y} {f : X → Y} :
    IsOpen[t.coinduced f] s ↔ IsOpen (f ⁻¹' s) :=
  Iff.rfl

theorem isClosed_coinduced {t : TopologicalSpace X} {s : Set Y} {f : X → Y} :
    IsClosed[t.coinduced f] s ↔ IsClosed (f ⁻¹' s) := by
  simp only [← isOpen_compl_iff, isOpen_coinduced (f := f), preimage_compl]

theorem preimage_nhds_coinduced [TopologicalSpace X] {π : X → Y} {s : Set Y} {a : X}
    (hs : s ∈ @nhds Y (TopologicalSpace.coinduced π ‹_›) (π a)) : π ⁻¹' s ∈ 𝓝 a := by
  let := TopologicalSpace.coinduced π ‹_›
  rcases mem_nhds_iff.mp hs with ⟨V, hVs, V_op, mem_V⟩
  exact mem_nhds_iff.mpr ⟨π ⁻¹' V, Set.preimage_mono hVs, V_op, mem_V⟩

variable {t t₁ t₂ : TopologicalSpace X} {t' : TopologicalSpace Y} {f : X → Y} {g : Y → X}

theorem Continuous.coinduced_le (h : Continuous[t, t'] f) : t.coinduced f ≤ t' :=
  (@continuous_def X Y t t').1 h

theorem coinduced_le_iff_le_induced {f : X → Y} {tα : TopologicalSpace X}
    {tβ : TopologicalSpace Y} : tα.coinduced f ≤ tβ ↔ tα ≤ tβ.induced f :=
  ⟨fun h _s ⟨_t, ht, hst⟩ => hst ▸ h _ ht, fun h s hs => h _ ⟨s, hs, rfl⟩⟩

theorem Continuous.le_induced (h : Continuous[t, t'] f) : t ≤ t'.induced f :=
  coinduced_le_iff_le_induced.1 h.coinduced_le

theorem gc_coinduced_induced (f : X → Y) :
    GaloisConnection (TopologicalSpace.coinduced f) (TopologicalSpace.induced f) := fun _ _ =>
  coinduced_le_iff_le_induced

@[gcongr]
theorem induced_mono (h : t₁ ≤ t₂) : t₁.induced g ≤ t₂.induced g :=
  (gc_coinduced_induced g).monotone_u h

@[gcongr]
theorem coinduced_mono (h : t₁ ≤ t₂) : t₁.coinduced f ≤ t₂.coinduced f :=
  (gc_coinduced_induced f).monotone_l h

@[simp]
theorem induced_top : (⊤ : TopologicalSpace X).induced g = ⊤ :=
  (gc_coinduced_induced g).u_top

@[simp]
theorem induced_inf : (t₁ ⊓ t₂).induced g = t₁.induced g ⊓ t₂.induced g :=
  (gc_coinduced_induced g).u_inf

@[simp]
theorem induced_iInf {ι : Sort w} {t : ι → TopologicalSpace X} :
    (⨅ i, t i).induced g = ⨅ i, (t i).induced g :=
  (gc_coinduced_induced g).u_iInf

@[simp]
theorem induced_sInf {s : Set (TopologicalSpace X)} :
    TopologicalSpace.induced g (sInf s) = sInf (TopologicalSpace.induced g '' s) := by
  rw [sInf_eq_iInf', sInf_image', induced_iInf]

@[simp]
theorem coinduced_bot : (⊥ : TopologicalSpace X).coinduced f = ⊥ :=
  (gc_coinduced_induced f).l_bot

@[simp]
theorem coinduced_sup : (t₁ ⊔ t₂).coinduced f = t₁.coinduced f ⊔ t₂.coinduced f :=
  (gc_coinduced_induced f).l_sup

@[simp]
theorem coinduced_iSup {ι : Sort w} {t : ι → TopologicalSpace X} :
    (⨆ i, t i).coinduced f = ⨆ i, (t i).coinduced f :=
  (gc_coinduced_induced f).l_iSup

@[simp]
theorem coinduced_sSup {s : Set (TopologicalSpace X)} :
    TopologicalSpace.coinduced f (sSup s) = sSup ((TopologicalSpace.coinduced f) '' s) := by
  rw [sSup_eq_iSup', sSup_image', coinduced_iSup]

theorem induced_id [t : TopologicalSpace X] : t.induced id = t :=
  TopologicalSpace.ext <|
    funext fun s => propext ⟨fun ⟨_, hs, h⟩ => h ▸ hs, fun hs => ⟨s, hs, rfl⟩⟩

theorem induced_fun_id {t : TopologicalSpace X} : t.induced (·) = t := induced_id

theorem induced_compose {tγ : TopologicalSpace Z} {f : X → Y} {g : Y → Z} :
    (tγ.induced g).induced f = tγ.induced (g ∘ f) :=
  TopologicalSpace.ext <|
    funext fun _ => propext
      ⟨fun ⟨_, ⟨s, hs, h₂⟩, h₁⟩ => h₁ ▸ h₂ ▸ ⟨s, hs, rfl⟩,
        fun ⟨s, hs, h⟩ => ⟨preimage g s, ⟨s, hs, rfl⟩, h ▸ rfl⟩⟩

theorem induced_const [t : TopologicalSpace X] {x : X} : (t.induced fun _ : Y => x) = ⊤ :=
  le_antisymm le_top (@continuous_const Y X ⊤ t x).le_induced

theorem coinduced_id [t : TopologicalSpace X] : t.coinduced id = t :=
  TopologicalSpace.ext rfl

theorem coinduced_compose [tα : TopologicalSpace X] {f : X → Y} {g : Y → Z} :
    (tα.coinduced f).coinduced g = tα.coinduced (g ∘ f) :=
  TopologicalSpace.ext rfl

theorem Equiv.induced_symm {α β : Type*} (e : α ≃ β) :
    TopologicalSpace.induced e.symm = TopologicalSpace.coinduced e := by
  ext t U
  rw [isOpen_induced_iff, isOpen_coinduced]
  simp only [e.symm.preimage_eq_iff_eq_image, exists_eq_right, Equiv.image_symm_eq_preimage]

theorem Equiv.coinduced_symm {α β : Type*} (e : α ≃ β) :
    TopologicalSpace.coinduced e.symm = TopologicalSpace.induced e :=
  e.symm.induced_symm.symm

lemma WithTopology.topology_eq_induced {X : Type*} (t : TopologicalSpace X) :
    instTopologicalSpace X t = .induced ofTopology t :=
  congr($((WithTopology.equiv X t).coinduced_symm) t)

end GaloisConnection

-- constructions using the complete lattice structure
section Constructions

open TopologicalSpace

variable {X : Type u} {Y : Type v}

instance inhabitedTopologicalSpace {α : Type u} : Inhabited (TopologicalSpace α) :=
  ⟨⊥⟩

instance (priority := 100) Subsingleton.uniqueTopologicalSpace [Subsingleton X] :
    Unique (TopologicalSpace X) where
  default := ⊥
  uniq t :=
    eq_bot_of_singletons_open fun x =>
      Subsingleton.set_cases (@isOpen_empty _ t) (@isOpen_univ _ t) ({x} : Set X)

instance (priority := 100) Subsingleton.discreteTopology [t : TopologicalSpace X] [Subsingleton X] :
    DiscreteTopology X :=
  ⟨Unique.eq_default t⟩

instance [TopologicalSpace X] [Subsingleton X] : IndiscreteTopology X where
  eq_top := Subsingleton.elim _ _

variable (X) in
lemma Nontrivial.of_nontrivialTopology [TopologicalSpace X] [h : NontrivialTopology X] :
    Nontrivial X := by contrapose! h; infer_instance

instance : TopologicalSpace Empty := ⊥
instance : DiscreteTopology Empty := ⟨rfl⟩
instance : IndiscreteTopology Empty := inferInstance

instance : TopologicalSpace PEmpty := ⊥
instance : DiscreteTopology PEmpty := ⟨rfl⟩
instance : IndiscreteTopology PEmpty := inferInstance

instance : TopologicalSpace PUnit := ⊥
instance : DiscreteTopology PUnit := ⟨rfl⟩
instance : IndiscreteTopology PUnit := inferInstance

instance : TopologicalSpace Bool := ⊥
instance : DiscreteTopology Bool := ⟨rfl⟩

instance : TopologicalSpace ℕ := ⊥
instance : DiscreteTopology ℕ := ⟨rfl⟩

instance : TopologicalSpace ℤ := ⊥
instance : DiscreteTopology ℤ := ⟨rfl⟩

instance {n} : TopologicalSpace (Fin n) := ⊥
instance {n} : DiscreteTopology (Fin n) := ⟨rfl⟩

/-- A copy of a type equipped with the discrete topology. -/
abbrev WithDiscreteTopology (α : Type*) := WithTopology α ⊥

instance : DiscreteTopology (WithDiscreteTopology X) where
  eq_bot := coinduced_bot

instance : IndiscreteTopology (WithTopology X ⊤) where
  eq_top := by rw [WithTopology.topology_eq_induced, induced_top]

protected theorem WithTopology.nontrivialTopology_iff {t : TopologicalSpace X} :
    NontrivialTopology (WithTopology X t) ↔ t ≠ ⊤ := by
  simp_rw [nontrivialTopology_iff_ne_top, topology_eq_induced, ne_eq, not_iff_not]
  constructor
  · intro h
    simpa [induced_compose, comp_def, induced_fun_id] using congr(induced (toTopology t) $h)
  · simp +contextual

lemma Nat.cast_continuous {R : Type*} [NatCast R] [TopologicalSpace R] :
    Continuous (Nat.cast (R := R)) :=
  continuous_of_discreteTopology

lemma Int.cast_continuous {R : Type*} [IntCast R] [TopologicalSpace R] :
    Continuous (Int.cast (R := R)) :=
  continuous_of_discreteTopology

instance sierpinskiSpace : TopologicalSpace Prop :=
  generateFrom {{True}}

/-- See also `continuous_of_discreteTopology`, which works for `IsEmpty X`. -/
theorem continuous_empty_function [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty Y]
    (f : X → Y) : Continuous f :=
  letI := Function.isEmpty f
  continuous_of_discreteTopology

theorem le_generateFrom {t : TopologicalSpace X} {g : Set (Set X)} (h : ∀ s ∈ g, IsOpen s) :
    t ≤ generateFrom g :=
  le_generateFrom_iff_subset_isOpen.2 h

theorem induced_generateFrom_eq {X Y} {b : Set (Set Y)} {f : X → Y} :
    (generateFrom b).induced f = generateFrom (preimage f '' b) :=
  le_antisymm (le_generateFrom <| forall_mem_image.2 fun s hs => ⟨s, GenerateOpen.basic _ hs, rfl⟩)
    (coinduced_le_iff_le_induced.1 <| le_generateFrom fun _s hs => .basic _ (mem_image_of_mem _ hs))

theorem le_induced_generateFrom {X Y} [t : TopologicalSpace X] {b : Set (Set Y)} {f : X → Y}
    (h : ∀ a : Set Y, a ∈ b → IsOpen (f ⁻¹' a)) : t ≤ induced f (generateFrom b) := by
  rw [induced_generateFrom_eq]
  apply le_generateFrom
  simp only [mem_image, and_imp, forall_apply_eq_imp_iff₂, exists_imp]
  exact h

lemma generateFrom_insert_of_generateOpen {α : Type*} {s : Set (Set α)} {t : Set α}
    (ht : GenerateOpen s t) : generateFrom (insert t s) = generateFrom s := by
  refine le_antisymm (generateFrom_anti <| subset_insert t s) (le_generateFrom ?_)
  rintro t (rfl | h)
  · exact ht
  · exact isOpen_generateFrom_of_mem h

@[simp]
lemma generateFrom_insert_univ {α : Type*} {s : Set (Set α)} :
    generateFrom (insert univ s) = generateFrom s :=
  generateFrom_insert_of_generateOpen .univ

@[simp]
lemma generateFrom_insert_empty {α : Type*} {s : Set (Set α)} :
    generateFrom (insert ∅ s) = generateFrom s := by
  rw [← sUnion_empty]
  exact generateFrom_insert_of_generateOpen (.sUnion ∅ (fun s_1 a ↦ False.elim a))

/-- This construction is left adjoint to the operation sending a topology on `X`
  to its neighborhood filter at a fixed point `a : X`. -/
@[instance_reducible]
def nhdsAdjoint (a : X) (f : Filter X) : TopologicalSpace X where
  IsOpen s := a ∈ s → s ∈ f
  isOpen_univ _ := univ_mem
  isOpen_inter := fun _s _t hs ht ⟨has, hat⟩ => inter_mem (hs has) (ht hat)
  isOpen_sUnion := fun _k hk ⟨u, hu, hau⟩ => mem_of_superset (hk u hu hau) (subset_sUnion_of_mem hu)

theorem gc_nhds (a : X) : GaloisConnection (nhdsAdjoint a) fun t => @nhds X t a := fun f t => by
  rw [le_nhds_iff]
  exact ⟨fun H s hs has => H _ has hs, fun H s has hs => H _ hs has⟩

theorem isOpen_singleton_nhdsAdjoint {α : Type*} {a b : α} (f : Filter α) (hb : b ≠ a) :
    IsOpen[nhdsAdjoint a f] {b} := fun h ↦
  absurd h hb.symm

theorem nhds_nhdsAdjoint_same (a : X) (f : Filter X) :
    @nhds X (nhdsAdjoint a f) a = pure a ⊔ f := by
  let _ := nhdsAdjoint a f
  apply le_antisymm
  · rintro t ⟨hat : a ∈ t, htf : t ∈ f⟩
    exact IsOpen.mem_nhds (fun _ ↦ htf) hat
  · exact sup_le (pure_le_nhds _) ((gc_nhds a).le_u_l f)

theorem nhds_nhdsAdjoint_of_ne {a b : X} (f : Filter X) (h : b ≠ a) :
    @nhds X (nhdsAdjoint a f) b = pure b :=
  let _ := nhdsAdjoint a f
  (isOpen_singleton_iff_nhds_eq_pure _).1 <| isOpen_singleton_nhdsAdjoint f h

theorem nhds_nhdsAdjoint [DecidableEq X] (a : X) (f : Filter X) :
    @nhds X (nhdsAdjoint a f) = update pure a (pure a ⊔ f) :=
  eq_update_iff.2 ⟨nhds_nhdsAdjoint_same .., fun _ ↦ nhds_nhdsAdjoint_of_ne _⟩

theorem le_nhdsAdjoint_iff' {a : X} {f : Filter X} {t : TopologicalSpace X} :
    t ≤ nhdsAdjoint a f ↔ @nhds X t a ≤ pure a ⊔ f ∧ ∀ b ≠ a, @nhds X t b = pure b := by
  classical
  simp_rw [le_iff_nhds, nhds_nhdsAdjoint, forall_update_iff, (pure_le_nhds _).ge_iff_eq']

theorem le_nhdsAdjoint_iff {X : Type*} (a : X) (f : Filter X) (t : TopologicalSpace X) :
    t ≤ nhdsAdjoint a f ↔ @nhds X t a ≤ pure a ⊔ f ∧ ∀ b ≠ a, IsOpen[t] {b} := by
  simp only [le_nhdsAdjoint_iff', @isOpen_singleton_iff_nhds_eq_pure X t]

theorem nhds_iInf {ι : Sort*} {t : ι → TopologicalSpace X} {a : X} :
    @nhds X (iInf t) a = ⨅ i, @nhds X (t i) a :=
  (gc_nhds a).u_iInf

theorem nhds_sInf {s : Set (TopologicalSpace X)} {a : X} :
    @nhds X (sInf s) a = ⨅ t ∈ s, @nhds X t a :=
  (gc_nhds a).u_sInf

-- Porting note: type error without `b₁ := t₁`
theorem nhds_inf {t₁ t₂ : TopologicalSpace X} {a : X} :
    @nhds X (t₁ ⊓ t₂) a = @nhds X t₁ a ⊓ @nhds X t₂ a :=
  (gc_nhds a).u_inf (b₁ := t₁)

theorem isOpen_sup {t₁ t₂ : TopologicalSpace X} {s : Set X} :
    IsOpen[t₁ ⊔ t₂] s ↔ IsOpen[t₁] s ∧ IsOpen[t₂] s :=
  Iff.rfl

theorem clusterPt_of_indiscreteTopology [TopologicalSpace X] [IndiscreteTopology X]
    {x : X} {f : Filter X} [f.NeBot] : ClusterPt x f := by
  simpa [ClusterPt, nhds_indiscrete]

/--
In the indiscrete topology no points are separable.

The corresponding `bot` lemma is handled more generally by `inseparable_iff_eq`.
-/
@[simp]
theorem Inseparable.all [TopologicalSpace X] [IndiscreteTopology X] (x y : X) :
    Inseparable x y :=
  (nhds_indiscrete _).trans (nhds_indiscrete _).symm

theorem IndiscreteTopology.of_forall_inseparable [TopologicalSpace X]
    (h : ∀ x y : X, Inseparable x y) : IndiscreteTopology X where
  eq_top := ext_nhds fun x => nhds_top ▸ top_unique fun _ hs a => mem_of_mem_nhds <| h x a ▸ hs

theorem TopologicalSpace.indiscrete_iff_forall_inseparable {t : TopologicalSpace X} :
    IndiscreteTopology X ↔ (∀ x y : X, Inseparable x y) where
  mp _ := Inseparable.all
  mpr := .of_forall_inseparable

theorem TopologicalSpace.nontrivial_iff_exists_not_inseparable {t : TopologicalSpace X} :
    NontrivialTopology X ↔ ∃ x y : X, ¬Inseparable x y := by
  simpa using indiscrete_iff_forall_inseparable.not

alias ⟨NontrivialTopology.exists_not_inseparable, NontrivialTopology.of_exists_not_inseparable⟩ :=
  TopologicalSpace.nontrivial_iff_exists_not_inseparable

open TopologicalSpace

variable {Z : Type*} {f : X → Y} {ι : Sort*}

theorem continuous_iff_coinduced_le {t₁ : TopologicalSpace X} {t₂ : TopologicalSpace Y} :
    Continuous[t₁, t₂] f ↔ coinduced f t₁ ≤ t₂ :=
  continuous_def

theorem continuous_iff_le_induced {t₁ : TopologicalSpace X} {t₂ : TopologicalSpace Y} :
    Continuous[t₁, t₂] f ↔ t₁ ≤ induced f t₂ :=
  Iff.trans continuous_iff_coinduced_le (gc_coinduced_induced f _ _)

lemma continuous_generateFrom_iff {t : TopologicalSpace X} {b : Set (Set Y)} :
    Continuous[t, generateFrom b] f ↔ ∀ s ∈ b, IsOpen (f ⁻¹' s) := by
  rw [continuous_iff_coinduced_le, le_generateFrom_iff_subset_isOpen]
  simp only [isOpen_coinduced, subset_def, mem_ofPred_eq]

@[continuity, fun_prop]
theorem continuous_induced_dom {t : TopologicalSpace Y} : Continuous[induced f t, t] f :=
  continuous_iff_le_induced.2 le_rfl

theorem continuous_induced_rng {g : Z → X} {t₂ : TopologicalSpace Y} {t₁ : TopologicalSpace Z} :
    Continuous[t₁, induced f t₂] g ↔ Continuous[t₁, t₂] (f ∘ g) := by
  simp only [continuous_iff_le_induced, induced_compose]

theorem continuous_coinduced_rng {t : TopologicalSpace X} :
    Continuous[t, coinduced f t] f :=
  continuous_iff_coinduced_le.2 le_rfl

theorem continuous_coinduced_dom {g : Y → Z} {t₁ : TopologicalSpace X} {t₂ : TopologicalSpace Z} :
    Continuous[coinduced f t₁, t₂] g ↔ Continuous[t₁, t₂] (g ∘ f) := by
  simp only [continuous_iff_coinduced_le, coinduced_compose]

theorem continuous_le_dom {t₁ t₂ : TopologicalSpace X} {t₃ : TopologicalSpace Y} (h₁ : t₂ ≤ t₁)
    (h₂ : Continuous[t₁, t₃] f) : Continuous[t₂, t₃] f := by
  rw [continuous_iff_le_induced] at h₂ ⊢
  exact le_trans h₁ h₂

theorem continuous_le_rng {t₁ : TopologicalSpace X} {t₂ t₃ : TopologicalSpace Y} (h₁ : t₂ ≤ t₃)
    (h₂ : Continuous[t₁, t₂] f) : Continuous[t₁, t₃] f := by
  rw [continuous_iff_coinduced_le] at h₂ ⊢
  exact le_trans h₂ h₁

theorem continuous_sup_dom {t₁ t₂ : TopologicalSpace X} {t₃ : TopologicalSpace Y} :
    Continuous[t₁ ⊔ t₂, t₃] f ↔ Continuous[t₁, t₃] f ∧ Continuous[t₂, t₃] f := by
  simp only [continuous_iff_le_induced, sup_le_iff]

theorem continuous_sup_rng_left {t₁ : TopologicalSpace X} {t₃ t₂ : TopologicalSpace Y} :
    Continuous[t₁, t₂] f → Continuous[t₁, t₂ ⊔ t₃] f :=
  continuous_le_rng le_sup_left

theorem continuous_sup_rng_right {t₁ : TopologicalSpace X} {t₃ t₂ : TopologicalSpace Y} :
    Continuous[t₁, t₃] f → Continuous[t₁, t₂ ⊔ t₃] f :=
  continuous_le_rng le_sup_right

theorem continuous_sSup_dom {T : Set (TopologicalSpace X)} {t₂ : TopologicalSpace Y} :
    Continuous[sSup T, t₂] f ↔ ∀ t ∈ T, Continuous[t, t₂] f := by
  simp only [continuous_iff_le_induced, sSup_le_iff]

theorem continuous_sSup_rng {t₁ : TopologicalSpace X} {t₂ : Set (TopologicalSpace Y)}
    {t : TopologicalSpace Y} (h₁ : t ∈ t₂) (hf : Continuous[t₁, t] f) :
    Continuous[t₁, sSup t₂] f :=
  continuous_iff_coinduced_le.2 <| le_sSup_of_le h₁ <| continuous_iff_coinduced_le.1 hf

theorem continuous_iSup_dom {t₁ : ι → TopologicalSpace X} {t₂ : TopologicalSpace Y} :
    Continuous[iSup t₁, t₂] f ↔ ∀ i, Continuous[t₁ i, t₂] f := by
  simp only [continuous_iff_le_induced, iSup_le_iff]

theorem continuous_iSup_rng {t₁ : TopologicalSpace X} {t₂ : ι → TopologicalSpace Y} {i : ι}
    (h : Continuous[t₁, t₂ i] f) : Continuous[t₁, iSup t₂] f :=
  continuous_sSup_rng ⟨i, rfl⟩ h

theorem continuous_inf_rng {t₁ : TopologicalSpace X} {t₂ t₃ : TopologicalSpace Y} :
    Continuous[t₁, t₂ ⊓ t₃] f ↔ Continuous[t₁, t₂] f ∧ Continuous[t₁, t₃] f := by
  simp only [continuous_iff_coinduced_le, le_inf_iff]

theorem continuous_inf_dom_left {t₁ t₂ : TopologicalSpace X} {t₃ : TopologicalSpace Y} :
    Continuous[t₁, t₃] f → Continuous[t₁ ⊓ t₂, t₃] f :=
  continuous_le_dom inf_le_left

theorem continuous_inf_dom_right {t₁ t₂ : TopologicalSpace X} {t₃ : TopologicalSpace Y} :
    Continuous[t₂, t₃] f → Continuous[t₁ ⊓ t₂, t₃] f :=
  continuous_le_dom inf_le_right

theorem continuous_sInf_dom {t₁ : Set (TopologicalSpace X)} {t₂ : TopologicalSpace Y}
    {t : TopologicalSpace X} (h₁ : t ∈ t₁) :
    Continuous[t, t₂] f → Continuous[sInf t₁, t₂] f :=
  continuous_le_dom <| sInf_le h₁

theorem continuous_sInf_rng {t₁ : TopologicalSpace X} {T : Set (TopologicalSpace Y)} :
    Continuous[t₁, sInf T] f ↔ ∀ t ∈ T, Continuous[t₁, t] f := by
  simp only [continuous_iff_coinduced_le, le_sInf_iff]

theorem continuous_iInf_dom {t₁ : ι → TopologicalSpace X} {t₂ : TopologicalSpace Y} {i : ι} :
    Continuous[t₁ i, t₂] f → Continuous[iInf t₁, t₂] f :=
  continuous_le_dom <| iInf_le _ _

theorem continuous_iInf_rng {t₁ : TopologicalSpace X} {t₂ : ι → TopologicalSpace Y} :
    Continuous[t₁, iInf t₂] f ↔ ∀ i, Continuous[t₁, t₂ i] f := by
  simp only [continuous_iff_coinduced_le, le_iInf_iff]

@[continuity, fun_prop]
theorem continuous_bot {t : TopologicalSpace Y} : Continuous[⊥, t] f :=
  continuous_iff_le_induced.2 bot_le

@[continuity, fun_prop]
theorem continuous_top {t : TopologicalSpace X} : Continuous[t, ⊤] f :=
  continuous_iff_coinduced_le.2 le_top

theorem continuous_id_iff_le {t t' : TopologicalSpace X} : Continuous[t, t'] id ↔ t ≤ t' :=
  @continuous_def _ _ t t' id

theorem continuous_id_of_le {t t' : TopologicalSpace X} (h : t ≤ t') : Continuous[t, t'] id :=
  continuous_id_iff_le.2 h

-- 𝓝 in the induced topology
theorem mem_nhds_induced [T : TopologicalSpace X] (f : Y → X) (a : Y) (s : Set Y) :
    s ∈ @nhds Y (TopologicalSpace.induced f T) a ↔ ∃ u ∈ 𝓝 (f a), f ⁻¹' u ⊆ s := by
  let := T.induced f
  simp_rw [mem_nhds_iff, isOpen_induced_iff]
  constructor
  · rintro ⟨u, usub, ⟨v, openv, rfl⟩, au⟩
    exact ⟨v, ⟨v, Subset.rfl, openv, au⟩, usub⟩
  · rintro ⟨u, ⟨v, vsubu, openv, amem⟩, finvsub⟩
    exact ⟨f ⁻¹' v, (Set.preimage_mono vsubu).trans finvsub, ⟨⟨v, openv, rfl⟩, amem⟩⟩

theorem nhds_induced [T : TopologicalSpace X] (f : Y → X) (a : Y) :
    @nhds Y (TopologicalSpace.induced f T) a = comap f (𝓝 (f a)) := by
  ext s
  rw [mem_nhds_induced, mem_comap]

theorem induced_iff_nhds_eq [tα : TopologicalSpace X] [tβ : TopologicalSpace Y] (f : Y → X) :
    tβ = tα.induced f ↔ ∀ b, 𝓝 b = comap f (𝓝 <| f b) := by
  simp only [ext_iff_nhds, nhds_induced]

theorem map_nhds_induced_of_surjective [T : TopologicalSpace X] {f : Y → X} (hf : Surjective f)
    (a : Y) : map f (@nhds Y (TopologicalSpace.induced f T) a) = 𝓝 (f a) := by
  rw [nhds_induced, map_comap_of_surjective hf]

theorem continuous_nhdsAdjoint_dom [TopologicalSpace Y] {f : X → Y} {a : X} {l : Filter X} :
    Continuous[nhdsAdjoint a l, _] f ↔ Tendsto f l (𝓝 (f a)) := by
  simp_rw [continuous_iff_le_induced, gc_nhds _ _, nhds_induced, tendsto_iff_comap]

theorem coinduced_nhdsAdjoint (f : X → Y) (a : X) (l : Filter X) :
    coinduced f (nhdsAdjoint a l) = nhdsAdjoint (f a) (map f l) :=
  eq_of_forall_ge_iff fun _ ↦ by
    rw [gc_nhds, ← continuous_iff_coinduced_le, continuous_nhdsAdjoint_dom, Tendsto]

end Constructions

section Induced

open TopologicalSpace

variable {α : Type*} {X : Type*}
variable [t : TopologicalSpace X] {f : α → X}

theorem isOpen_induced_eq {s : Set α} :
    IsOpen[induced f t] s ↔ s ∈ preimage f '' { s | IsOpen s } :=
  Iff.rfl

theorem isOpen_induced {s : Set X} (h : IsOpen s) : IsOpen[induced f t] (f ⁻¹' s) :=
  ⟨s, h, rfl⟩

theorem isClosed_induced {s : Set X} (h : IsClosed s) : IsClosed[induced f t] (f ⁻¹' s) := by
  simp_rw [← isOpen_compl_iff]
  exact isOpen_induced h.isOpen_compl

theorem map_nhds_induced_eq (a : α) : map f (@nhds α (induced f t) a) = 𝓝[range f] f a := by
  rw [nhds_induced, Filter.map_comap, nhdsWithin]

theorem map_nhds_induced_of_mem {a : α} (h : range f ∈ 𝓝 (f a)) :
    map f (@nhds α (induced f t) a) = 𝓝 (f a) := by rw [nhds_induced, Filter.map_comap_of_mem h]

theorem closure_induced {f : α → X} {a : α} {s : Set α} :
    a ∈ @closure α (t.induced f) s ↔ f a ∈ closure (f '' s) := by
  simp only [mem_closure_iff_frequently, nhds_induced, frequently_comap, mem_image, and_comm]

theorem isClosed_induced_iff' {f : α → X} {s : Set α} :
    IsClosed[t.induced f] s ↔ ∀ a, f a ∈ closure (f '' s) → a ∈ s := by
  simp only [← closure_subset_iff_isClosed, subset_def, closure_induced]

end Induced

section Sierpinski

variable {X : Type*}

@[simp]
theorem isOpen_singleton_true : IsOpen ({True} : Set Prop) :=
  TopologicalSpace.GenerateOpen.basic _ (mem_singleton_self _)

@[simp]
theorem nhds_true : 𝓝 True = pure True :=
  le_antisymm (le_pure_iff.2 <| isOpen_singleton_true.mem_nhds <| mem_singleton_self _)
    (pure_le_nhds _)

@[simp]
theorem nhds_false : 𝓝 False = ⊤ :=
  TopologicalSpace.nhds_generateFrom.trans <| by simp [@and_comm (_ ∈ _)]

theorem tendsto_nhds_true {l : Filter X} {p : X → Prop} :
    Tendsto p l (𝓝 True) ↔ ∀ᶠ x in l, p x := by simp

theorem tendsto_nhds_Prop {l : Filter X} {p : X → Prop} {q : Prop} :
    Tendsto p l (𝓝 q) ↔ (q → ∀ᶠ x in l, p x) := by
  by_cases q <;> simp [*]

variable [TopologicalSpace X]

theorem continuous_Prop {p : X → Prop} : Continuous p ↔ IsOpen { x | p x } := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_nhds_Prop, isOpen_iff_mem_nhds]; rfl

theorem isOpen_iff_continuous_mem {s : Set X} : IsOpen s ↔ Continuous (· ∈ s) :=
  continuous_Prop.symm

end Sierpinski

section iInf

open TopologicalSpace

variable {X : Type u} {ι : Sort v}

theorem generateFrom_union (a₁ a₂ : Set (Set X)) :
    generateFrom (a₁ ∪ a₂) = generateFrom a₁ ⊓ generateFrom a₂ :=
  (gc_generateFrom X).u_inf

theorem setOfPred_isOpen_sup (t₁ t₂ : TopologicalSpace X) :
    { s | IsOpen[t₁ ⊔ t₂] s } = { s | IsOpen[t₁] s } ∩ { s | IsOpen[t₂] s } :=
  rfl

@[deprecated (since := "2026-07-09")] alias setOf_isOpen_sup := setOfPred_isOpen_sup

theorem generateFrom_iUnion {f : ι → Set (Set X)} :
    generateFrom (⋃ i, f i) = ⨅ i, generateFrom (f i) :=
  (gc_generateFrom X).u_iInf

theorem setOfPred_isOpen_iSup {t : ι → TopologicalSpace X} :
    { s | IsOpen[⨆ i, t i] s } = ⋂ i, { s | IsOpen[t i] s } :=
  (gc_generateFrom X).l_iSup

@[deprecated (since := "2026-07-09")] alias setOf_isOpen_iSup := setOfPred_isOpen_iSup

theorem generateFrom_sUnion {S : Set (Set (Set X))} :
    generateFrom (⋃₀ S) = ⨅ s ∈ S, generateFrom s :=
  (gc_generateFrom X).u_sInf

theorem setOfPred_isOpen_sSup {T : Set (TopologicalSpace X)} :
    { s | IsOpen[sSup T] s } = ⋂ t ∈ T, { s | IsOpen[t] s } :=
  (gc_generateFrom X).l_sSup

@[deprecated (since := "2026-07-09")] alias setOf_isOpen_sSup := setOfPred_isOpen_sSup

theorem generateFrom_union_isOpen (a b : TopologicalSpace X) :
    generateFrom ({ s | IsOpen[a] s } ∪ { s | IsOpen[b] s }) = a ⊓ b :=
  (gciGenerateFrom X).u_inf_l _ _

theorem generateFrom_iUnion_isOpen (f : ι → TopologicalSpace X) :
    generateFrom (⋃ i, { s | IsOpen[f i] s }) = ⨅ i, f i :=
  (gciGenerateFrom X).u_iInf_l _

theorem generateFrom_inter (a b : TopologicalSpace X) :
    generateFrom ({ s | IsOpen[a] s } ∩ { s | IsOpen[b] s }) = a ⊔ b :=
  (gciGenerateFrom X).u_sup_l _ _

theorem generateFrom_iInter (f : ι → TopologicalSpace X) :
    generateFrom (⋂ i, { s | IsOpen[f i] s }) = ⨆ i, f i :=
  (gciGenerateFrom X).u_iSup_l _

theorem generateFrom_iInter_of_generateFrom_eq_self (f : ι → Set (Set X))
    (hf : ∀ i, { s | IsOpen[generateFrom (f i)] s } = f i) :
    generateFrom (⋂ i, f i) = ⨆ i, generateFrom (f i) :=
  (gciGenerateFrom X).u_iSup_of_l_u_eq_self f hf

variable {t : ι → TopologicalSpace X}

theorem isOpen_iSup_iff {s : Set X} : IsOpen[⨆ i, t i] s ↔ ∀ i, IsOpen[t i] s :=
  show s ∈ {s | IsOpen[iSup t] s} ↔ s ∈ { x : Set X | ∀ i : ι, IsOpen[t i] x } by
    simp [setOfPred_isOpen_iSup]

theorem isOpen_sSup_iff {s : Set X} {T : Set (TopologicalSpace X)} :
    IsOpen[sSup T] s ↔ ∀ t ∈ T, IsOpen[t] s := by
  simp +instances only [sSup_eq_iSup, isOpen_iSup_iff]

theorem isClosed_iSup_iff {s : Set X} : IsClosed[⨆ i, t i] s ↔ ∀ i, IsClosed[t i] s := by
  simp only [← @isOpen_compl_iff _ _ (⨆ i, t i), ← @isOpen_compl_iff _ _ (t _), isOpen_iSup_iff]

theorem isClosed_sSup_iff {s : Set X} {T : Set (TopologicalSpace X)} :
    IsClosed[sSup T] s ↔ ∀ t ∈ T, IsClosed[t] s := by
  simp +instances only [sSup_eq_iSup, isClosed_iSup_iff]

end iInf
