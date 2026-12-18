/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Patrick Massot
-/
module

public import Mathlib.Order.Filter.SmallSets
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.UniformSpace.Defs

/-!
# Basic results on uniform spaces

Uniform spaces are a generalization of metric spaces and topological groups.

## Main definitions

In this file we define a complete lattice structure on the type `UniformSpace X`
of uniform structures on `X`, as well as the pullback (`UniformSpace.comap`) of uniform structures
coming from the pullback of filters.

## Notation

Localized in `Uniformity`, we have the notation `𝓤 X` for the uniformity on a uniform space `X`,
and `○` for composition of relations, seen as terms with type `Set (X × X)`.

## References

The formalization uses the books:

* {cite "bourbaki1966"}[N. Bourbaki, _General Topology_]
* {cite "james1999"}[I. M. James, _Topologies and Uniformities_]

But it makes a more systematic use of the filter library.
-/

@[expose] public section

open Set Filter

open scoped Topology SetRel Uniformity

universe u v ua ub uc ud

/-!
### Relations, seen as `SetRel X X`
-/

variable {X : Type ua} {Y : Type ub} {Z : Type uc} {W : Type ud} {ι : Sort*}

open scoped SetRel in
lemma IsOpen.relComp [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {s : SetRel X Y} {t : SetRel Y Z} (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ○ t) := by
  conv =>
    arg 1; equals ⋃ b, (fun p => (p.1, b)) ⁻¹' s ∩ (fun p => (b, p.2)) ⁻¹' t => ext ⟨_, _⟩; simp
  exact isOpen_iUnion fun a ↦ hs.preimage (by fun_prop) |>.inter <| ht.preimage (by fun_prop)

lemma IsOpen.relInv [TopologicalSpace X] [TopologicalSpace Y]
    {s : SetRel X Y} (hs : IsOpen s) : IsOpen s.inv :=
  hs.preimage continuous_swap

lemma IsOpen.relImage [TopologicalSpace X] [TopologicalSpace Y]
    {s : SetRel X Y} (hs : IsOpen s) {t : Set X} : IsOpen (s.image t) := by
  simp_rw [SetRel.image, ← exists_prop, Set.ofPred_exists]
  exact isOpen_biUnion fun _ _ => hs.preimage <| .prodMk_right _

lemma IsOpen.relPreimage [TopologicalSpace X] [TopologicalSpace Y]
    {s : SetRel X Y} (hs : IsOpen s) {t : Set Y} : IsOpen (s.preimage t) :=
  hs.relInv.relImage

lemma IsClosed.relInv [TopologicalSpace X] [TopologicalSpace Y]
    {s : SetRel X Y} (hs : IsClosed s) : IsClosed s.inv :=
  hs.preimage continuous_swap

lemma IsClosed.relImage_of_finite [TopologicalSpace X] [TopologicalSpace Y]
    {s : SetRel X Y} (hs : IsClosed s) {t : Set X} (ht : t.Finite) : IsClosed (s.image t) := by
  simp_rw [SetRel.image, ← exists_prop, Set.ofPred_exists]
  exact ht.isClosed_biUnion fun _ _ => hs.preimage <| .prodMk_right _

lemma IsClosed.relPreimage_of_finite [TopologicalSpace X] [TopologicalSpace Y]
    {s : SetRel X Y} (hs : IsClosed s) {t : Set Y} (ht : t.Finite) : IsClosed (s.preimage t) :=
  hs.relInv.relImage_of_finite ht

section UniformSpace

variable [UniformSpace X]

/-- If `s ∈ 𝓤 X`, then for any natural `n`, for a subset `t` of a sufficiently small set in `𝓤 X`,
we have `t ○ t ○ ... ○ t ⊆ s` (`n` compositions). -/
theorem eventually_uniformity_iterate_comp_subset {s : SetRel X X} (hs : s ∈ 𝓤 X) (n : ℕ) :
    ∀ᶠ t in (𝓤 X).smallSets, (t ○ ·)^[n] t ⊆ s := by
  suffices ∀ᶠ t in (𝓤 X).smallSets, t ⊆ s ∧ (t ○ ·)^[n] t ⊆ s from (eventually_and.1 this).2
  induction n generalizing s with
  | zero => simpa
  | succ _ ihn =>
    rcases comp_mem_uniformity_sets hs with ⟨t, htU, hts⟩
    refine (ihn htU).mono fun U hU => ?_
    rw [Function.iterate_succ_apply']
    have := isRefl_of_mem_uniformity htU
    exact ⟨hU.1.trans <| SetRel.left_subset_comp.trans hts,
     (SetRel.comp_subset_comp hU.1 hU.2).trans hts⟩

/-- If `s ∈ 𝓤 X`, then for a subset `t` of a sufficiently small set in `𝓤 X`,
we have `t ○ t ⊆ s`. -/
theorem eventually_uniformity_comp_subset {s : SetRel X X} (hs : s ∈ 𝓤 X) :
    ∀ᶠ t in (𝓤 X).smallSets, t ○ t ⊆ s :=
  eventually_uniformity_iterate_comp_subset hs 1

/-!
### Balls in uniform spaces
-/

namespace UniformSpace

lemma isOpen_ball (x : X) {V : SetRel X X} (hV : IsOpen V) : IsOpen (V.ball x) :=
  hV.preimage <| .prodMk_left _

lemma isClosed_ball (x : X) {V : SetRel X X} (hV : IsClosed V) : IsClosed (V.ball x) :=
  hV.preimage <| .prodMk_left _

/-!
### Neighborhoods in uniform spaces
-/

theorem hasBasis_nhds_prod (x y : X) :
    HasBasis (𝓝 (x, y)) (fun s => s ∈ 𝓤 X ∧ SetRel.IsSymm s)
      fun s => SetRel.ball s x ×ˢ SetRel.ball s y := by
  rw [nhds_prod_eq]
  apply (hasBasis_nhds x).prod_same_index (hasBasis_nhds y)
  rintro U V ⟨U_in, U_symm⟩ ⟨V_in, V_symm⟩
  exact ⟨U ∩ V, ⟨(𝓤 X).inter_sets U_in V_in, inferInstance⟩,
    SetRel.ball_mono inter_subset_left x, SetRel.ball_mono inter_subset_right y⟩

end UniformSpace

open UniformSpace

theorem nhds_eq_uniformity_prod {a b : X} :
    𝓝 (a, b) =
      (𝓤 X).lift' fun s : SetRel X X => s.ball a ×ˢ s.inv.ball b := by
  rw [nhds_prod_eq, nhds_nhds_eq_uniformity_uniformity_prod, lift_lift'_same_eq_lift']
  · exact fun s => monotone_const.set_prod fun _ _ h ↦ SetRel.ball_mono (SetRel.inv_mono h) b
  · exact fun t => Monotone.set_prod (fun _ _ h ↦ SetRel.ball_mono h a) monotone_const

theorem nhdset_of_mem_uniformity {d : SetRel X X} (s : SetRel X X) (hd : d ∈ 𝓤 X) :
    ∃ t : SetRel X X, IsOpen t ∧ s ⊆ t ∧
      t ⊆ { p | ∃ x y, (p.1, x) ∈ d ∧ (x, y) ∈ s ∧ (y, p.2) ∈ d } := by
  let cl_d := { p : X × X | ∃ x y, (p.1, x) ∈ d ∧ (x, y) ∈ s ∧ (y, p.2) ∈ d }
  have : ∀ p ∈ s, ∃ t, t ⊆ cl_d ∧ IsOpen t ∧ p ∈ t := fun ⟨x, y⟩ hp =>
    mem_nhds_iff.mp <|
      show cl_d ∈ 𝓝 (x, y) by
        rw [nhds_eq_uniformity_prod, mem_lift'_sets]
        · exact ⟨d, hd, fun ⟨a, b⟩ ⟨ha, hb⟩ => ⟨x, y, ha, hp, hb⟩⟩
        · exact fun _ _ h _ h' => ⟨h h'.1, h h'.2⟩
  choose t ht using this
  exact ⟨(⋃ p : X × X, ⋃ h : p ∈ s, t p h : SetRel X X),
    isOpen_iUnion fun p : X × X => isOpen_iUnion fun hp => (ht p hp).right.left,
    fun ⟨a, b⟩ hp => by
      simp only [mem_iUnion, Prod.exists]; exact ⟨a, b, hp, (ht (a, b) hp).right.right⟩,
    iUnion_subset fun p => iUnion_subset fun hp => (ht p hp).left⟩

/-- Entourages are neighborhoods of the diagonal. -/
theorem nhds_le_uniformity (x : X) : 𝓝 (x, x) ≤ 𝓤 X := by
  intro V V_in
  rcases comp_symm_mem_uniformity_sets V_in with ⟨w, w_in, w_symm, w_sub⟩
  have : SetRel.ball w x ×ˢ SetRel.ball w x ∈ 𝓝 (x, x) := by
    rw [nhds_prod_eq]
    have hw : SetRel.ball w x ∈ 𝓝 x := SetRel.ball_mem_nhds x w_in
    exact prod_mem_prod hw hw
  apply mem_of_superset this
  rintro ⟨u, v⟩ ⟨u_in, v_in⟩
  exact w_sub (SetRel.prodMk_mem_comp u_in (SetRel.symm w v_in))

/-- Entourages are neighborhoods of the diagonal. -/
theorem iSup_nhds_le_uniformity : ⨆ x : X, 𝓝 (x, x) ≤ 𝓤 X :=
  iSup_le nhds_le_uniformity

/-- Entourages are neighborhoods of the diagonal. -/
theorem nhdsSet_diagonal_le_uniformity : 𝓝ˢ (diagonal X) ≤ 𝓤 X :=
  (nhdsSet_diagonal X).trans_le iSup_nhds_le_uniformity

section

variable (X)

theorem UniformSpace.has_seq_basis [IsCountablyGenerated <| 𝓤 X] :
    ∃ V : ℕ → SetRel X X, HasAntitoneBasis (𝓤 X) V ∧ ∀ n, SetRel.IsSymm (V n) :=
  let ⟨U, hsym, hbasis⟩ := (@UniformSpace.hasBasis_symmetric X _).exists_antitone_subbasis
  ⟨U, hbasis, fun n => (hsym n).2⟩

end

/-!
### Closure and interior in uniform spaces
-/

theorem closure_eq_uniformity (s : Set <| X × X) :
    closure s = ⋂ V ∈ {V | V ∈ 𝓤 X ∧ SetRel.IsSymm V}, V ○ s ○ V := by
  ext ⟨x, y⟩
  simp +contextual only
    [mem_closure_iff_nhds_basis (UniformSpace.hasBasis_nhds_prod x y), mem_iInter, mem_ofPred_eq,
      and_imp, SetRel.mem_comp_comp, ← mem_inter_iff, inter_comm, Set.Nonempty, SetRel.inv_eq_self]

theorem uniformity_hasBasis_closed :
    HasBasis (𝓤 X) (fun V : SetRel X X => V ∈ 𝓤 X ∧ IsClosed V) id := by
  refine Filter.hasBasis_self.2 fun t h => ?_
  rcases comp_comp_symm_mem_uniformity_sets h with ⟨w, w_in, w_symm, r⟩
  refine ⟨closure w, mem_of_superset w_in subset_closure, isClosed_closure, ?_⟩
  refine Subset.trans ?_ r
  rw [closure_eq_uniformity]
  apply iInter_subset_of_subset
  apply iInter_subset
  exact ⟨w_in, w_symm⟩

theorem uniformity_eq_uniformity_closure : 𝓤 X = (𝓤 X).lift' closure :=
  Eq.symm <| uniformity_hasBasis_closed.lift'_closure_eq_self fun _ => And.right

theorem Filter.HasBasis.uniformity_closure {p : ι → Prop} {U : ι → SetRel X X}
    (h : (𝓤 X).HasBasis p U) : (𝓤 X).HasBasis p fun i => closure (U i) :=
  (@uniformity_eq_uniformity_closure X _).symm ▸ h.lift'_closure

/-- Closed entourages form a basis of the uniformity filter. -/
theorem uniformity_hasBasis_closure : HasBasis (𝓤 X) (fun V : SetRel X X => V ∈ 𝓤 X) closure :=
  (𝓤 X).basis_sets.uniformity_closure

theorem closure_eq_inter_uniformity {t : SetRel X X} : closure t = ⋂ d ∈ 𝓤 X, d ○ (t ○ d) :=
  calc
    closure t = ⋂ (V) (_ : V ∈ 𝓤 X ∧ SetRel.IsSymm V), V ○ t ○ V := closure_eq_uniformity t
    _ = ⋂ V ∈ 𝓤 X, V ○ t ○ V :=
      Eq.symm <| UniformSpace.hasBasis_symmetric.biInter_mem fun _ _ hV => by gcongr
    _ = ⋂ V ∈ 𝓤 X, V ○ (t ○ V) := by simp [SetRel.comp_assoc]

theorem uniformity_eq_uniformity_interior : 𝓤 X = (𝓤 X).lift' interior :=
  le_antisymm
    (le_iInf₂ fun d hd => by
      let ⟨s, hs, hs_comp⟩ := comp3_mem_uniformity hd
      let ⟨t, ht, hst, ht_comp⟩ := nhdset_of_mem_uniformity s hs
      have : s ⊆ interior d :=
        calc
          s ⊆ t := hst
          _ ⊆ interior d :=
            ht.subset_interior_iff.mpr fun x (hx : x ∈ t) =>
              let ⟨x, y, h₁, h₂, h₃⟩ := ht_comp hx
              hs_comp ⟨x, h₁, y, h₂, h₃⟩
      have : interior d ∈ 𝓤 X := by filter_upwards [hs] using this
      simp [this])
    fun _ hs => ((𝓤 X).lift' interior).sets_of_superset (mem_lift' hs) interior_subset

theorem interior_mem_uniformity {s : SetRel X X} (hs : s ∈ 𝓤 X) : interior s ∈ 𝓤 X := by
  rw [uniformity_eq_uniformity_interior]; exact mem_lift' hs

theorem mem_uniformity_isClosed {s : SetRel X X} (h : s ∈ 𝓤 X) : ∃ t ∈ 𝓤 X, IsClosed t ∧ t ⊆ s :=
  let ⟨t, ⟨ht_mem, htc⟩, hts⟩ := uniformity_hasBasis_closed.mem_iff.1 h
  ⟨t, ht_mem, htc, hts⟩

theorem isOpen_iff_isOpen_ball_subset {s : Set X} :
    IsOpen s ↔ ∀ x ∈ s, ∃ V ∈ 𝓤 X, IsOpen V ∧ SetRel.ball V x ⊆ s := by
  rw [isOpen_iff_ball_subset]
  constructor <;> intro h x hx
  · obtain ⟨V, hV, hV'⟩ := h x hx
    exact
      ⟨interior V, interior_mem_uniformity hV, isOpen_interior,
        (SetRel.ball_mono interior_subset x).trans hV'⟩
  · obtain ⟨V, hV, -, hV'⟩ := h x hx
    exact ⟨V, hV, hV'⟩

theorem closure_ball_subset {x : X} {V : SetRel X X} :
    closure (V.ball x) ⊆ SetRel.ball (closure V) x :=
  (Continuous.prodMk_left x).closure_preimage_subset V

/-- The uniform neighborhoods of all points of a dense set cover the whole space. -/
theorem Dense.biUnion_uniformity_ball {s : Set X} {U : SetRel X X} (hs : Dense s) (hU : U ∈ 𝓤 X) :
    ⋃ x ∈ s, U.ball x = univ := by
  refine iUnion₂_eq_univ_iff.2 fun y => ?_
  rcases hs.inter_nhds_nonempty (mem_nhds_left y hU) with ⟨x, hxs, hxy : (y, x) ∈ U⟩
  exact ⟨x, hxs, hxy⟩

/-- The uniform neighborhoods of all points of a dense indexed collection cover the whole space. -/
lemma DenseRange.iUnion_uniformity_ball {ι : Type*} {xs : ι → X}
    (xs_dense : DenseRange xs) {U : SetRel X X} (hU : U ∈ uniformity X) :
    ⋃ i, U.ball (xs i) = univ := by
  rw [← biUnion_range (f := xs) (g := fun x ↦ U.ball x)]
  exact Dense.biUnion_uniformity_ball xs_dense hU

/-!
### Uniformity bases
-/

/-- Open elements of `𝓤 X` form a basis of `𝓤 X`. -/
theorem uniformity_hasBasis_open : HasBasis (𝓤 X) (fun V : SetRel X X => V ∈ 𝓤 X ∧ IsOpen V) id :=
  hasBasis_self.2 fun s hs =>
    ⟨interior s, interior_mem_uniformity hs, isOpen_interior, interior_subset⟩

theorem Filter.HasBasis.mem_uniformity_iff {p : Y → Prop} {s : Y → SetRel X X}
    (h : (𝓤 X).HasBasis p s) {t : SetRel X X} :
    t ∈ 𝓤 X ↔ ∃ i, p i ∧ ∀ a b, (a, b) ∈ s i → (a, b) ∈ t :=
  h.mem_iff.trans <| by simp only [Prod.forall, subset_def]

/-- Open elements `s : SetRel X X` of `𝓤 X` such that `(x, y) ∈ s ↔ (y, x) ∈ s` form a basis
of `𝓤 X`. -/
theorem uniformity_hasBasis_open_symmetric :
    HasBasis (𝓤 X) (fun V : SetRel X X => V ∈ 𝓤 X ∧ IsOpen V ∧ SetRel.IsSymm V) id := by
  simp only [← and_assoc]
  refine uniformity_hasBasis_open.restrict fun s hs => ⟨SetRel.symmetrize s, ?_⟩
  exact
    ⟨⟨symmetrize_mem_uniformity hs.1, IsOpen.inter hs.2 (hs.2.preimage continuous_swap)⟩,
      inferInstance, SetRel.symmetrize_subset_self⟩

theorem comp_open_symm_mem_uniformity_sets {s : SetRel X X} (hs : s ∈ 𝓤 X) :
    ∃ t ∈ 𝓤 X, IsOpen t ∧ SetRel.IsSymm t ∧ t ○ t ⊆ s := by
  obtain ⟨t, ht₁, ht₂⟩ := comp_mem_uniformity_sets hs
  obtain ⟨u, ⟨hu₁, hu₂, hu₃⟩, hu₄ : u ⊆ t⟩ := uniformity_hasBasis_open_symmetric.mem_iff.mp ht₁
  exact ⟨u, hu₁, hu₂, hu₃, (SetRel.comp_subset_comp hu₄ hu₄).trans ht₂⟩

end UniformSpace

open uniformity

section Constructions

instance : PartialOrder (UniformSpace X) :=
  PartialOrder.lift (fun u => 𝓤[u]) fun _ _ => UniformSpace.ext

protected theorem UniformSpace.le_def {u₁ u₂ : UniformSpace X} : u₁ ≤ u₂ ↔ 𝓤[u₁] ≤ 𝓤[u₂] := Iff.rfl

set_option warn.classDefReducibility false in
/-- The finest uniformity coarser than a given filter `f : Filter (X × X)`. -/
def UniformSpace.generateFilter (f : Filter (X × X)) : UniformSpace X :=
  .ofCore
  { uniformity.sets := { U | ∃ seq : ℕ → Set (X × X), seq 0 = U ∧
      ∀ n, seq n ∈ f ⊔ map Prod.swap f ⊔ 𝓟 SetRel.id ∧ seq (n + 1) ○ seq (n + 1) ⊆ seq n }
    uniformity.univ_sets := ⟨fun _ => univ, by simp⟩
    uniformity.sets_of_superset := by
      rintro x y ⟨seq, rfl, hseq⟩ hxy
      refine ⟨fun n => Nat.casesOn n y (fun n => seq (n + 1)), rfl,
        fun n => Nat.casesOn n ⟨?_, ?_⟩ (fun n => hseq (n + 1))⟩
      · exact mem_of_superset (hseq 0).1 hxy
      · exact (hseq 0).2.trans hxy
    uniformity.inter_sets := by
      rintro x y ⟨seqx, rfl, hseqx⟩ ⟨seqy, rfl, hseqy⟩
      refine ⟨fun n => seqx n ∩ seqy n, rfl, fun n => ⟨?_, ?_⟩⟩
      · exact inter_mem (hseqx n).1 (hseqy n).1
      · apply subset_inter
        · exact subset_trans (SetRel.comp_subset_comp (by simp) (by simp)) (hseqx n).2
        · exact subset_trans (SetRel.comp_subset_comp (by simp) (by simp)) (hseqy n).2
    refl := by
      rintro U ⟨seq, rfl, hseq⟩
      exact (hseq 0).1.2
    symm := by
      rintro U ⟨seq, rfl, hseq⟩
      refine ⟨fun n => Prod.swap ⁻¹' seq n, rfl, fun n => ⟨?_, ?_⟩⟩
      · rw [← mem_map, map_sup, map_principal, image_swap_eq_preimage_swap, ← SetRel.inv,
          SetRel.inv_id, sup_comm f, map_sup, map_map, Prod.swap_swap_eq, map_id]
        exact (hseq n).1
      · beta_reduce
        rw [← SetRel.inv, ← SetRel.inv, ← SetRel.inv_comp]
        exact SetRel.inv_mono (hseq n).2
    comp := by
      rintro U ⟨seq, rfl, hseq⟩
      refine mem_of_superset ?_ (hseq 0).2
      apply mem_lift'
      exact ⟨fun n => seq (n + 1), rfl, fun n => hseq (n + 1)⟩ }

theorem UniformSpace.mem_uniformity_generateFilter {f : Filter (X × X)} {s : SetRel X X} :
    s ∈ 𝓤[generateFilter f] ↔ ∃ seq : ℕ → Set (X × X), seq 0 = s ∧
      ∀ n, seq n ∈ f ⊔ map Prod.swap f ⊔ 𝓟 SetRel.id ∧ seq (n + 1) ○ seq (n + 1) ⊆ seq n :=
  Iff.rfl

theorem UniformSpace.gc_generateFilter_uniformity :
    GaloisConnection (@generateFilter X) (@uniformity X) := by
  intro f u
  constructor
  · intro hu U hU
    obtain ⟨seq, rfl, hseq⟩ := hu hU
    exact (hseq 0).1.1.1
  · intro hf U hU
    choose desc hdesc using (@comp_mem_uniformity_sets X u)
    let seq (n : Nat) : 𝓤[u].sets :=
      Nat.rec n (zero := ⟨U, hU⟩) (succ := fun n ih => ⟨desc ih.property, (hdesc ih.property).1⟩)
    refine ⟨fun n => (seq n).val, rfl, fun n => ⟨?_, ?_⟩⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact hf (seq n).property
      · exact Filter.map_mono hf (uniformity_le_symm (seq n).property)
      · exact refl_le_uniformity (seq n).property
    · exact (hdesc (seq n).property).2

/-- Galois insertion between `generateFilter` and `uniformity`. -/
def UniformSpace.giGenerateFilter :
    GaloisInsertion (@generateFilter X) (@uniformity X) where
  choice f hf :=
    haveI hf : 𝓤[generateFilter f] = f :=
      le_antisymm hf (gc_generateFilter_uniformity.le_u_l f)
    .ofCore
    { uniformity := f
      refl := hf ▸ @refl_le_uniformity X (_)
      symm := hf ▸ @symm_le_uniformity X (_)
      comp := hf ▸ @comp_le_uniformity X (_) }
  gc := gc_generateFilter_uniformity
  le_l_u := by
    intro u
    rw [UniformSpace.le_def]
    exact gc_generateFilter_uniformity.le_u_l 𝓤[u]
  choice_eq f hf := UniformSpace.ext (le_antisymm (gc_generateFilter_uniformity.le_u_l f) hf)

instance : InfSet (UniformSpace X) :=
  ⟨fun s =>
    UniformSpace.ofCore
      { uniformity := ⨅ u ∈ s, 𝓤[u]
        refl := le_iInf fun u => le_iInf fun _ => u.toCore.refl
        symm := le_iInf₂ fun u hu =>
          le_trans (map_mono <| iInf_le_of_le _ <| iInf_le _ hu) u.symm
        comp := le_iInf₂ fun u hu =>
          le_trans (lift'_mono (iInf_le_of_le _ <| iInf_le _ hu) le_rfl) u.comp }⟩

protected theorem UniformSpace.sInf_le {tt : Set (UniformSpace X)} {t : UniformSpace X}
    (h : t ∈ tt) : sInf tt ≤ t :=
  show ⨅ u ∈ tt, 𝓤[u] ≤ 𝓤[t] from iInf₂_le t h

protected theorem UniformSpace.le_sInf {tt : Set (UniformSpace X)} {t : UniformSpace X}
    (h : ∀ t' ∈ tt, t ≤ t') : t ≤ sInf tt :=
  show 𝓤[t] ≤ ⨅ u ∈ tt, 𝓤[u] from le_iInf₂ h

protected theorem UniformSpace.isGLB_sInf {tt : Set (UniformSpace X)} : IsGLB tt (sInf tt) :=
  ⟨fun _ ↦ UniformSpace.sInf_le, fun _ ↦ UniformSpace.le_sInf⟩

instance : Top (UniformSpace X) :=
  ⟨@UniformSpace.mk X ⊤ ⊤ le_top le_top fun x ↦ by simp only [nhds_top, comap_top]⟩

instance : Bot (UniformSpace X) :=
  ⟨{  toTopologicalSpace := ⊥
      uniformity := 𝓟 SetRel.id
      symm := by simp [Tendsto, SetRel.id]
      comp := lift'_le (mem_principal_self _) <| principal_mono.2 (SetRel.id_comp _).subset
      nhds_eq_comap_uniformity := fun s => by
        let _ : TopologicalSpace X := ⊥; have := discreteTopology_bot X
        simp [SetRel.id] }⟩

instance : Min (UniformSpace X) :=
  ⟨fun u₁ u₂ =>
    { uniformity := 𝓤[u₁] ⊓ 𝓤[u₂]
      symm := u₁.symm.inf u₂.symm
      comp := (lift'_inf_le _ _ _).trans <| inf_le_inf u₁.comp u₂.comp
      toTopologicalSpace := u₁.toTopologicalSpace ⊓ u₂.toTopologicalSpace
      nhds_eq_comap_uniformity := fun _ ↦ by
        rw [@nhds_inf _ u₁.toTopologicalSpace _, @nhds_eq_comap_uniformity _ u₁,
          @nhds_eq_comap_uniformity _ u₂, comap_inf] }⟩

instance : CompleteLattice (UniformSpace X) where
  sup a b := sInf { x | a ≤ x ∧ b ≤ x }
  le_sup_left _ _ := UniformSpace.le_sInf fun _ ⟨h, _⟩ => h
  le_sup_right _ _ := UniformSpace.le_sInf fun _ ⟨_, h⟩ => h
  sup_le _ _ _ h₁ h₂ := UniformSpace.sInf_le ⟨h₁, h₂⟩
  inf := (· ⊓ ·)
  le_inf a _ _ h₁ h₂ := show a.uniformity ≤ _ from le_inf h₁ h₂
  inf_le_left a _ := show _ ≤ a.uniformity from inf_le_left
  inf_le_right _ b := show _ ≤ b.uniformity from inf_le_right
  le_top a := show a.uniformity ≤ ⊤ from le_top
  bot_le u := u.toCore.refl
  sSup tt := sInf { t | ∀ t' ∈ tt, t' ≤ t }
  isLUB_sSup _ := isGLB_upperBounds.mp UniformSpace.isGLB_sInf
  isGLB_sInf _ := UniformSpace.isGLB_sInf

theorem iInf_uniformity {ι : Sort*} {u : ι → UniformSpace X} : 𝓤[iInf u] = ⨅ i, 𝓤[u i] :=
  iInf_range

theorem inf_uniformity {u v : UniformSpace X} : 𝓤[u ⊓ v] = 𝓤[u] ⊓ 𝓤[v] := rfl

lemma bot_uniformity : 𝓤[(⊥ : UniformSpace X)] = 𝓟 SetRel.id := rfl

lemma top_uniformity : 𝓤[(⊤ : UniformSpace X)] = ⊤ := rfl

instance inhabitedUniformSpace : Inhabited (UniformSpace X) :=
  ⟨⊥⟩

instance inhabitedUniformSpaceCore : Inhabited (UniformSpace.Core X) :=
  ⟨@UniformSpace.toCore _ default⟩

instance [Subsingleton X] : Unique (UniformSpace X) where
  uniq u := bot_unique <| le_principal_iff.2 <| by
    rw [SetRel.id, ← diagonal, diagonal_eq_univ]; exact univ_mem

/-- Given `f : X → Y` and a uniformity `u` on `Y`, the inverse image of `u` under `f`
  is the inverse image in the filter sense of the induced function `X × X → Y × Y`.
  See {library_note}`reducible non-instances`. -/
abbrev UniformSpace.comap (f : X → Y) (u : UniformSpace Y) : UniformSpace X where
  uniformity := 𝓤[u].comap fun p : X × X => (f p.1, f p.2)
  symm := by
    simp only [tendsto_comap_iff]
    exact tendsto_swap_uniformity.comp tendsto_comap
  comp := le_trans
    (by
      rw [comap_lift'_eq, comap_lift'_eq2]
      · exact lift'_mono' fun s _ ⟨a₁, a₂⟩ ⟨x, h₁, h₂⟩ => ⟨f x, h₁, h₂⟩
      · exact monotone_id.relComp monotone_id)
    (comap_mono u.comp)
  toTopologicalSpace := u.toTopologicalSpace.induced f
  nhds_eq_comap_uniformity x := by
    simp only [nhds_induced, nhds_eq_comap_uniformity, comap_comap, Function.comp_def]

theorem uniformity_comap {_ : UniformSpace Y} (f : X → Y) :
    𝓤[UniformSpace.comap f ‹_›] = comap (Prod.map f f) (𝓤 Y) :=
  rfl

lemma ball_preimage {f : X → Y} {U : SetRel Y Y} {x : X} :
    SetRel.ball (Prod.map f f ⁻¹' U) x = f ⁻¹' U.ball (f x) := rfl

@[simp]
theorem UniformSpace.comap_id {α : Type*} : UniformSpace.comap (id : α → α) = id := by
  ext : 2
  rw [uniformity_comap, Prod.map_id, Filter.comap_id]

@[deprecated (since := "2026-10-13")] alias uniformSpace_comap_id := UniformSpace.comap_id

theorem UniformSpace.comap_comap {X Y Z} {uγ : UniformSpace Z} {f : X → Y} {g : Y → Z} :
    UniformSpace.comap (g ∘ f) uγ = UniformSpace.comap f (UniformSpace.comap g uγ) := by
  ext1
  simp only [uniformity_comap, Filter.comap_comap, Prod.map_comp_map]

theorem UniformSpace.comap_inf {X Z} {u₁ u₂ : UniformSpace Z} {f : X → Z} :
    (u₁ ⊓ u₂).comap f = u₁.comap f ⊓ u₂.comap f :=
  UniformSpace.ext Filter.comap_inf

theorem UniformSpace.comap_iInf {ι X Z} {u : ι → UniformSpace Z} {f : X → Z} :
    (⨅ i, u i).comap f = ⨅ i, (u i).comap f := by
  ext : 1
  simp [uniformity_comap, iInf_uniformity]

theorem UniformSpace.comap_monotone {X Z} {f : X → Z} :
    Monotone fun u : UniformSpace Z => u.comap f := fun _ _ hu =>
  Filter.comap_mono hu

@[deprecated (since := "2026-10-13")] alias UniformSpace.comap_mono := UniformSpace.comap_monotone

theorem uniformContinuous_iff_le_comap {X Y} {uα : UniformSpace X} {uβ : UniformSpace Y}
    {f : X → Y} : UniformContinuous f ↔ uα ≤ uβ.comap f :=
  Filter.map_le_iff_le_comap

theorem le_iff_uniformContinuous_id {u v : UniformSpace X} :
    u ≤ v ↔ @UniformContinuous _ _ u v id := by
  rw [uniformContinuous_iff_le_comap, UniformSpace.comap_id, id]

theorem uniformContinuous_comap {f : X → Y} [u : UniformSpace Y] :
    @UniformContinuous X Y (UniformSpace.comap f u) u f :=
  tendsto_comap

theorem uniformContinuous_comap' {f : Z → Y} {g : X → Z} [v : UniformSpace Y] [u : UniformSpace X]
    (h : UniformContinuous (f ∘ g)) : @UniformContinuous X Z u (UniformSpace.comap f v) g :=
  tendsto_comap_iff.2 h

set_option warn.classDefReducibility false in
/-- Given `f : X → Y` and a uniformity `u` on `X`, the image of `u` under `f`
is the finest uniformity on `Y` making the map `f` uniformly continuous.
You almost _never_ want to put this as an instance on a type,
and it does not always agree with the coinduced topology. -/
def UniformSpace.map (f : X → Y) (u : UniformSpace X) : UniformSpace Y :=
  UniformSpace.generateFilter (𝓤[u].map (Prod.map f f))

theorem UniformSpace.gc_map_comap (f : X → Y) :
    GaloisConnection (UniformSpace.map f) (UniformSpace.comap f) :=
  fun _ _ =>
    ((Filter.gc_map_comap (Prod.map f f)).compose
      gc_generateFilter_uniformity).le_iff_le

@[simp]
theorem UniformSpace.map_id {α : Type*} : UniformSpace.map (id : α → α) = id := by
  funext u
  apply (UniformSpace.gc_map_comap id).l_unique GaloisConnection.id
  simp

theorem UniformSpace.map_map {X Y Z} {uα : UniformSpace X} {f : X → Y} {g : Y → Z} :
    UniformSpace.map (g ∘ f) uα = UniformSpace.map g (UniformSpace.map f uα) := by
  apply (UniformSpace.gc_map_comap (g ∘ f)).l_unique
    ((UniformSpace.gc_map_comap f).compose (UniformSpace.gc_map_comap g))
  simp [UniformSpace.comap_comap]

theorem UniformSpace.map_sup {X Z} {u₁ u₂ : UniformSpace X} {f : X → Z} :
    (u₁ ⊔ u₂).map f = u₁.map f ⊔ u₂.map f :=
  (UniformSpace.gc_map_comap f).l_sup

theorem UniformSpace.map_iSup {ι X Z} {u : ι → UniformSpace X} {f : X → Z} :
    (⨆ i, u i).map f = ⨆ i, (u i).map f :=
  (UniformSpace.gc_map_comap f).l_iSup

theorem UniformSpace.map_monotone {X Z} {f : X → Z} :
    Monotone fun u : UniformSpace X => u.map f :=
  (UniformSpace.gc_map_comap f).monotone_l

theorem uniformContinuous_iff_map_le {X Y} {uα : UniformSpace X} {uβ : UniformSpace Y}
    {f : X → Y} : UniformContinuous f ↔ uα.map f ≤ uβ := by
  rw [uniformContinuous_iff_le_comap, (UniformSpace.gc_map_comap f).le_iff_le]

theorem uniformContinuous_map {f : X → Y} [u : UniformSpace X] :
    @UniformContinuous X Y u (UniformSpace.map f u) f := by
  rw [uniformContinuous_iff_map_le]

theorem uniformContinuous_map' {f : X → Z} {g : Z → Y} [u : UniformSpace X] [v : UniformSpace Y]
    (h : UniformContinuous (g ∘ f)) : @UniformContinuous Z Y (UniformSpace.map f u) v g := by
  rwa [uniformContinuous_iff_map_le, ← UniformSpace.map_map, ← uniformContinuous_iff_map_le]

namespace UniformSpace

theorem to_nhds_mono {u₁ u₂ : UniformSpace X} (h : u₁ ≤ u₂) (a : X) :
    @nhds _ (@UniformSpace.toTopologicalSpace _ u₁) a ≤
      @nhds _ (@UniformSpace.toTopologicalSpace _ u₂) a := by
  rw [@nhds_eq_uniformity X u₁ a, @nhds_eq_uniformity X u₂ a]; exact lift'_mono h le_rfl

theorem toTopologicalSpace_mono {u₁ u₂ : UniformSpace X} (h : u₁ ≤ u₂) :
    @UniformSpace.toTopologicalSpace _ u₁ ≤ @UniformSpace.toTopologicalSpace _ u₂ :=
  le_of_nhds_le_nhds <| to_nhds_mono h

theorem toTopologicalSpace_comap {f : X → Y} {u : UniformSpace Y} :
    @UniformSpace.toTopologicalSpace _ (UniformSpace.comap f u) =
      TopologicalSpace.induced f (@UniformSpace.toTopologicalSpace Y u) :=
  rfl

lemma uniformSpace_eq_bot {u : UniformSpace X} : u = ⊥ ↔ SetRel.id ∈ 𝓤[u] :=
  le_bot_iff.symm.trans le_principal_iff

protected lemma _root_.Filter.HasBasis.uniformSpace_eq_bot {ι p} {s : ι → SetRel X X}
    {u : UniformSpace X} (h : 𝓤[u].HasBasis p s) :
    u = ⊥ ↔ ∃ i, p i ∧ Pairwise fun x y : X ↦ (x, y) ∉ s i := by
  simp [uniformSpace_eq_bot, h.mem_iff, subset_def, Pairwise, not_imp_not]

theorem toTopologicalSpace_bot : @UniformSpace.toTopologicalSpace X ⊥ = ⊥ := rfl

theorem toTopologicalSpace_top : @UniformSpace.toTopologicalSpace X ⊤ = ⊤ := rfl

theorem toTopologicalSpace_iInf {ι : Sort*} {u : ι → UniformSpace X} :
    (iInf u).toTopologicalSpace = ⨅ i, (u i).toTopologicalSpace :=
  TopologicalSpace.ext_nhds fun a ↦ by simp only [@nhds_eq_comap_uniformity _ (iInf u), nhds_iInf,
    iInf_uniformity, @nhds_eq_comap_uniformity _ (u _), Filter.comap_iInf]

theorem toTopologicalSpace_sInf {s : Set (UniformSpace X)} :
    (sInf s).toTopologicalSpace = ⨅ i ∈ s, @UniformSpace.toTopologicalSpace X i := by
  rw [sInf_eq_iInf]
  simp only [← toTopologicalSpace_iInf]

theorem toTopologicalSpace_inf {u v : UniformSpace X} :
    (u ⊓ v).toTopologicalSpace = u.toTopologicalSpace ⊓ v.toTopologicalSpace :=
  rfl

end UniformSpace

section

variable [UniformSpace X] [UniformSpace Y] [UniformSpace Z] {f : X → Y} {s t : Set X}

@[fun_prop]
theorem UniformContinuous.continuous (hf : UniformContinuous f) : Continuous f :=
  continuous_iff_le_induced.mpr <| UniformSpace.toTopologicalSpace_mono <|
    uniformContinuous_iff_le_comap.1 hf

@[fun_prop]
lemma UniformContinuous.uniformContinuousOn (hf : UniformContinuous f) :
    UniformContinuousOn f s :=
  tendsto_inf_left hf

lemma UniformContinuousOn.mono (hf : UniformContinuousOn f s) (ht : t ⊆ s) :
    UniformContinuousOn f t :=
  Tendsto.mono_left hf (inf_le_inf le_rfl (by simp [ht]))

lemma UniformContinuousOn.congr {f g : X → Y} {s : Set X}
    (hf : UniformContinuousOn f s) (h : EqOn f g s) :
    UniformContinuousOn g s := by
  apply hf.congr'
  apply EventuallyEq.filter_mono _ inf_le_right
  filter_upwards [mem_principal_self _] with ⟨a, b⟩ ⟨ha, hb⟩ using by simp [h ha, h hb]

@[fun_prop]
lemma UniformContinuousOn.comp {g : Y → Z} {t : Set Y} (hg : UniformContinuousOn g t)
    (hf : UniformContinuousOn f s) (hst : MapsTo f s t) : UniformContinuousOn (g ∘ f) s := by
  change Tendsto ((fun x ↦ (g x.1, g x.2)) ∘ (fun x ↦ (f x.1, f x.2))) (𝓤 X ⊓ 𝓟 (s ×ˢ s)) (𝓤 Z)
  apply Tendsto.comp hg
  refine tendsto_inf.2 ⟨hf, tendsto_inf_right ?_⟩
  simp only [tendsto_principal, mem_prod, eventually_principal, and_imp, Prod.forall]
  exact fun a b ha hb ↦ ⟨hst ha, hst hb⟩

@[fun_prop]
lemma UniformContinuous.comp_uniformContinuousOn {g : Y → Z}
    (hg : UniformContinuous g) (hf : UniformContinuousOn f s) : UniformContinuousOn (g ∘ f) s :=
  (hg.uniformContinuousOn (s := univ)).comp hf (mapsTo_univ _ _)

end

/-- Uniform space structure on `ULift X`. -/
instance ULift.uniformSpace [UniformSpace X] : UniformSpace (ULift X) :=
  UniformSpace.comap ULift.down ‹_›

/-- Uniform space structure on `Xᵒᵈ`. -/
instance OrderDual.instUniformSpace [UniformSpace X] : UniformSpace (Xᵒᵈ) :=
  ‹UniformSpace X›

section UniformContinuousIInf

-- TODO: add an `iff` lemma?
theorem UniformContinuous.inf_rng {f : X → Y} {u₁ : UniformSpace X} {u₂ u₃ : UniformSpace Y}
    (h₁ : UniformContinuous[u₁, u₂] f) (h₂ : UniformContinuous[u₁, u₃] f) :
    UniformContinuous[u₁, u₂ ⊓ u₃] f :=
  tendsto_inf.mpr ⟨h₁, h₂⟩

theorem UniformContinuous.inf_dom_left {f : X → Y} {u₁ u₂ : UniformSpace X} {u₃ : UniformSpace Y}
    (hf : UniformContinuous[u₁, u₃] f) : UniformContinuous[u₁ ⊓ u₂, u₃] f :=
  tendsto_inf_left hf

theorem UniformContinuous.inf_dom_right {f : X → Y} {u₁ u₂ : UniformSpace X} {u₃ : UniformSpace Y}
    (hf : UniformContinuous[u₂, u₃] f) : UniformContinuous[u₁ ⊓ u₂, u₃] f :=
  tendsto_inf_right hf

theorem uniformContinuous_sInf_dom {f : X → Y} {u₁ : Set (UniformSpace X)} {u₂ : UniformSpace Y}
    {u : UniformSpace X} (h₁ : u ∈ u₁) (hf : UniformContinuous[u, u₂] f) :
    UniformContinuous[sInf u₁, u₂] f := by
  delta UniformContinuous
  rw [sInf_eq_iInf', iInf_uniformity]
  exact tendsto_iInf' ⟨u, h₁⟩ hf

theorem uniformContinuous_sInf_rng {f : X → Y} {u₁ : UniformSpace X} {u₂ : Set (UniformSpace Y)} :
    UniformContinuous[u₁, sInf u₂] f ↔ ∀ u ∈ u₂, UniformContinuous[u₁, u] f := by
  delta UniformContinuous
  rw [sInf_eq_iInf', iInf_uniformity, tendsto_iInf, SetCoe.forall]

theorem uniformContinuous_iInf_dom {f : X → Y} {u₁ : ι → UniformSpace X} {u₂ : UniformSpace Y}
    {i : ι} (hf : UniformContinuous[u₁ i, u₂] f) : UniformContinuous[iInf u₁, u₂] f := by
  delta UniformContinuous
  rw [iInf_uniformity]
  exact tendsto_iInf' i hf

theorem uniformContinuous_iInf_rng {f : X → Y} {u₁ : UniformSpace X} {u₂ : ι → UniformSpace Y} :
    UniformContinuous[u₁, iInf u₂] f ↔ ∀ i, UniformContinuous[u₁, u₂ i] f := by
  delta UniformContinuous
  rw [iInf_uniformity, tendsto_iInf]

end UniformContinuousIInf

/-- A uniform space with the discrete uniformity has the discrete topology. -/
theorem discreteTopology_of_discrete_uniformity [hα : UniformSpace X]
    (h : uniformity X = 𝓟 SetRel.id) : DiscreteTopology X :=
  ⟨(UniformSpace.ext h.symm : ⊥ = hα) ▸ rfl⟩

instance : UniformSpace Empty := ⊥
instance : UniformSpace PUnit := ⊥
instance : UniformSpace Bool := ⊥
instance : UniformSpace ℕ := ⊥
instance : UniformSpace ℤ := ⊥

section

variable [UniformSpace X]

open Additive Multiplicative

instance : UniformSpace (Additive X) := ‹UniformSpace X›
instance : UniformSpace (Multiplicative X) := ‹UniformSpace X›

@[fun_prop]
theorem uniformContinuous_ofMul : UniformContinuous (ofMul : X → Additive X) :=
  uniformContinuous_id

@[fun_prop]
theorem uniformContinuous_toMul : UniformContinuous (toMul : Additive X → X) :=
  uniformContinuous_id

@[fun_prop]
theorem uniformContinuous_ofAdd : UniformContinuous (ofAdd : X → Multiplicative X) :=
  uniformContinuous_id

@[fun_prop]
theorem uniformContinuous_toAdd : UniformContinuous (toAdd : Multiplicative X → X) :=
  uniformContinuous_id

theorem uniformity_additive : 𝓤 (Additive X) = (𝓤 X).map (Prod.map ofMul ofMul) := rfl

theorem uniformity_multiplicative : 𝓤 (Multiplicative X) = (𝓤 X).map (Prod.map ofAdd ofAdd) := rfl

end

instance instUniformSpaceSubtype {p : X → Prop} [t : UniformSpace X] : UniformSpace (Subtype p) :=
  UniformSpace.comap Subtype.val t

theorem uniformity_subtype {p : X → Prop} [UniformSpace X] :
    𝓤 (Subtype p) = comap (fun q : Subtype p × Subtype p => (q.1.val, q.2.val)) (𝓤 X) :=
  rfl

theorem uniformity_setCoe {s : Set X} [UniformSpace X] :
    𝓤 s = comap (Prod.map ((↑) : s → X) ((↑) : s → X)) (𝓤 X) :=
  rfl

theorem map_uniformity_set_coe {s : Set X} [UniformSpace X] :
    map (Prod.map (↑) (↑)) (𝓤 s) = 𝓤 X ⊓ 𝓟 (s ×ˢ s) := by
  rw [uniformity_setCoe, map_comap, range_prodMap, Subtype.range_val]

@[fun_prop]
theorem uniformContinuous_subtypeVal {p : X → Prop} [UniformSpace X] :
    UniformContinuous (Subtype.val : { a : X // p a } → X) :=
  uniformContinuous_comap

@[deprecated (since := "2026-11-10")]
alias uniformContinuous_subtype_val := uniformContinuous_subtypeVal

@[fun_prop]
theorem UniformContinuous.subtype_mk {p : X → Prop} [UniformSpace X] [UniformSpace Y] {f : Y → X}
    (hf : UniformContinuous f) (h : ∀ x, p (f x)) :
    UniformContinuous (fun x => ⟨f x, h x⟩ : Y → Subtype p) :=
  uniformContinuous_comap' hf

theorem UniformContinuous.subtype_map [UniformSpace X] [UniformSpace Y] {p : X → Prop}
    {q : Y → Prop} {f : X → Y} (hf : UniformContinuous f) (h : ∀ x, p x → q (f x)) :
    UniformContinuous (Subtype.map f h) :=
  (hf.comp uniformContinuous_subtypeVal).subtype_mk _

theorem uniformContinuousOn_iff_restrict [UniformSpace X] [UniformSpace Y] {f : X → Y} {s : Set X} :
    UniformContinuousOn f s ↔ UniformContinuous (s.domRestrict f) := by
  delta UniformContinuousOn UniformContinuous
  rw [← map_uniformity_set_coe, tendsto_map'_iff]; rfl

alias ⟨UniformContinuousOn.restrict, UniformContinuousOn.of_restrict⟩ :=
  uniformContinuousOn_iff_restrict

theorem tendsto_of_uniformContinuous_subtype [UniformSpace X] [UniformSpace Y] {f : X → Y}
    {s : Set X} {a : X} (hf : UniformContinuous fun x : s => f x.val) (ha : s ∈ 𝓝 a) :
    Tendsto f (𝓝 a) (𝓝 (f a)) := by
  rw [(@map_nhds_subtypeVal_eq_nhds X _ (· ∈ s) a (mem_of_mem_nhds ha) ha).symm]
  exact tendsto_map' hf.continuous.continuousAt

@[fun_prop]
theorem UniformContinuousOn.continuousOn [UniformSpace X] [UniformSpace Y] {f : X → Y} {s : Set X}
    (h : UniformContinuousOn f s) : ContinuousOn f s := by
  rw [uniformContinuousOn_iff_restrict] at h
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.continuous

instance [UniformSpace X] [(𝓤 X).IsCountablyGenerated] (s : Set X) : (𝓤 s).IsCountablyGenerated :=
  Filter.comap.isCountablyGenerated _ _

@[to_additive]
instance [UniformSpace X] : UniformSpace Xᵐᵒᵖ :=
  UniformSpace.comap MulOpposite.unop ‹_›

@[to_additive]
theorem uniformity_mulOpposite [UniformSpace X] :
    𝓤 Xᵐᵒᵖ = comap (fun q : Xᵐᵒᵖ × Xᵐᵒᵖ => (q.1.unop, q.2.unop)) (𝓤 X) :=
  rfl

@[to_additive (attr := simp)]
theorem comap_uniformity_mulOpposite [UniformSpace X] :
    comap (fun p : X × X => (MulOpposite.op p.1, MulOpposite.op p.2)) (𝓤 Xᵐᵒᵖ) = 𝓤 X := by
  simpa [uniformity_mulOpposite, comap_comap, (· ∘ ·)] using! comap_id

namespace MulOpposite

@[to_additive (attr := fun_prop)]
theorem uniformContinuous_unop [UniformSpace X] : UniformContinuous (unop : Xᵐᵒᵖ → X) :=
  uniformContinuous_comap

@[to_additive (attr := fun_prop)]
theorem uniformContinuous_op [UniformSpace X] : UniformContinuous (op : X → Xᵐᵒᵖ) :=
  uniformContinuous_comap' uniformContinuous_id

@[to_additive (attr := fun_prop)]
theorem isUniformEmbedding_unop [UniformSpace X] : IsUniformEmbedding (unop : Xᵐᵒᵖ → X) where
  injective := unop_injective
  comap_uniformity := uniformity_mulOpposite.symm

@[to_additive (attr := fun_prop)]
theorem isUniformEmbedding_op [UniformSpace X] : IsUniformEmbedding (op : X → Xᵐᵒᵖ) where
  injective := op_injective
  comap_uniformity := comap_uniformity_mulOpposite

end MulOpposite

section Prod

open UniformSpace

/-! a similar product space is possible on the function space (uniformity of pointwise convergence),
  but we want to have the uniformity of uniform convergence on function spaces -/
instance instUniformSpaceProd [u₁ : UniformSpace X] [u₂ : UniformSpace Y] : UniformSpace (X × Y) :=
  u₁.comap Prod.fst ⊓ u₂.comap Prod.snd

-- check the above produces no diamond for `simp` and typeclass search
example [UniformSpace X] [UniformSpace Y] :
    (instTopologicalSpaceProd : TopologicalSpace (X × Y)) = UniformSpace.toTopologicalSpace := by
  with_reducible_and_instances rfl

theorem uniformity_prod [UniformSpace X] [UniformSpace Y] :
    𝓤 (X × Y) =
      ((𝓤 X).comap fun p : (X × Y) × X × Y => (p.1.1, p.2.1)) ⊓
        (𝓤 Y).comap fun p : (X × Y) × X × Y => (p.1.2, p.2.2) :=
  rfl

instance [UniformSpace X] [IsCountablyGenerated (𝓤 X)]
    [UniformSpace Y] [IsCountablyGenerated (𝓤 Y)] : IsCountablyGenerated (𝓤 (X × Y)) := by
  rw [uniformity_prod]
  infer_instance

theorem uniformity_prod_eq_comap_prod [UniformSpace X] [UniformSpace Y] :
    𝓤 (X × Y) =
      comap (fun p : (X × Y) × X × Y => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (𝓤 X ×ˢ 𝓤 Y) := by
  simp_rw [uniformity_prod, prod_eq_inf, Filter.comap_inf, Filter.comap_comap, Function.comp_def]

theorem uniformity_prod_eq_prod [UniformSpace X] [UniformSpace Y] :
    𝓤 (X × Y) = map (fun p : (X × X) × Y × Y => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (𝓤 X ×ˢ 𝓤 Y) := by
  rw [map_swap4_eq_comap, uniformity_prod_eq_comap_prod]

theorem mem_uniformity_of_uniformContinuous_invariant [UniformSpace X] [UniformSpace Y]
    {s : SetRel Y Y} {f : X → X → Y} (hf : UniformContinuous fun p : X × X => f p.1 p.2)
    (hs : s ∈ 𝓤 Y) : ∃ u ∈ 𝓤 X, ∀ a b c, (a, b) ∈ u → (f a c, f b c) ∈ s := by
  rw [UniformContinuous, uniformity_prod_eq_prod, tendsto_map'_iff] at hf
  rcases mem_prod_iff.1 (mem_map.1 <| hf hs) with ⟨u, hu, v, hv, huvt⟩
  exact ⟨u, hu, fun a b c hab => @huvt ((_, _), (_, _)) ⟨hab, refl_mem_uniformity hv⟩⟩

/-- An entourage of the diagonal in `X` and an entourage in `Y` yield an entourage in `X × Y`
once we permute coordinates. -/
def entourageProd (u : SetRel X X) (v : SetRel Y Y) : SetRel (X × Y) (X × Y) :=
  {((a₁, b₁), (a₂, b₂)) | (a₁, a₂) ∈ u ∧ (b₁, b₂) ∈ v}

theorem mem_entourageProd {u : SetRel X X} {v : SetRel Y Y} {p : (X × Y) × X × Y} :
    p ∈ entourageProd u v ↔ (p.1.1, p.2.1) ∈ u ∧ (p.1.2, p.2.2) ∈ v := Iff.rfl

theorem entourageProd_mem_uniformity [t₁ : UniformSpace X] [t₂ : UniformSpace Y] {u : SetRel X X}
    {v : SetRel Y Y} (hu : u ∈ 𝓤 X) (hv : v ∈ 𝓤 Y) :
    entourageProd u v ∈ 𝓤 (X × Y) := by
  rw [uniformity_prod]; exact inter_mem_inf (preimage_mem_comap hu) (preimage_mem_comap hv)

theorem ball_entourageProd (u : SetRel X X) (v : SetRel Y Y) (x : X × Y) :
    (entourageProd u v).ball x = u.ball x.1 ×ˢ v.ball x.2 := rfl

instance IsSymm_entourageProd {u : SetRel X X} {v : SetRel Y Y} [u.IsSymm] [v.IsSymm] :
    (entourageProd u v).IsSymm where
  symm _ _ := .imp u.symm v.symm

@[simp]
theorem inv_entourageProd (u : SetRel X X) (v : SetRel Y Y) :
    (entourageProd u v).inv = entourageProd u.inv v.inv :=
  rfl

@[simp]
theorem image_entourageProd_prod (u : SetRel X X) (v : SetRel Y Y) (s : Set X) (t : Set Y) :
    (entourageProd u v).image (s ×ˢ t) = u.image s ×ˢ v.image t := by
  ext
  simp only [mem_entourageProd, SetRel.mem_image, Set.mem_prod, Prod.exists]
  grind

@[simp]
theorem preimage_entourageProd_prod (u : SetRel X X) (v : SetRel Y Y) (s : Set X) (t : Set Y) :
    (entourageProd u v).preimage (s ×ˢ t) = u.preimage s ×ˢ v.preimage t :=
  image_entourageProd_prod u.inv v.inv s t

theorem Filter.HasBasis.uniformity_prod {ιa ιb : Type*} [UniformSpace X] [UniformSpace Y]
    {pa : ιa → Prop} {pb : ιb → Prop} {sa : ιa → SetRel X X} {sb : ιb → SetRel Y Y}
    (ha : (𝓤 X).HasBasis pa sa) (hb : (𝓤 Y).HasBasis pb sb) :
    (𝓤 (X × Y)).HasBasis (fun i : ιa × ιb ↦ pa i.1 ∧ pb i.2)
    (fun i ↦ entourageProd (sa i.1) (sb i.2)) :=
  (ha.comap _).inf (hb.comap _)

theorem entourageProd_subset [UniformSpace X] [UniformSpace Y]
    {s : Set ((X × Y) × X × Y)} (h : s ∈ 𝓤 (X × Y)) :
    ∃ u ∈ 𝓤 X, ∃ v ∈ 𝓤 Y, entourageProd u v ⊆ s := by
  rcases (((𝓤 X).basis_sets.uniformity_prod (𝓤 Y).basis_sets).mem_iff' s).1 h with ⟨w, hw⟩
  use w.1, hw.1.1, w.2, hw.1.2, hw.2

theorem tendsto_prod_uniformity_fst [UniformSpace X] [UniformSpace Y] :
    Tendsto (fun p : (X × Y) × X × Y => (p.1.1, p.2.1)) (𝓤 (X × Y)) (𝓤 X) :=
  le_trans (map_mono inf_le_left) map_comap_le

theorem tendsto_prod_uniformity_snd [UniformSpace X] [UniformSpace Y] :
    Tendsto (fun p : (X × Y) × X × Y => (p.1.2, p.2.2)) (𝓤 (X × Y)) (𝓤 Y) :=
  le_trans (map_mono inf_le_right) map_comap_le

@[fun_prop]
theorem uniformContinuous_fst [UniformSpace X] [UniformSpace Y] :
    UniformContinuous fun p : X × Y => p.1 :=
  tendsto_prod_uniformity_fst

@[fun_prop]
theorem uniformContinuous_snd [UniformSpace X] [UniformSpace Y] :
    UniformContinuous fun p : X × Y => p.2 :=
  tendsto_prod_uniformity_snd

variable [UniformSpace X] [UniformSpace Y] [UniformSpace Z]

@[fun_prop]
theorem UniformContinuous.prodMk {f₁ : X → Y} {f₂ : X → Z} (h₁ : UniformContinuous f₁)
    (h₂ : UniformContinuous f₂) : UniformContinuous fun a => (f₁ a, f₂ a) := by
  rw [UniformContinuous, uniformity_prod]
  exact tendsto_inf.2 ⟨tendsto_comap_iff.2 h₁, tendsto_comap_iff.2 h₂⟩

@[simp]
theorem uniformContinuous_prodMk {f₁ : X → Y} {f₂ : X → Z} :
    (UniformContinuous fun a => (f₁ a, f₂ a)) ↔ UniformContinuous f₁ ∧ UniformContinuous f₂ :=
  ⟨fun h ↦ ⟨uniformContinuous_fst.comp h, uniformContinuous_snd.comp h⟩, fun h ↦ h.1.prodMk h.2⟩

theorem UniformContinuous.prodMk_left {f : X × Y → Z} (h : UniformContinuous f) (b) :
    UniformContinuous fun a => f (a, b) :=
  h.comp (uniformContinuous_id.prodMk uniformContinuous_const)

theorem UniformContinuous.prodMk_right {f : X × Y → Z} (h : UniformContinuous f) (a) :
    UniformContinuous fun b => f (a, b) :=
  h.comp (uniformContinuous_const.prodMk uniformContinuous_id)

@[fun_prop]
theorem UniformContinuous.prodMap [UniformSpace W] {f : X → Z} {g : Y → W}
    (hf : UniformContinuous f) (hg : UniformContinuous g) : UniformContinuous (Prod.map f g) :=
  (hf.comp uniformContinuous_fst).prodMk (hg.comp uniformContinuous_snd)

@[fun_prop]
lemma uniformContinuous_swap :
    UniformContinuous (Prod.swap : X × Y → Y × X) :=
  uniformContinuous_snd.prodMk uniformContinuous_fst

theorem toTopologicalSpace_prod {X} {Y} [u : UniformSpace X] [v : UniformSpace Y] :
    @UniformSpace.toTopologicalSpace (X × Y) instUniformSpaceProd =
      @instTopologicalSpaceProd X Y u.toTopologicalSpace v.toTopologicalSpace :=
  rfl

/-- A version of `UniformContinuous.inf_dom_left` for binary functions -/
theorem uniformContinuous_inf_dom_left₂ {X Y Z} {f : X → Y → Z} {ua1 ua2 : UniformSpace X}
    {ub1 ub2 : UniformSpace Y} {uc1 : UniformSpace Z}
    (h : by haveI := ua1; haveI := ub1; exact UniformContinuous fun p : X × Y => f p.1 p.2) : by
      haveI := ua1 ⊓ ua2; haveI := ub1 ⊓ ub2
      exact UniformContinuous fun p : X × Y => f p.1 p.2 := by
  -- proof essentially copied from `continuous_inf_dom_left₂`
  have ha := @UniformContinuous.inf_dom_left _ _ id ua1 ua2 ua1 (@uniformContinuous_id _ (id _))
  have hb := @UniformContinuous.inf_dom_left _ _ id ub1 ub2 ub1 (@uniformContinuous_id _ (id _))
  have h_unif_cont_id :=
    @UniformContinuous.prodMap _ _ _ _ (ua1 ⊓ ua2) (ub1 ⊓ ub2) ua1 ub1 _ _ ha hb
  exact @UniformContinuous.comp _ _ _ (id _) (id _) _ _ _ h h_unif_cont_id

/-- A version of `UniformContinuous.inf_dom_right` for binary functions -/
theorem uniformContinuous_inf_dom_right₂ {X Y Z} {f : X → Y → Z} {ua1 ua2 : UniformSpace X}
    {ub1 ub2 : UniformSpace Y} {uc1 : UniformSpace Z}
    (h : by haveI := ua2; haveI := ub2; exact UniformContinuous fun p : X × Y => f p.1 p.2) : by
      haveI := ua1 ⊓ ua2; haveI := ub1 ⊓ ub2
      exact UniformContinuous fun p : X × Y => f p.1 p.2 := by
  -- proof essentially copied from `continuous_inf_dom_right₂`
  have ha := @UniformContinuous.inf_dom_right _ _ id ua1 ua2 ua2 (@uniformContinuous_id _ (id _))
  have hb := @UniformContinuous.inf_dom_right _ _ id ub1 ub2 ub2 (@uniformContinuous_id _ (id _))
  have h_unif_cont_id :=
    @UniformContinuous.prodMap _ _ _ _ (ua1 ⊓ ua2) (ub1 ⊓ ub2) ua2 ub2 _ _ ha hb
  exact @UniformContinuous.comp _ _ _ (id _) (id _) _ _ _ h h_unif_cont_id

/-- A version of `uniformContinuous_sInf_dom` for binary functions -/
theorem uniformContinuous_sInf_dom₂ {X Y Z} {f : X → Y → Z} {uas : Set (UniformSpace X)}
    {ubs : Set (UniformSpace Y)} {ua : UniformSpace X} {ub : UniformSpace Y} {uc : UniformSpace Z}
    (ha : ua ∈ uas) (hb : ub ∈ ubs) (hf : UniformContinuous fun p : X × Y => f p.1 p.2) : by
      haveI := sInf uas; haveI := sInf ubs
      exact @UniformContinuous _ _ _ uc fun p : X × Y => f p.1 p.2 := by
  -- proof essentially copied from `continuous_sInf_dom`
  have ha := uniformContinuous_sInf_dom ha uniformContinuous_id
  have hb := uniformContinuous_sInf_dom hb uniformContinuous_id
  have h_unif_cont_id := @UniformContinuous.prodMap _ _ _ _ (sInf uas) (sInf ubs) ua ub _ _ ha hb
  exact @UniformContinuous.comp _ _ _ (id _) (id _) _ _ _ hf h_unif_cont_id

end Prod

section

open UniformSpace Function

variable {W' : Type*} [UniformSpace X] [UniformSpace Y] [UniformSpace Z] [UniformSpace W]
  [UniformSpace W']
local notation f " ∘₂ " g => Function.bicompr f g

/-- Uniform continuity for functions of two variables. -/
@[fun_prop]
def UniformContinuous₂ (f : X → Y → Z) :=
  UniformContinuous (uncurry f)

theorem uniformContinuous₂_def (f : X → Y → Z) :
    UniformContinuous₂ f ↔ UniformContinuous (uncurry f) :=
  Iff.rfl

theorem UniformContinuous₂.uniformContinuous {f : X → Y → Z} (h : UniformContinuous₂ f) :
    UniformContinuous (uncurry f) :=
  h

theorem uniformContinuous₂_curry (f : X × Y → Z) :
    UniformContinuous₂ (Function.curry f) ↔ UniformContinuous f := by
  rw [UniformContinuous₂, uncurry_curry]

@[fun_prop]
theorem UniformContinuous₂.comp {f : X → Y → Z} {g : Z → W} (hg : UniformContinuous g)
    (hf : UniformContinuous₂ f) : UniformContinuous₂ (g ∘₂ f) :=
  hg.comp hf

@[fun_prop]
theorem UniformContinuous₂.bicompl {f : X → Y → Z} {ga : W → X} {gb : W' → Y}
    (hf : UniformContinuous₂ f) (hga : UniformContinuous ga) (hgb : UniformContinuous gb) :
    UniformContinuous₂ (bicompl f ga gb) :=
  hf.uniformContinuous.comp (hga.prodMap hgb)

end

theorem toTopologicalSpace_subtype [u : UniformSpace X] {p : X → Prop} :
    @UniformSpace.toTopologicalSpace (Subtype p) instUniformSpaceSubtype =
      @instTopologicalSpaceSubtype X p u.toTopologicalSpace :=
  rfl

section Sum

variable [UniformSpace X] [UniformSpace Y]

open Sum

/-- Uniformity on a disjoint union. Entourages of the diagonal in the union are obtained
by taking independently an entourage of the diagonal in the first part, and an entourage of
the diagonal in the second part. -/
instance Sum.instUniformSpace : UniformSpace (X ⊕ Y) where
  uniformity := map (fun p : X × X => (inl p.1, inl p.2)) (𝓤 X) ⊔
    map (fun p : Y × Y => (inr p.1, inr p.2)) (𝓤 Y)
  symm := fun _ hs ↦ ⟨symm_le_uniformity hs.1, symm_le_uniformity hs.2⟩
  comp := fun s hs ↦ by
    rcases comp_mem_uniformity_sets hs.1 with ⟨tα, htα, Htα⟩
    rcases comp_mem_uniformity_sets hs.2 with ⟨tβ, htβ, Htβ⟩
    filter_upwards [mem_lift' (union_mem_sup (image_mem_map htα) (image_mem_map htβ))]
    rintro ⟨_, _⟩ ⟨z, ⟨⟨a, b⟩, hab, ⟨⟩⟩ | ⟨⟨a, b⟩, hab, ⟨⟩⟩, ⟨⟨_, c⟩, hbc, ⟨⟩⟩ | ⟨⟨_, c⟩, hbc, ⟨⟩⟩⟩
    exacts [@Htα (_, _) ⟨b, hab, hbc⟩, @Htβ (_, _) ⟨b, hab, hbc⟩]
  nhds_eq_comap_uniformity x := by
    ext
    cases x <;> simp [mem_comap', -mem_comap, nhds_inl, nhds_inr, nhds_eq_comap_uniformity,
      Prod.ext_iff]

/-- The union of an entourage of the diagonal in each set of a disjoint union is again an entourage
of the diagonal. -/
theorem union_mem_uniformity_sum {a : SetRel X X} (ha : a ∈ 𝓤 X) {b : SetRel Y Y} (hb : b ∈ 𝓤 Y) :
    Prod.map inl inl '' a ∪ Prod.map inr inr '' b ∈ 𝓤 (X ⊕ Y) :=
  union_mem_sup (image_mem_map ha) (image_mem_map hb)

theorem Sum.uniformity : 𝓤 (X ⊕ Y) = map (Prod.map inl inl) (𝓤 X) ⊔ map (Prod.map inr inr) (𝓤 Y) :=
  rfl

@[fun_prop] lemma uniformContinuous_inl : UniformContinuous (Sum.inl : X → X ⊕ Y) := le_sup_left
@[fun_prop] lemma uniformContinuous_inr : UniformContinuous (Sum.inr : Y → X ⊕ Y) := le_sup_right

instance [IsCountablyGenerated (𝓤 X)] [IsCountablyGenerated (𝓤 Y)] :
    IsCountablyGenerated (𝓤 (X ⊕ Y)) := by
  rw [Sum.uniformity]
  infer_instance

end Sum

end Constructions

/-!
### Expressing continuity properties in uniform spaces

We reformulate the various continuity properties of functions taking values in a uniform space
in terms of the uniformity in the target. Since the same lemmas (essentially with the same names)
also exist for metric spaces and emetric spaces (reformulating things in terms of the distance or
the edistance in the target), we put them in a namespace `Uniform` here.

In the metric and emetric space setting, there are also similar lemmas where one assumes that
both the source and the target are metric spaces, reformulating things in terms of the distance
on both sides. These lemmas are generally written without primes, and the versions where only
the target is a metric space is primed. We follow the same convention here, thus giving lemmas
with primes.
-/

namespace Uniform

variable [UniformSpace X]

theorem tendsto_nhds_right {f : Filter Y} {u : Y → X} {a : X} :
    Tendsto u f (𝓝 a) ↔ Tendsto (fun x => (a, u x)) f (𝓤 X) := by
  rw [nhds_eq_comap_uniformity, tendsto_comap_iff]; rfl

theorem tendsto_nhds_left {f : Filter Y} {u : Y → X} {a : X} :
    Tendsto u f (𝓝 a) ↔ Tendsto (fun x => (u x, a)) f (𝓤 X) := by
  rw [nhds_eq_comap_uniformity', tendsto_comap_iff]; rfl

/-- The exceptional set of `x` on the right-hand side may depend on the entourage `s i`. -/
theorem _root_.Filter.HasBasis.eventually_tendsto_nhds_iff {l : Filter Z} [CountableInterFilter l]
    {la : Z → Filter Y} [(𝓤 X).IsCountablyGenerated] {p : ι → Prop} {s : ι → SetRel X X}
    (h : (𝓤 X).HasBasis p s) {u : Z → Y → X} {a : Z → X} :
    (∀ᶠ x in l, Tendsto (u x) (la x) (𝓝 (a x))) ↔
      ∀ i, p i → ∀ᶠ x in l, ∀ᶠ n in la x, (u x n, a x) ∈ s i := by
  simp_rw [tendsto_nhds_left, h.eventually_tendsto_right_iff]

theorem continuousAt_iff'_right [TopologicalSpace Y] {f : Y → X} {b : Y} :
    ContinuousAt f b ↔ Tendsto (fun x => (f b, f x)) (𝓝 b) (𝓤 X) := by
  rw [ContinuousAt, tendsto_nhds_right]

theorem continuousAt_iff'_left [TopologicalSpace Y] {f : Y → X} {b : Y} :
    ContinuousAt f b ↔ Tendsto (fun x => (f x, f b)) (𝓝 b) (𝓤 X) := by
  rw [ContinuousAt, tendsto_nhds_left]

theorem continuousAt_iff_prod [TopologicalSpace Y] {f : Y → X} {b : Y} :
    ContinuousAt f b ↔ Tendsto (fun x : Y × Y => (f x.1, f x.2)) (𝓝 (b, b)) (𝓤 X) :=
  ⟨fun H => le_trans (H.prodMap' H) (nhds_le_uniformity _), fun H =>
    continuousAt_iff'_left.2 <| H.comp <| tendsto_id.prodMk_nhds tendsto_const_nhds⟩

theorem continuousWithinAt_iff'_right [TopologicalSpace Y] {f : Y → X} {b : Y} {s : Set Y} :
    ContinuousWithinAt f s b ↔ Tendsto (fun x => (f b, f x)) (𝓝[s] b) (𝓤 X) := by
  rw [ContinuousWithinAt, tendsto_nhds_right]

theorem continuousWithinAt_iff'_left [TopologicalSpace Y] {f : Y → X} {b : Y} {s : Set Y} :
    ContinuousWithinAt f s b ↔ Tendsto (fun x => (f x, f b)) (𝓝[s] b) (𝓤 X) := by
  rw [ContinuousWithinAt, tendsto_nhds_left]

theorem continuousOn_iff'_right [TopologicalSpace Y] {f : Y → X} {s : Set Y} :
    ContinuousOn f s ↔ ∀ b ∈ s, Tendsto (fun x => (f b, f x)) (𝓝[s] b) (𝓤 X) := by
  simp [ContinuousOn, continuousWithinAt_iff'_right]

theorem continuousOn_iff'_left [TopologicalSpace Y] {f : Y → X} {s : Set Y} :
    ContinuousOn f s ↔ ∀ b ∈ s, Tendsto (fun x => (f x, f b)) (𝓝[s] b) (𝓤 X) := by
  simp [ContinuousOn, continuousWithinAt_iff'_left]

theorem continuous_iff'_right [TopologicalSpace Y] {f : Y → X} :
    Continuous f ↔ ∀ b, Tendsto (fun x => (f b, f x)) (𝓝 b) (𝓤 X) :=
  continuous_iff_continuousAt.trans <| forall_congr' fun _ => tendsto_nhds_right

theorem continuous_iff'_left [TopologicalSpace Y] {f : Y → X} :
    Continuous f ↔ ∀ b, Tendsto (fun x => (f x, f b)) (𝓝 b) (𝓤 X) :=
  continuous_iff_continuousAt.trans <| forall_congr' fun _ => tendsto_nhds_left

/-- Consider two functions `f` and `g` which coincide on a set `s` and are continuous there.
Then there is an open neighborhood of `s` on which `f` and `g` are uniformly close. -/
lemma exists_is_open_mem_uniformity_of_forall_mem_eq
    [TopologicalSpace Y] {r : SetRel X X} {s : Set Y}
    {f g : Y → X} (hf : ∀ x ∈ s, ContinuousAt f x) (hg : ∀ x ∈ s, ContinuousAt g x)
    (hfg : s.EqOn f g) (hr : r ∈ 𝓤 X) :
    ∃ t, IsOpen t ∧ s ⊆ t ∧ ∀ x ∈ t, (f x, g x) ∈ r := by
  have A : ∀ x ∈ s, ∃ t, IsOpen t ∧ x ∈ t ∧ ∀ z ∈ t, (f z, g z) ∈ r := by
    intro x hx
    obtain ⟨t, ht, htsymm, htr⟩ := comp_symm_mem_uniformity_sets hr
    have A : {z | (f x, f z) ∈ t} ∈ 𝓝 x := (hf x hx).preimage_mem_nhds (mem_nhds_left (f x) ht)
    have B : {z | (g x, g z) ∈ t} ∈ 𝓝 x := (hg x hx).preimage_mem_nhds (mem_nhds_left (g x) ht)
    rcases _root_.mem_nhds_iff.1 (inter_mem A B) with ⟨u, hu, u_open, xu⟩
    refine ⟨u, u_open, xu, fun y hy ↦ ?_⟩
    have I1 : (f y, f x) ∈ t := SetRel.symm t (hu hy).1
    have I2 : (g x, g y) ∈ t := (hu hy).2
    rw [hfg hx] at I1
    exact htr (SetRel.prodMk_mem_comp I1 I2)
  choose! t t_open xt ht using A
  refine ⟨⋃ x ∈ s, t x, isOpen_biUnion t_open, fun x hx ↦ mem_biUnion hx (xt x hx), ?_⟩
  rintro x hx
  simp only [mem_iUnion, exists_prop] at hx
  rcases hx with ⟨y, ys, hy⟩
  exact ht y ys x hy

end Uniform

theorem Filter.Tendsto.congr_uniformity {X Y} [UniformSpace Y] {f g : X → Y} {l : Filter X} {b : Y}
    (hf : Tendsto f l (𝓝 b)) (hg : Tendsto (fun x => (f x, g x)) l (𝓤 Y)) : Tendsto g l (𝓝 b) :=
  Uniform.tendsto_nhds_right.2 <| (Uniform.tendsto_nhds_right.1 hf).uniformity_trans hg

theorem Uniform.tendsto_congr {X Y} [UniformSpace Y] {f g : X → Y} {l : Filter X} {b : Y}
    (hfg : Tendsto (fun x => (f x, g x)) l (𝓤 Y)) : Tendsto f l (𝓝 b) ↔ Tendsto g l (𝓝 b) :=
  ⟨fun h => h.congr_uniformity hfg, fun h => h.congr_uniformity hfg.uniformity_symm⟩
