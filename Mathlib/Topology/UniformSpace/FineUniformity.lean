/-
Copyright (c) 2025 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu
-/
module

public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Fine Uniformity

The fine uniformity on a topological space is the finest uniformity that induces a topology
coarser than the given topology. The topology induced by the fine uniformity is
equal to the ambient topology only when that topology is completely regular.

The fine uniformity can be seen as a functor from the category of topological spaces and
continuous maps to the category of uniform spaces and uniformly continuous maps,
and when seen this way it is the left adjoint to the forgetful functor.

## References

* <https://en.wikipedia.org/wiki/Uniformizable_space#Fine_uniformity>
-/

variable {α β : Type*} {ι : Sort*}

open Topology Uniformity Set

public section

set_option warn.classDefReducibility false in
variable (α) in
/--
The fine uniformity on a topological space is the finest uniformity that induces a topology
coarser than the given topology. The topology induced by the fine uniformity is
equal to the ambient topology only when that topology is completely regular.
-/
@[expose]
def fineUniformity [TopologicalSpace α] : UniformSpace α :=
  UniformSpace.generateFilter (nhdsSet (Set.diagonal α))

theorem gc_fineUniformity :
    GaloisConnection (@fineUniformity α) (@UniformSpace.toTopologicalSpace α) := by
  intro a b
  unfold fineUniformity
  rw [UniformSpace.gc_generateFilter_uniformity.le_iff_le, nhdsSet_diagonal,
    iSup_le_iff, le_iff_nhds]
  refine forall_congr' fun x => ?_
  rw [nhds_prod_eq]
  constructor
  · intro h
    rw [nhds_eq_comap_uniformity, ← Filter.map_le_iff_le_comap, ← Filter.pure_prod]
    exact (Filter.prod_le_prod.2 ⟨pure_le_nhds x, le_rfl⟩).trans h
  · intro h
    rw [← cauchy_iff_le]
    exact cauchy_nhds.mono h

theorem fineUniformity_mono {t₁ t₂ : TopologicalSpace α} (h : t₁ ≤ t₂) :
    @fineUniformity α t₁ ≤ @fineUniformity α t₂ :=
  gc_fineUniformity.monotone_l h

theorem monotone_fineUniformity : Monotone (@fineUniformity α) :=
  @fineUniformity_mono α

theorem fineUniformity_le_iff {t : TopologicalSpace α} {u : UniformSpace α} :
    @fineUniformity α t ≤ u ↔ t ≤ u.toTopologicalSpace := gc_fineUniformity.le_iff_le

theorem fineUniformity_sup {t₁ t₂ : TopologicalSpace α} :
    @fineUniformity α (t₁ ⊔ t₂) = @fineUniformity α t₁ ⊔ @fineUniformity α t₂ :=
  gc_fineUniformity.l_sup

theorem fineUniformity_iSup {t : ι → TopologicalSpace α} :
    @fineUniformity α (iSup t) = ⨆ i, @fineUniformity α (t i) :=
  gc_fineUniformity.l_iSup

theorem fineUniformity_sSup {t : Set (TopologicalSpace α)} :
    @fineUniformity α (sSup t) = ⨆ i ∈ t, @fineUniformity α i :=
  gc_fineUniformity.l_sSup

theorem fineUniformity_iSup₂ {κ : ι → Sort*} {t : (i : ι) → κ i → TopologicalSpace α} :
    @fineUniformity α (⨆ (i) (j), t i j) = ⨆ (i) (j), @fineUniformity α (t i j) :=
  gc_fineUniformity.l_iSup₂

theorem fineUniformity_discrete [TopologicalSpace α] [DiscreteTopology α] :
    fineUniformity α = ⊥ :=
  ‹DiscreteTopology α›.eq_bot ▸ gc_fineUniformity.l_bot

theorem toTopologicalSpace_fineUniformity_eq [TopologicalSpace α] [CompletelyRegularSpace α] :
    (fineUniformity α).toTopologicalSpace = ‹TopologicalSpace α› :=
  ((gc_fineUniformity.exists_eq_u _).mp
    (CompletelyRegularSpace.exists_uniformSpace.elim fun u hu => ⟨u, hu.symm⟩)).symm

theorem fineUniformity_top : @fineUniformity α ⊤ = ⊤ := by
  ext s
  rw [top_uniformity, Filter.mem_top]
  constructor
  · rw [eq_univ_iff_forall]
    intro h a
    have top : ∃ (u : UniformSpace α), ⊤ = u.toTopologicalSpace :=
      ⟨⊤, UniformSpace.toTopologicalSpace_top⟩
    rw [gc_fineUniformity.exists_eq_u] at top
    have comap : Prod.mk a.fst ⁻¹' s ∈
        Filter.comap (Prod.mk a.fst) (@uniformity α (@fineUniformity α ⊤)) := by
      rw [Filter.mem_comap_iff_compl]
      filter_upwards [h] with x hxs ⟨u, hu, hxu⟩
      subst hxu
      exact hu hxs
    rw [← @nhds_eq_comap_uniformity, ← top, nhds_top, Filter.mem_top] at comap
    change a.snd ∈ Prod.mk a.fst ⁻¹' s
    rw [comap]
    exact mem_univ a.snd
  · rintro rfl
    exact Filter.univ_mem

theorem uniformContinuous_fineUniformity_iff {t : TopologicalSpace α} {u : UniformSpace β}
    {f : α → β} : UniformContinuous[@fineUniformity α t, u] f ↔
    Continuous[t, u.toTopologicalSpace] f := by
  rw [uniformContinuous_iff_le_comap, fineUniformity_le_iff, continuous_iff_le_induced,
    UniformSpace.toTopologicalSpace_comap]

theorem uniformContinuous_fineUniformity_fineUniformity
    [TopologicalSpace α] [TopologicalSpace β] {f : α → β} (hf : Continuous f) :
    UniformContinuous[fineUniformity α, fineUniformity β] f := by
  rw [uniformContinuous_fineUniformity_iff]
  rw [continuous_iff_coinduced_le] at hf ⊢
  exact hf.trans (gc_fineUniformity.le_u_l _)

end
