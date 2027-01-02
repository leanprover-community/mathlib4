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

variable {X Y : Type*} {ι : Sort*}

open Topology Uniformity Set

public section

set_option warn.classDefReducibility false in
variable (X) in
/--
The fine uniformity on a topological space is the finest uniformity that induces a topology
coarser than the given topology. The topology induced by the fine uniformity is
equal to the ambient topology only when that topology is completely regular.
-/
@[expose]
def fineUniformity [TopologicalSpace X] : UniformSpace X :=
  UniformSpace.generateFilter (nhdsSet (Set.diagonal X))

theorem gc_fineUniformity :
    GaloisConnection (@fineUniformity X) (@UniformSpace.toTopologicalSpace X) := by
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

theorem le_fineUniformity [t : TopologicalSpace X] :
    t ≤ (fineUniformity X).toTopologicalSpace :=
  gc_fineUniformity.le_u_l t

theorem fineUniformity_mono {t₁ t₂ : TopologicalSpace X} (h : t₁ ≤ t₂) :
    @fineUniformity X t₁ ≤ @fineUniformity X t₂ :=
  gc_fineUniformity.monotone_l h

theorem monotone_fineUniformity : Monotone (@fineUniformity X) :=
  @fineUniformity_mono X

theorem fineUniformity_le_iff {t : TopologicalSpace X} {u : UniformSpace X} :
    @fineUniformity X t ≤ u ↔ t ≤ u.toTopologicalSpace := gc_fineUniformity.le_iff_le

theorem fineUniformity_sup (t₁ t₂ : TopologicalSpace X) :
    @fineUniformity X (t₁ ⊔ t₂) = @fineUniformity X t₁ ⊔ @fineUniformity X t₂ :=
  gc_fineUniformity.l_sup

theorem fineUniformity_iSup (t : ι → TopologicalSpace X) :
    @fineUniformity X (iSup t) = ⨆ i, @fineUniformity X (t i) :=
  gc_fineUniformity.l_iSup

theorem fineUniformity_sSup (t : Set (TopologicalSpace X)) :
    @fineUniformity X (sSup t) = ⨆ i ∈ t, @fineUniformity X i :=
  gc_fineUniformity.l_sSup

theorem fineUniformity_iSup₂ {κ : ι → Sort*} (t : (i : ι) → κ i → TopologicalSpace X) :
    @fineUniformity X (⨆ (i) (j), t i j) = ⨆ (i) (j), @fineUniformity X (t i j) :=
  gc_fineUniformity.l_iSup₂

variable (X) in
theorem fineUniformity_bot : @fineUniformity X ⊥ = ⊥ :=
  gc_fineUniformity.l_bot

variable (X) in
theorem fineUniformity_discrete [TopologicalSpace X] [DiscreteTopology X] :
    fineUniformity X = ⊥ :=
  ‹DiscreteTopology X›.eq_bot ▸ fineUniformity_bot X

variable (X) in
theorem toTopologicalSpace_fineUniformity_eq [TopologicalSpace X] [CompletelyRegularSpace X] :
    (fineUniformity X).toTopologicalSpace = ‹TopologicalSpace X› :=
  ((gc_fineUniformity.exists_eq_u _).mp
    (CompletelyRegularSpace.exists_uniformSpace.elim fun u hu => ⟨u, hu.symm⟩)).symm

variable (X) in
theorem fineUniformity_indiscrete [TopologicalSpace X] [IndiscreteTopology X] :
    fineUniformity X = ⊤ :=
  @IndiscreteTopology.eq_top_uniformSpace X (fineUniformity X)
    (@indiscreteTopology_of_le X _ (fineUniformity X).toTopologicalSpace
      le_fineUniformity inferInstance)

variable (X) in
theorem fineUniformity_top : @fineUniformity X ⊤ = ⊤ :=
  let : TopologicalSpace X := ⊤; fineUniformity_indiscrete X

theorem uniformContinuous_fineUniformity_iff {t : TopologicalSpace X} {u : UniformSpace Y}
    {f : X → Y} : UniformContinuous[@fineUniformity X t, u] f ↔
    Continuous[t, u.toTopologicalSpace] f := by
  rw [uniformContinuous_iff_le_comap, fineUniformity_le_iff, continuous_iff_le_induced,
    UniformSpace.toTopologicalSpace_comap]

theorem uniformContinuous_fineUniformity_fineUniformity
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    UniformContinuous[fineUniformity X, fineUniformity Y] f := by
  rw [uniformContinuous_fineUniformity_iff]
  rw [continuous_iff_coinduced_le] at hf ⊢
  exact hf.trans (gc_fineUniformity.le_u_l _)

end
