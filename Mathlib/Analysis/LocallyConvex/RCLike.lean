/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frédéric Dupuis, Moritz Doll, Anatole Dedecker, Jireh Loreaux
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Basic

/-! # Locally convex spaces over `RCLike` fields -/

public section

open scoped ComplexOrder

variable {𝕜 E ι : Type*} [RCLike 𝕜]

section Convex

variable [AddCommMonoid E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {s : Set E}

variable (𝕜) in
lemma convex_rcLike_iff_convex_real : Convex 𝕜 s ↔ Convex ℝ s :=
  ⟨Convex.lift ℝ, fun hs =>
    convex_of_nonneg_surjective_algebraMap _ (fun _ => RCLike.nonneg_iff_exists_ofReal.mp) hs⟩

lemma Convex.of_rcLike (hs : Convex 𝕜 s) : Convex ℝ s :=
  (convex_rcLike_iff_convex_real 𝕜).mp hs

alias ⟨_, Convex.rcLike⟩ := convex_rcLike_iff_convex_real

@[deprecated convex_rcLike_iff_convex_real (since := "2026-12-30")]
lemma convex_RCLike_iff_convex_real : Convex 𝕜 s ↔ Convex ℝ s :=
  convex_rcLike_iff_convex_real 𝕜

end Convex

section LocallyConvexSpace

variable [AddCommMonoid E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]

variable (𝕜) in
lemma locallyConvexSpace_rcLike_iff_real : LocallyConvexSpace 𝕜 E ↔ LocallyConvexSpace ℝ E := by
  simp only [locallyConvexSpace_iff, convex_rcLike_iff_convex_real 𝕜]

lemma LocallyConvexSpace.of_rcLike (h : LocallyConvexSpace 𝕜 E) : LocallyConvexSpace ℝ E :=
  (locallyConvexSpace_rcLike_iff_real 𝕜).mp h

alias ⟨_, LocallyConvexSpace.rcLike⟩ := locallyConvexSpace_rcLike_iff_real

end LocallyConvexSpace

instance (priority := 900) LocallyConvexSpace.complexToReal [AddCommMonoid E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [LocallyConvexSpace ℂ E] :
    LocallyConvexSpace ℝ E :=
  .of_rcLike (𝕜 := ℂ) ‹_›

section WithSeminorms

variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

theorem WithSeminorms.toLocallyConvexSpace {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) :
    LocallyConvexSpace 𝕜 E := by
  let : Module ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have := hp.isTopologicalAddGroup
  apply LocallyConvexSpace.ofBasisZero 𝕜 E id fun s => s ∈ p.basisSets
  · rw [hp.topology_eq_withSeminorms, AddGroupFilterBasis.nhds_eq _, AddGroupFilterBasis.N_zero]
    exact FilterBasis.hasBasis _
  · intro s hs
    change s ∈ Set.iUnion _ at hs
    simp_rw [Set.mem_iUnion, Set.mem_singleton_iff] at hs
    rcases hs with ⟨I, r, -, rfl⟩
    exact (Seminorm.convex_ball _ _ _).rcLike 𝕜

instance (priority := low) [PolynormableSpace 𝕜 E] : LocallyConvexSpace 𝕜 E :=
  PolynormableSpace.withSeminorms 𝕜 E |>.toLocallyConvexSpace

end WithSeminorms

instance NormedSpace.toLocallyConvexSpace [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    LocallyConvexSpace 𝕜 E :=
  (norm_withSeminorms 𝕜 E).toLocallyConvexSpace
