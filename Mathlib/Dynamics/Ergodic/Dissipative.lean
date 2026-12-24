/-
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Dissipative sets of a self-map

In this file we define `MeasureTheory.IsDissipativeSet f μ s`,
a predicate saying that the preimages of `s` under the iterations of `f`
are a.e. disjoint with `s`, and prove basic properties of these sets.

See `Mathlib/Dynamics/Ergodic/Action/HopfDecomposition.lean` for the Hopf decomposition.
-/

public section

open Function Set Filter MeasureTheory Measure
open scoped Topology ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} {s t : Set α}

/-- A set is called *dissipative* for a self-map `f` and a measure `μ`,
if its preimages under iterations of `f` are a.e. disjoint with the original set.

Usually, this notion is used for a quasi measure preserving map `f` and a null measurable set `s`,
when it is equivalent to either of the following:

- the preimages of the set under the iterations of `f` are pairwise a.e. disjoint;
- there exists a measurable set `t ⊆ s` that is a.e. equal to `s`
  such that the preimages of `t` under the iterations of `f` are pairwise disjoint.

The choice of a specific definition
in the case of a non quasi measure preserving map or a non null measurable set
should be considered an implementation detail and can change in the future.
-/
structure IsDissipativeSet (f : α → α) (μ : Measure α) (s : Set α) : Prop where
  aedisjoint_iterate ⦃n : ℕ⦄ : 0 < n → AEDisjoint μ (f^[n] ⁻¹' s) s

namespace IsDissipativeSet

/-- A set of measure zero is dissipative for any map. -/
theorem of_null (h : μ s = 0) : IsDissipativeSet f μ s :=
  ⟨fun _ _ ↦ measure_mono_null inter_subset_right h⟩

@[simp]
protected theorem empty : IsDissipativeSet f μ ∅ := of_null measure_empty

/-- A dissipative set is dissipative for any absolutely continuous measure. -/
theorem mono_ac {ν : Measure α} (h : IsDissipativeSet f μ s) (hν : ν ≪ μ) :
    IsDissipativeSet f ν s :=
  ⟨fun _ hn ↦ hν <| h.aedisjoint_iterate hn⟩

/-- If `s` is a null measurable dissipative set for a quasi measure preserving map `f`,
then there exists a measurable set `t ⊆ s` that is a.e. equal to `s`
such that the preimages of `t` under the iterations of `f` are pairwise disjoint. -/
theorem exists_measurableSet (h : IsDissipativeSet f μ s) (hf : QuasiMeasurePreserving f μ μ)
    (hs : NullMeasurableSet s μ) :
    ∃ t ⊆ s, MeasurableSet t ∧ t =ᵐ[μ] s ∧ Pairwise (Disjoint on (f^[·] ⁻¹' t)) := by
  have : NullMeasurableSet (s \ ⋃ n > 0, f^[n] ⁻¹' s) μ :=
    hs.diff <| .iUnion fun n ↦ .iUnion fun _ ↦ hs.preimage <| hf.iterate _
  rcases this.exists_measurable_subset_ae_eq with ⟨t, htsub, htm, hteq⟩
  refine ⟨t, htsub.trans sdiff_subset, htm, hteq.trans ?ae_eq, ?disj⟩
  case ae_eq =>
    rw [sdiff_ae_eq_self, ← AEDisjoint]
    simpa only [AEDisjoint.iUnion_right_iff, AEDisjoint.comm] using h.aedisjoint_iterate
  case disj =>
    rw [pairwise_disjoint_on]
    intro m n hlt
    rcases exists_pos_add_of_lt hlt with ⟨k, hk, rfl⟩
    rw [add_comm m, iterate_add, preimage_comp]
    refine disjoint_sdiff_left.mono_right ?_ |>.mono htsub (preimage_mono htsub) |>.preimage _
    exact (preimage_mono sdiff_subset).trans <| subset_iUnion₂ (s := fun n _ ↦ f^[n] ⁻¹' s) k hk

/-- A dissipative set of `f` is dissipative
for any quasi measure preserving right inverse of `f`. -/
theorem rightInverse' {g : α → α} (h : IsDissipativeSet f μ s) (hgf : RightInverse g f)
    (hg : QuasiMeasurePreserving g μ μ) :
    IsDissipativeSet g μ s where
  aedisjoint_iterate n hn := by
    refine measure_mono_null ?_ ((hg.iterate n).preimage_null <| h.aedisjoint_iterate hn)
    refine fun x ⟨hgx, hx⟩ ↦ ⟨?_, hgx⟩
    rwa [mem_preimage, hgf.iterate n]

/-- If `s` is a dissipative set of a quasi measure preserving map `f`,
then its preimages under the iterates of `f` are pairwise a.e. disjoint. -/
theorem aedisjoint_iterate_iterate (h : IsDissipativeSet f μ s)
    (hf : QuasiMeasurePreserving f μ μ) : Pairwise (AEDisjoint μ on (f^[·] ⁻¹' s)) := by
  rw [Std.Symm.pairwise_on]
  intro m n hlt
  rw [← Nat.sub_add_cancel hlt.le, iterate_add, preimage_comp]
  refine ((h.aedisjoint_iterate ?_).preimage (hf.iterate _)).symm
  rwa [Nat.sub_pos_iff_lt]

/-- Given a sequence of dissipative sets of a permutation, remove from each set
the nontrivial translates of the previous ones.
Then the union of the resulting sets is dissipative. -/
theorem disjointed_iUnion {e : α ≃ α} {s : ℕ → Set α} (hs : ∀ i, IsDissipativeSet e μ (s i)) :
    IsDissipativeSet e μ (⋃ i, s i \ ⋃ j < i, ⋃ n ≠ (0 : ℤ), (e ^ n : α ≃ α) ⁻¹' s j) where
 aedisjoint_iterate n hn := by
   simp_rw [preimage_iUnion, preimage_sdiff, AEDisjoint.iUnion_left_iff,
     AEDisjoint.iUnion_right_iff]
   intro i j
   rcases lt_trichotomy i j with hlt | rfl | hlt
   · refine aedisjoint_compl_right.mono sdiff_subset ?_
     refine fun x ⟨_, hx⟩ hxi ↦ hx <| mem_iUnion₂_of_mem hlt ?_
     exact mem_iUnion₂.2 ⟨n, mod_cast hn.ne', hxi⟩
   · exact ((hs i).aedisjoint_iterate hn).mono sdiff_subset sdiff_subset
   · refine aedisjoint_compl_left.mono ?_ sdiff_subset
     refine fun x ⟨_, hx⟩ hxi ↦ hx <| mem_iUnion₂_of_mem hlt ?_
     exact mem_iUnion₂.2 ⟨(-n : ℤ), by simpa using hn.ne',
       by simpa [Equiv.Perm.iterate_eq_pow] using hxi⟩

/-- Given countably many measurable dissipative sets of a permutation, there exists
a measurable dissipative set with the same saturation as their union. -/
theorem exists_saturation_eq_iUnion {ι : Type*} [Countable ι] {s : ι → Set α} {e : α ≃ α}
    (hs : ∀ i, IsDissipativeSet e μ (s i)) (hsm : ∀ i, MeasurableSet (s i))
    (hem : Measurable e) (hem' : Measurable e.symm) :
    ∃ t, IsDissipativeSet e μ t ∧ MeasurableSet t ∧
      ⋃ n : ℤ, (e ^ n) ⁻¹' t = ⋃ n : ℤ, (e ^ n) ⁻¹' ⋃ i, s i := by
  cases isEmpty_or_nonempty ι
  · use ∅
    simp
  · rcases exists_surjective_nat ι with ⟨f, hf⟩
    refine ⟨_, disjointed_iUnion fun n ↦ hs (f n), ?_, ?_⟩
    · exact .iUnion fun i ↦ (hsm _).diff <| .iUnion fun j ↦ .iUnion fun _ ↦ .iUnion fun n ↦
        .iUnion fun _ ↦ hem.equivZPow hem' n (hsm _)
    · ext x
      simp only [mem_iUnion, Set.mem_sdiff, mem_preimage, not_exists, hf.exists]
      refine ⟨fun ⟨i, j, h, _⟩ ↦ ⟨i, j, h⟩, fun h ↦ ?_⟩
      classical rcases Nat.findX (exists_comm.1 h) with ⟨n, ⟨i, hi⟩, hn⟩
      refine ⟨i, n, hi, fun m hm k _ hmem ↦ hn m hm ⟨k + i, ?_⟩⟩
      rwa [zpow_add, Equiv.Perm.mul_apply]

/-- Given two measurable dissipative sets of a permutation, there exists
a measurable dissipative set with the same saturation as their union. -/
theorem exists_saturation_eq_union {e : α ≃ α}
    (hsd : IsDissipativeSet e μ s) (hsm : MeasurableSet s)
    (htd : IsDissipativeSet e μ t) (htm : MeasurableSet t)
    (hem : Measurable e) (hem' : Measurable e.symm) :
    ∃ u, IsDissipativeSet e μ u ∧ MeasurableSet u ∧
      ⋃ n : ℤ, (e ^ n) ⁻¹' u = ⋃ n : ℤ, (e ^ n) ⁻¹' (s ∪ t) := by
  rw [union_eq_iUnion]
  apply exists_saturation_eq_iUnion <;> simp [*]

end IsDissipativeSet

end MeasureTheory
