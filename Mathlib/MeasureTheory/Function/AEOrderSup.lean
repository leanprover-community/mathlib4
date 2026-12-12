/-
Copyright (c) 2026 Pablo Cuesta Sierra. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Cuesta Sierra
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.CountableSeparating

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Essential supremum and infimum of families of functions

Let `μ` be an s-finite measure on `α`, and let `β` be a conditionally complete linear order
equipped with the Borel σ-algebra of its order topology, which is second countable. For any family
`f : ι → α → β` of `μ`-null-measurable functions, we define its essential supremum
`MeasureTheory.aeiSup μ f : α → β` and essential infimum `MeasureTheory.aeiInf μ f : α → β` as
measurable functions representing the least upper bound and greatest lower bound of `f` in the
`μ`-a.e. order when one exists.

Unlike `essSup`, which takes a single function `α → β` and returns a constant in `β`, `aeiSup μ f`
takes an indexed family `ι → α → β` and returns a function `α → β`.

## Main statements

* `MeasureTheory.exists_countable_ae_upperBounds`: every family of `μ`-null-measurable functions
  has a countable subfamily with the same `μ`-a.e. upper bounds.
* `MeasureTheory.measurable_aeiSup`, `MeasureTheory.le_aeiSup`, `MeasureTheory.aeiSup_le`:
  `aeiSup μ f` is a measurable least `μ`-a.e. upper bound of `f`.
* `MeasureTheory.exists_seq_aeiSup_eq_iSup`, `MeasureTheory.exists_seq_monotone_aeiSup_eq_iSup`:
  attainment of `aeiSup μ f` by the pointwise supremum of a (monotone) sequence from `f`.

Each result has a dual statement for `aeiInf` and lower bounds.

## References

* {cite "neveu1975"}[J. Neveu, *Discrete-parameter martingales*], Proposition VI-1-1.
* {cite "fremlin_vol2"}[D. H. Fremlin, *Measure Theory*, vol. 2], 241G, on order completeness of
  `L⁰`.
-/

public section

open Filter Set

namespace MeasureTheory

variable {α β ι : Type*} [MeasurableSpace α] {μ : Measure α} {f : ι → α → β}

/-! ### Definition and measurability -/

section Definition

variable [MeasurableSpace β] [InfSet β] [LE β]

/-- The essential supremum of an indexed family of functions `f : ι → α → β` with respect to a
measure `μ`: a measurable representative of the least `μ`-a.e. upper bound of `f` when one exists,
and a default measurable function otherwise. -/
@[to_dual
/-- The essential infimum of an indexed family of functions `f : ι → α → β` with respect to a
measure `μ`: a measurable representative of the greatest `μ`-a.e. lower bound of `f` when one
exists, and a default measurable function otherwise. -/]
noncomputable def aeiSup (μ : Measure α) (f : ι → α → β) : α → β :=
  open scoped Classical in
  if h : ∃ F : α → β, Measurable F ∧
      (∀ i, f i ≤ᵐ[μ] F) ∧ ∀ g : α → β, (∀ i, f i ≤ᵐ[μ] g) → F ≤ᵐ[μ] g then
    h.choose
  else
    fun _ ↦ sInf ∅

/-- The essential supremum of a family of functions is measurable. -/
@[to_dual (attr := fun_prop)
/-- The essential infimum of a family of functions is measurable. -/]
theorem measurable_aeiSup : Measurable (aeiSup μ f) := by
  unfold aeiSup
  split_ifs with h
  · exact h.choose_spec.1
  · exact measurable_const

end Definition

@[to_dual]
private theorem iSup_ae_isLUB [ConditionallyCompleteLattice β] {u : ℕ → ι}
    (hb : ∃ b, ∀ i, f i ≤ᵐ[μ] b)
    (hcov : ∀ g : α → β, (∀ n, f (u n) ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g) :
    (∀ i, f i ≤ᵐ[μ] fun x ↦ ⨆ n, f (u n) x) ∧
      ∀ g : α → β, (∀ i, f i ≤ᵐ[μ] g) → (fun x ↦ ⨆ n, f (u n) x) ≤ᵐ[μ] g := by
  obtain ⟨b, hb⟩ := hb
  refine ⟨hcov _ fun n ↦ ?_, fun g hg ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 fun k ↦ hb (u k)] with x hx
    exact le_ciSup ⟨b x, forall_mem_range.2 hx⟩ n
  · filter_upwards [ae_all_iff.2 fun n ↦ hg (u n)] with x hx
    exact ciSup_le hx

/-! ### Countable subfamilies with the same almost-everywhere bounds -/

variable [SFinite μ]

private theorem exists_countable_ae_subset_biUnion {s : ι → Set α}
    (hs : ∀ i, NullMeasurableSet (s i) μ) :
    ∃ J : Set ι, J.Countable ∧ ∀ i, s i ≤ᵐ[μ] ⋃ j ∈ J, s j := by
  let t i := toMeasurable μ (s i)
  obtain ⟨D, hsub, hcnt, hD⟩ := Measure.exists_ae_subset_biUnion_countable μ
    (C := range t) (forall_mem_range.2 fun _ ↦ measurableSet_toMeasurable ..)
  have : Countable D := hcnt.to_subtype
  choose g hg using fun u : D ↦ hsub u.property
  refine ⟨range g, countable_range g, fun i ↦ ?_⟩
  calc
    s i ≤ᵐ[μ] t i := (subset_toMeasurable μ (s i)).eventuallySubset
    _ ≤ᵐ[μ] ⋃₀ D := hD _ (mem_range_self i)
    _ = ⋃ u : D, t (g u) := by simp [sUnion_eq_iUnion, hg]
    _ ≤ᵐ[μ] ⋃ u : D, s (g u) := .countable_iUnion fun u ↦ (hs (g u)).toMeasurable_ae_eq.subset
    _ = ⋃ j ∈ range g, s j := (biUnion_range ..).symm

/-- A countable order-separating family of upper sets whose preimages under `f i` are
`μ`-null-measurable yields a countable subfamily of `f` with the same `μ`-a.e. upper bounds as `f`.
-/
@[to_dual
/-- A countable order-separating family of lower sets whose preimages under `f i` are
`μ`-null-measurable yields a countable subfamily of `f` with the same `μ`-a.e. lower bounds as `f`.
-/]
theorem exists_countable_ae_upperBounds_of_separating {κ : Sort*} [Countable κ] [LE β]
    {U : κ → Set β} (hU : ∀ k, IsUpperSet (U k))
    (hsep : ∀ x y : β, (∀ k, x ∈ U k → y ∈ U k) → x ≤ y)
    (hf : ∀ k i, NullMeasurableSet (f i ⁻¹' U k) μ) :
    ∃ J : Set ι, J.Countable ∧ ∀ g : α → β, (∀ j ∈ J, f j ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g := by
  choose K hK hcover using fun k ↦ exists_countable_ae_subset_biUnion (hf k)
  have hJ : (⋃ k, K k).Countable := countable_iUnion hK
  refine ⟨⋃ k, K k, hJ, fun g hg i ↦ ?_⟩
  filter_upwards [(ae_ball_iff hJ).2 hg, ae_all_iff.2 fun k ↦ hcover k i] with x hx hxi
  refine hsep _ _ fun k hk ↦ ?_
  obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.1 (hxi k hk)
  exact hU k (hx j (mem_iUnion_of_mem k hj)) hjx

variable [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]

section LinearOrder

variable [LinearOrder β] [OrderTopology β] [OpensMeasurableSpace β]

/-- Every family of `μ`-null-measurable functions has a countable subfamily with the same `μ`-a.e.
upper bounds. -/
@[to_dual
/-- Every family of `μ`-null-measurable functions has a countable subfamily with the same `μ`-a.e.
lower bounds. -/]
theorem exists_countable_ae_upperBounds (hf : ∀ i, NullMeasurable (f i) μ) :
    ∃ J : Set ι, J.Countable ∧ ∀ g : α → β, (∀ j ∈ J, f j ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g := by
  obtain ⟨S, hSc, hS, hsep⟩ :=
    (HasCountableSeparatingOn.range_Ioi (X := β) (s := univ)).exists_countable_separating
  have : Countable (Ioi ⁻¹' S) := (hSc.preimage Ioi_injective).to_subtype
  refine exists_countable_ae_upperBounds_of_separating (U := fun b : Ioi ⁻¹' S ↦ Ioi b.val)
    (fun _ ↦ IsUpperSet.Ioi _) (fun x y h ↦ ?_) (fun _ i ↦ hf i isOpen_Ioi.measurableSet)
  rcases le_total x y with hxy | hyx
  · exact hxy
  · refine le_of_eq <| hsep x (mem_univ x) y (mem_univ y) fun U hU ↦ ?_
    obtain ⟨b, rfl⟩ := hS U hU
    exact ⟨h ⟨b, hU⟩, IsUpperSet.Ioi b hyx⟩

/-- Any `μ`-a.e. upward-directed family `f` of `μ`-null-measurable functions has a `μ`-a.e.
monotone sequence starting at any given index with the same `μ`-a.e. upper bounds as `f`. -/
theorem exists_seq_monotone_ae_upperBounds (hf : ∀ i, NullMeasurable (f i) μ)
    (hd : Directed (· ≤ᵐ[μ] ·) f) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Monotone fun n ↦ f (u n) x) ∧
      ∀ g : α → β, (∀ n, f (u n) ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g := by
  obtain ⟨J, hJ, hcov⟩ := exists_countable_ae_upperBounds hf
  let u : ℕ → ι := enumerateCountable hJ i₀
  choose k hleft hright using hd
  let v : ℕ → ι := Nat.rec i₀ fun n j ↦ k j (u n)
  refine ⟨v, rfl, ?_, fun g hg ↦ hcov g fun j hj ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 fun n ↦ hleft (v n) (u n)] with _ hx using
      monotone_nat_of_le_succ hx
  · obtain ⟨n, rfl⟩ := subset_range_enumerate hJ i₀ hj
    exact (hright (v n) (u n)).trans (hg (n + 1))

/-- Any `μ`-a.e. downward-directed family `f` of `μ`-null-measurable functions has a `μ`-a.e.
antitone sequence starting at any given index with the same `μ`-a.e. lower bounds as `f`. -/
theorem exists_seq_antitone_ae_lowerBounds (hf : ∀ i, NullMeasurable (f i) μ)
    (hd : Directed (fun g h ↦ h ≤ᵐ[μ] g) f) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Antitone fun n ↦ f (u n) x) ∧
      ∀ g : α → β, (∀ n, g ≤ᵐ[μ] f (u n)) → ∀ i, g ≤ᵐ[μ] f i :=
  exists_seq_monotone_ae_upperBounds (β := βᵒᵈ) hf hd i₀

end LinearOrder

/-! ### Properties of `aeiSup` and `aeiInf` -/

section ConditionallyCompleteLinearOrder

variable [ConditionallyCompleteLinearOrder β] [OrderTopology β] [BorelSpace β]

private theorem aeiSup_spec_of_bound [Nonempty ι] (hf : ∀ i, NullMeasurable (f i) μ)
    (hb : ∃ b, ∀ i, f i ≤ᵐ[μ] b) :
    (∀ i, f i ≤ᵐ[μ] aeiSup μ f) ∧ ∀ g : α → β, (∀ i, f i ≤ᵐ[μ] g) → aeiSup μ f ≤ᵐ[μ] g := by
  unfold aeiSup
  split_ifs with h
  · exact h.choose_spec.2
  · refine (h ?_).elim
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨J, hJ, hcov⟩ := exists_countable_ae_upperBounds hf
    let u : ℕ → ι := enumerateCountable hJ i₀
    have hG : AEMeasurable (fun x ↦ ⨆ n, f (u n) x) μ := .iSup fun n ↦ (hf (u n)).aemeasurable
    obtain ⟨hle, hge⟩ := iSup_ae_isLUB hb fun g hg ↦ hcov g fun j hj ↦
      let ⟨n, hn⟩ := subset_range_enumerate hJ i₀ hj; hn ▸ hg n
    exact ⟨hG.mk _, hG.measurable_mk, fun i ↦ (hle i).trans hG.ae_eq_mk.le,
      fun g hg ↦ hG.ae_eq_mk.symm.le.trans (hge g hg)⟩

@[to_dual existing]
private theorem aeiInf_spec_of_bound [Nonempty ι] (hf : ∀ i, NullMeasurable (f i) μ)
    (hb : ∃ b, ∀ i, b ≤ᵐ[μ] f i) :
    (∀ i, aeiInf μ f ≤ᵐ[μ] f i) ∧ ∀ g : α → β, (∀ i, g ≤ᵐ[μ] f i) → g ≤ᵐ[μ] aeiInf μ f :=
  aeiSup_spec_of_bound (β := βᵒᵈ) hf hb

/-- The essential supremum is an upper bound of `f` in the `μ`-a.e. order. -/
@[to_dual aeiInf_le
/-- The essential infimum is a lower bound of `f` in the `μ`-a.e. order. -/]
theorem le_aeiSup (hf : ∀ i, NullMeasurable (f i) μ) (hb : ∃ b, ∀ i, f i ≤ᵐ[μ] b) (i : ι) :
    f i ≤ᵐ[μ] aeiSup μ f := by
  have : Nonempty ι := ⟨i⟩
  exact (aeiSup_spec_of_bound hf hb).1 i

/-- The essential supremum lies below any upper bound in the `μ`-a.e. order. -/
@[to_dual le_aeiInf
/-- The essential infimum lies above any lower bound in the `μ`-a.e. order. -/]
theorem aeiSup_le [Nonempty ι] (hf : ∀ i, NullMeasurable (f i) μ) {g : α → β}
    (hg : ∀ i, f i ≤ᵐ[μ] g) : aeiSup μ f ≤ᵐ[μ] g :=
  (aeiSup_spec_of_bound hf ⟨g, hg⟩).2 g hg

/-- The essential supremum is achieved `μ`-a.e. by the pointwise supremum of a sequence. -/
@[to_dual
/-- The essential infimum is achieved `μ`-a.e. by the pointwise infimum of a sequence. -/]
theorem exists_seq_aeiSup_eq_iSup [Nonempty ι] (hf : ∀ i, NullMeasurable (f i) μ)
    (hb : ∃ b, ∀ i, f i ≤ᵐ[μ] b) :
    ∃ u : ℕ → ι, aeiSup μ f =ᵐ[μ] fun x ↦ ⨆ n, f (u n) x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨J, hJ, hcov⟩ := exists_countable_ae_upperBounds hf
  let u : ℕ → ι := enumerateCountable hJ i₀
  obtain ⟨hle, hge⟩ := iSup_ae_isLUB hb fun g hg ↦ hcov g fun j hj ↦
    let ⟨n, hn⟩ := subset_range_enumerate hJ i₀ hj; hn ▸ hg n
  exact ⟨u, (aeiSup_le hf hle).antisymm (hge _ (le_aeiSup hf hb))⟩

/-- If `f` is `μ`-a.e. upward directed, the essential supremum is attained by a `μ`-a.e. monotone
sequence. -/
theorem exists_seq_monotone_aeiSup_eq_iSup (hf : ∀ i, NullMeasurable (f i) μ)
    (hb : ∃ b, ∀ i, f i ≤ᵐ[μ] b) (hd : Directed (· ≤ᵐ[μ] ·) f) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Monotone fun n ↦ f (u n) x) ∧
      aeiSup μ f =ᵐ[μ] fun x ↦ ⨆ n, f (u n) x := by
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨u, hu0, hmono, hcov⟩ := exists_seq_monotone_ae_upperBounds hf hd i₀
  obtain ⟨hle, hge⟩ := iSup_ae_isLUB hb hcov
  exact ⟨u, hu0, hmono, (aeiSup_le hf hle).antisymm (hge _ (le_aeiSup hf hb))⟩

/-- If `f` is `μ`-a.e. downward directed, the essential infimum is attained by a `μ`-a.e. antitone
sequence. -/
theorem exists_seq_antitone_aeiInf_eq_iInf (hf : ∀ i, NullMeasurable (f i) μ)
    (hb : ∃ b, ∀ i, b ≤ᵐ[μ] f i) (hd : Directed (fun g h ↦ h ≤ᵐ[μ] g) f) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Antitone fun n ↦ f (u n) x) ∧
      aeiInf μ f =ᵐ[μ] fun x ↦ ⨅ n, f (u n) x :=
  exists_seq_monotone_aeiSup_eq_iSup (β := βᵒᵈ) hf hb hd i₀

end ConditionallyCompleteLinearOrder

end MeasureTheory
