/-
Copyright (c) 2022 Felix Weilacher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Felix Weilacher
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Perfect

import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.Metrizable.Real

/-!
# Perfect Sets

In this file we define properties of `Perfect` subsets of a metric space,
including a version of the Cantor-Bendixson Theorem.

## Main Definitions

* `IsBernsteinSet`: Given a predicate `p` on sets, a set is Bernstein if both it and its complement
  intersect every uncountable set satisfying `p`. The classical notion is `p := IsClosed`.

## Main Statements

* `Perfect.exists_nat_bool_injection`: A perfect nonempty set in a complete metric space
  admits an embedding from the Cantor space.
* `IsClosed.continuum_le_mk_of_not_countable`: A closed uncountable subset of a Polish space has at
  least continuum many points.
* `exists_isBernsteinSet_isClosed_of_continuum_le_mk`: Existence of a Bernstein set in a second
  countable space whose closed uncountable sets all have at least continuum many points.
* `exists_isBernsteinSet_isClosed_of_continuum_eq_aleph_one`: Existence of a Bernstein set in a
  second countable space, assuming the continuum hypothesis.
* `exists_isBernsteinSet_isClosed`: Existence of a Bernstein set in a Polish space.

## References

* {cite "kechris1995"}[A. S. Kechris, _Classical descriptive set theory_] (Chapters 6-7)

## Tags

accumulation point, perfect set, cantor-bendixson.
-/

public section

open Set Filter Metric Function
open scoped ENNReal

section CantorInjMetric

variable {X : Type*} [MetricSpace X] {C : Set X} {ε : ℝ≥0∞}

private theorem Perfect.small_diam_aux (hC : Perfect C) (ε_pos : 0 < ε) {x : X} (xC : x ∈ C) :
    let D := closure (Metric.eball x (ε / 2) ∩ C)
    Perfect D ∧ D.Nonempty ∧ D ⊆ C ∧ Metric.ediam D ≤ ε := by
  have : x ∈ Metric.eball x (ε / 2) := by
    apply Metric.mem_eball_self
    rw [ENNReal.div_pos_iff]
    exact ⟨ne_of_gt ε_pos, by simp⟩
  have := hC.closure_nhds_inter x xC this Metric.isOpen_eball
  refine ⟨this.1, this.2, ?_, ?_⟩
  · rw [IsClosed.closure_subset_iff hC.isClosed]
    apply inter_subset_right
  rw [Metric.ediam_closure]
  apply le_trans (Metric.ediam_mono inter_subset_left)
  convert Metric.ediam_eball_le (x := x)
  rw [mul_comm, ENNReal.div_mul_cancel] <;> simp

/-- A refinement of `Perfect.splitting` for metric spaces, where we also control
the diameter of the new perfect sets. -/
theorem Perfect.small_diam_splitting (hC : Perfect C) (hnonempty : C.Nonempty) (ε_pos : 0 < ε) :
    ∃ C₀ C₁ : Set X, (Perfect C₀ ∧ C₀.Nonempty ∧ C₀ ⊆ C ∧ Metric.ediam C₀ ≤ ε) ∧
    (Perfect C₁ ∧ C₁.Nonempty ∧ C₁ ⊆ C ∧ Metric.ediam C₁ ≤ ε) ∧ Disjoint C₀ C₁ := by
  rcases hC.splitting hnonempty with ⟨D₀, D₁, ⟨perf0, non0, sub0⟩, ⟨perf1, non1, sub1⟩, hdisj⟩
  obtain ⟨x₀, hx₀⟩ := non0
  obtain ⟨x₁, hx₁⟩ := non1
  rcases perf0.small_diam_aux ε_pos hx₀ with ⟨perf0', non0', sub0', diam0⟩
  rcases perf1.small_diam_aux ε_pos hx₁ with ⟨perf1', non1', sub1', diam1⟩
  refine
    ⟨closure (Metric.eball x₀ (ε / 2) ∩ D₀), closure (Metric.eball x₁ (ε / 2) ∩ D₁),
      ⟨perf0', non0', sub0'.trans sub0, diam0⟩, ⟨perf1', non1', sub1'.trans sub1, diam1⟩, ?_⟩
  apply Disjoint.mono _ _ hdisj <;> assumption

open CantorScheme

/-- Any nonempty perfect set in a complete metric space admits a continuous injection
from the Cantor space, `ℕ → Bool`. -/
theorem Perfect.exists_nat_bool_injection
    (hC : Perfect C) (hnonempty : C.Nonempty) [CompleteSpace X] :
    ∃ f : (ℕ → Bool) → X, range f ⊆ C ∧ Continuous f ∧ Injective f := by
  obtain ⟨u, -, upos', hu⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have upos := fun n => (upos' n).1
  let P := Subtype fun E : Set X => Perfect E ∧ E.Nonempty
  choose C0 C1 h0 h1 hdisj using
    fun {C : Set X} (hC : Perfect C) (hnonempty : C.Nonempty) {ε : ℝ≥0∞} (hε : 0 < ε) =>
    hC.small_diam_splitting hnonempty hε
  let DP : List Bool → P := fun l => by
    induction l with
    | nil => exact ⟨C, ⟨hC, hnonempty⟩⟩
    | cons a l ih =>
      cases a
      · use C0 ih.property.1 ih.property.2 (upos (l.length + 1))
        exact ⟨(h0 _ _ _).1, (h0 _ _ _).2.1⟩
      use C1 ih.property.1 ih.property.2 (upos (l.length + 1))
      exact ⟨(h1 _ _ _).1, (h1 _ _ _).2.1⟩
  let D : List Bool → Set X := fun l => (DP l).val
  have hanti : ClosureAntitone D := by
    refine Antitone.closureAntitone ?_ fun l => (DP l).property.1.isClosed
    intro l a
    cases a
    · exact (h0 _ _ _).2.2.1
    exact (h1 _ _ _).2.2.1
  have hdiam : VanishingDiam D := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · simp
    rw [eventually_atTop]
    refine ⟨1, fun m (hm : 1 ≤ m) => ?_⟩
    rw [Nat.one_le_iff_ne_zero] at hm
    rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨n, rfl⟩
    dsimp
    cases x n
    · convert (h0 _ _ _).2.2.2
      rw [PiNat.res_length]
    convert (h1 _ _ _).2.2.2
    rw [PiNat.res_length]
  have hdisj' : CantorScheme.Disjoint D := by
    rintro l (a | a) (b | b) hab <;> try contradiction
    · exact hdisj _ _ _
    exact (hdisj _ _ _).symm
  have hdom : ∀ {x : ℕ → Bool}, x ∈ (inducedMap D).1 := fun {x} => by
    rw [hanti.map_of_vanishingDiam hdiam fun l => (DP l).property.2]
    apply mem_univ
  refine ⟨fun x => (inducedMap D).2 ⟨x, hdom⟩, ?_, ?_, ?_⟩
  · rintro y ⟨x, rfl⟩
    exact map_mem ⟨_, hdom⟩ 0
  · apply hdiam.map_continuous.comp
    fun_prop
  intro x y hxy
  simpa only [← Subtype.val_inj] using hdisj'.map_injective hxy

end CantorInjMetric

/-- Any closed uncountable subset of a Polish space admits a continuous injection
from the Cantor space `ℕ → Bool`. -/
theorem IsClosed.exists_nat_bool_injection_of_not_countable {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {C : Set X} (hC : IsClosed C) (hunc : ¬C.Countable) :
    ∃ f : (ℕ → Bool) → X, range f ⊆ C ∧ Continuous f ∧ Function.Injective f := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨D, hD, Dnonempty, hDC⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hC hunc
  obtain ⟨f, hfD, hf⟩ := hD.exists_nat_bool_injection Dnonempty
  exact ⟨f, hfD.trans hDC, hf⟩

open Cardinal in
/-- Any closed uncountable subset of a Polish space has at least continuum many points. -/
lemma IsClosed.continuum_le_mk_of_not_countable {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {C : Set X} (hC : IsClosed C) (hunc : ¬ C.Countable) : 𝔠 ≤ #C := by
  obtain ⟨f, hfC, -, hf⟩ := hC.exists_nat_bool_injection_of_not_countable hunc
  have hf' : Injective fun a ↦ (⟨f a, hfC ⟨a, rfl⟩⟩ : C) := fun a b h ↦ hf congr($h)
  simpa using lift_mk_le_lift_mk_of_injective hf'

/-! ### Bernstein sets -/

section IsBernsteinSet

variable {X : Type*} {p q : Set X → Prop} {P T : Set X}

/-- Given a predicate `p` on sets, a set `T` is a *Bernstein set* if both `T` and its complement
meet every uncountable set satisfying `p`.

The classical notion in a topological space is `IsBernsteinSet IsClosed T`. In a Polish space, it is
equivalent to `IsBernsteinSet MeasurableSet T`. See `isBernsteinSet_measurableSet_iff_isClosed`. -/
structure IsBernsteinSet (p : Set X → Prop) (T : Set X) : Prop where
  /-- A Bernstein set intersects every uncountable set satisfying `p`. -/
  inter_nonempty ⦃P : Set X⦄ (hP : p P) (hPc : ¬ P.Countable) : (P ∩ T).Nonempty
  /-- The complement of a Bernstein set intersects every uncountable set satisfying `p`. -/
  sdiff_nonempty ⦃P : Set X⦄ (hP : p P) (hPc : ¬ P.Countable) : (P \ T).Nonempty

namespace IsBernsteinSet

protected lemma compl (hT : IsBernsteinSet p T) : IsBernsteinSet p Tᶜ where
  inter_nonempty := hT.sdiff_nonempty
  sdiff_nonempty P hP hPc := by simpa [sdiff_eq] using hT.inter_nonempty hP hPc

lemma of_forall_exists_subset (hT : IsBernsteinSet p T)
    (hqp : ∀ Q, q Q → ¬ Q.Countable → ∃ P ⊆ Q, p P ∧ ¬ P.Countable) : IsBernsteinSet q T where
  inter_nonempty Q hQ hQc :=
    let ⟨_, hPQ, hP, hPc⟩ := hqp Q hQ hQc
    (hT.inter_nonempty hP hPc).mono <| inter_subset_inter_left _ hPQ
  sdiff_nonempty Q hQ hQc :=
    let ⟨_, hPQ, hP, hPc⟩ := hqp Q hQ hQc
    (hT.sdiff_nonempty hP hPc).mono <| sdiff_subset_sdiff_left hPQ

@[gcongr]
protected lemma anti (hqp : ∀ Q, q Q → p Q) (hT : IsBernsteinSet p T) : IsBernsteinSet q T :=
  hT.of_forall_exists_subset fun Q hQ hQc ↦ ⟨Q, subset_rfl, hqp Q hQ, hQc⟩

lemma of_countable [Countable X] (p : Set X → Prop) (T : Set X) : IsBernsteinSet p T where
  inter_nonempty P _ hPc := (hPc P.to_countable).elim
  sdiff_nonempty P _ hPc := (hPc P.to_countable).elim

lemma countable_of_subset (hT : IsBernsteinSet p T) (hP : p P) (hPT : P ⊆ T) : P.Countable := by
  by_contra hPc
  exact (hT.sdiff_nonempty hP hPc).ne_empty (sdiff_eq_empty.2 hPT)

protected lemma nonempty [Uncountable X] (hT : IsBernsteinSet p T) (hp : p univ) : T.Nonempty :=
  (hT.inter_nonempty hp not_countable_univ).right

lemma ne_univ [Uncountable X] (hT : IsBernsteinSet p T) (hp : p univ) : T ≠ univ :=
  nonempty_compl.1 <| hT.compl.nonempty hp

end IsBernsteinSet

@[simp]
lemma isBernsteinSet_compl : IsBernsteinSet p Tᶜ ↔ IsBernsteinSet p T :=
  ⟨fun hT ↦ by simpa using hT.compl, .compl⟩

variable [TopologicalSpace X]

open Cardinal TopologicalSpace in
/-- *Existence of a Bernstein set*: if every closed uncountable set in a second countable space
has at least continuum many points, then the space has a Bernstein set.

See `exists_isBernsteinSet_isClosed` for the version in Polish spaces. -/
theorem exists_isBernsteinSet_isClosed_of_continuum_le_mk [SecondCountableTopology X]
    (hX : ∀ P : Set X, IsClosed P → ¬ P.Countable → 𝔠 ≤ #P) :
    ∃ T : Set X, IsBernsteinSet IsClosed T := by
  suffices hcard : #{P : Set X | IsClosed P} ≤ 𝔠 by
    obtain ⟨T, hT⟩ := exists_forall_mem_inter_nonempty_sdiff_nonempty
      (S := {P : Set X | IsClosed P ∧ ¬ P.Countable}) aleph0_le_continuum
      ((mk_le_mk_of_subset <| sep_subset _ _).trans hcard) fun P hP ↦ hX P hP.1 hP.2
    exact ⟨T, fun P hP hPc ↦ (hT P ⟨hP, hPc⟩).1, fun P hP hPc ↦ (hT P ⟨hP, hPc⟩).2⟩
  have : Injective fun P : {P : Set X | IsClosed P} ↦
      {n : countableBasis X | Disjoint (n : Set X) P} := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ h
    have key {P Q : Set X} (hP : IsClosed P)
        (h : ∀ n ∈ countableBasis X, Disjoint n P → Disjoint n Q) : Q ⊆ P := by
      intro x hxQ
      by_contra hxP
      obtain ⟨n, hn, hxn, hnP⟩ :=
        (isBasis_countableBasis X).exists_subset_of_mem_open hxP hP.isOpen_compl
      exact disjoint_left.1 (h n hn <| disjoint_left.2 fun y hy ↦ hnP hy) hxn hxQ
    simp only [Set.ext_iff, mem_ofPred_eq, Subtype.forall] at h
    exact Subtype.ext <| (key hQ fun n hn ↦ (h n hn).2).antisymm (key hP fun n hn ↦ (h n hn).1)
  refine (mk_le_of_injective this).trans ?_
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero mk_le_aleph0

open Cardinal in
variable (X) in
/-- *Existence of a Bernstein set under the continuum hypothesis*: assuming CH, every second
countable space has a Bernstein set.

Second countability cannot be dropped: an uncountable discrete space has no Bernstein set.

See `exists_isBernsteinSet_isClosed` for the version in Polish spaces, which doesn't need CH. -/
theorem exists_isBernsteinSet_isClosed_of_continuum_eq_aleph_one [SecondCountableTopology X]
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : ∃ T : Set X, IsBernsteinSet IsClosed T :=
  exists_isBernsteinSet_isClosed_of_continuum_le_mk fun P _ hP ↦ by
    have ch' := congr(lift $ch)
    rw [lift_continuum, lift_aleph, Ordinal.lift_one] at ch'
    rwa [ch', ← succ_aleph0, Order.succ_le_iff, ← not_le, le_aleph0_iff_set_countable]

variable (X) in
/-- *Existence of a Bernstein set*: every Polish space has a Bernstein set. -/
theorem exists_isBernsteinSet_isClosed [PolishSpace X] :
    ∃ T : Set X, IsBernsteinSet IsClosed T :=
  exists_isBernsteinSet_isClosed_of_continuum_le_mk fun _ ↦
    IsClosed.continuum_le_mk_of_not_countable

end IsBernsteinSet
