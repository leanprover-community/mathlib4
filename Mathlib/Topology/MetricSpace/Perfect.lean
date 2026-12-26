/-
Copyright (c) 2022 Felix Weilacher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Felix Weilacher
-/
module

public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Perfect

import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.Metrizable.Real

/-!
# Perfect Sets

In this file we define properties of `Perfect` subsets of a metric space,
including a version of the Cantor-Bendixson Theorem.

## Main Statements

* `Perfect.exists_nat_bool_injection`: A perfect nonempty set in a complete metric space
  admits an embedding from the Cantor space.
* `exists_bernstein_set`: Existence of a Bernstein set in a Polish space.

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

open Cardinal TopologicalSpace in
/-- Existence of a **Bernstein set**: every Polish space has a subset such that neither it nor
its complement contains an uncountable closed set. -/
theorem exists_bernstein_set (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    ∃ T : Set X, ∀ P : Set X, IsClosed P → ¬ P.Countable → (P ∩ T).Nonempty ∧ (P \ T).Nonempty := by
  let ι := {P : Set X // IsClosed P ∧ ¬ P.Countable}
  have hι : #(ι × Bool) ≤ 𝔠 := by
    have h₁ : #ι ≤ 𝔠 := by
      have : Injective fun P : ι ↦ {n : countableBasis X | Disjoint (n : Set X) P} := by
        rintro ⟨P, hP, _⟩ ⟨Q, hQ, _⟩ h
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
    rw [mk_prod, ← continuum_mul_self]
    exact mul_le_mul' (lift_le_continuum.2 h₁)
      (lift_le_continuum.2 <| mk_le_aleph0.trans aleph0_le_continuum)
  obtain ⟨x, hx, hxP⟩ := Cardinal.exists_injective_forall_mem
      (s := fun i : ι × Bool ↦ (i.1 : Set X)) <| by
    rintro ⟨⟨P, hP, hPc⟩, b⟩
    obtain ⟨g, hgP, -, hg⟩ := hP.exists_nat_bool_injection_of_not_countable hPc
    have hgP' : Injective fun a ↦ (⟨g a, hgP ⟨a, rfl⟩⟩ : P) :=
      fun a b h ↦ hg <| congrArg Subtype.val h
    simp only [lift_id]
    exact hι.trans <| by simpa using lift_mk_le_lift_mk_of_injective hgP'
  refine ⟨range fun i : ι ↦ x (i, true), fun P hP hPc ↦
    ⟨⟨x (⟨P, hP, hPc⟩, true), hxP (⟨P, hP, hPc⟩, true), ⟨P, hP, hPc⟩, rfl⟩,
      x (⟨P, hP, hPc⟩, false), hxP (⟨P, hP, hPc⟩, false), ?_⟩⟩
  rintro ⟨i, hi⟩
  simpa using hx hi
