/-
Copyright (c) 2025 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Product of bernoulli distributions on a set

This file defines the product of bernoulli distributions on a set as a measure on sets.
For a set `u : Set ι` and `p` between `0` and `1`, this is the measure on `Set ι` such that each
`i ∈ u` belongs to the random set with probability `p`, and each `i ∉ u` doesn't belong to it.

## Notation

`setBer(u, p)` is the product of `p`-Bernoulli distributions on `u`.

## TODO

It is painful to convert from `unitInterval` to `ENNReal`. Should we introduce a coercion or
explicit operation (like `unitInterval.toNNReal`, note the lack of dot notation!)?
-/

public section

open MeasureTheory Measure unitInterval
open scoped ENNReal Finset

namespace ProbabilityTheory
variable {ι Ω : Type*} {m : MeasurableSpace Ω} {X Y : Ω → Set ι} {s t u : Set ι} {i : ι} {p : I}
  {P : Measure Ω}

variable (u p) in
/-- The product of bernoulli distributions with parameter `p` on the set `u : Set V` is the measure
on `Set V` such that each element of `u` is taken with probability `p`, and the elements outside of
`u` are never taken. -/
@[expose]
noncomputable def setBernoulli : Measure (Set ι) :=
  .comap (fun s i ↦ i ∈ s) <| infinitePi fun i : ι ↦ Ber(i ∈ u, False, p)

@[inherit_doc] scoped notation "setBer(" u ", " p ")" => setBernoulli u p

instance : IsProbabilityMeasure setBer(u, p) :=
  MeasurableEquiv.setOfPred.symm.measurableEmbedding.isProbabilityMeasure_comap <|
    .of_forall fun P ↦ ⟨{i | P i}, rfl⟩

variable (u p) in
lemma setBernoulli_eq_map :
    setBer(u, p) = .map (fun p : ι → Prop ↦ {i | p i})
      (infinitePi fun i : ι ↦ Ber(i ∈ u, False, p)) :=
  MeasurableEquiv.setOfPred.comap_symm

lemma setBernoulli_apply (S : Set (Set ι)) :
    setBer(u, p) S = (infinitePi fun i ↦ Ber(i ∈ u, False, p)) ((fun t i ↦ i ∈ t) '' S) :=
  MeasurableEquiv.setOfPred.symm.measurableEmbedding.comap_apply ..

lemma setBernoulli_apply' (S : Set (Set ι)) :
    setBer(u, p) S = (infinitePi fun i ↦ Ber(i ∈ u, False, p)) ((fun p ↦ {i | p i}) ⁻¹' S) :=
  MeasurableEquiv.setOfPred.symm.comap_apply ..

variable (u) in
@[simp] lemma setBernoulli_zero : setBer(u, 0) = dirac ∅ := by simp [setBernoulli_eq_map]

variable (u) in
@[simp] lemma setBernoulli_one : setBer(u, 1) = dirac u := by simp [setBernoulli_eq_map]

lemma _root_.MeasureTheory.measurePreserving_mem_setBernoulli (u : Set ι) (p : I) (i : ι) :
    MeasurePreserving (fun s : Set ι ↦ i ∈ s) setBer(u, p) Ber(i ∈ u, False, p) where
  measurable := by fun_prop
  map_eq := by
    simp (disch := fun_prop) [setBernoulli_eq_map, map_map, Function.comp_def, infinitePi_map_eval]

@[fun_prop]
lemma HasLaw.mem_of_setBernoulli (hX : HasLaw X setBer(u, p) P) (i : ι) :
    HasLaw (i ∈ X ·) Ber(i ∈ u, False, p) P :=
  (measurePreserving_mem_setBernoulli u p i).comp_hasLaw hX

lemma setBernoulli_mem_of_mem (p : I) (hi : i ∈ u) :
    setBer(u, p) {s | i ∈ s} = toNNReal p := by
  simpa [hi] using (measurePreserving_mem_setBernoulli u p i).hasLaw.measure_eq (p := id) (by simp)

lemma HasLaw.measure_mem_of_mem_of_setBernoulli
    (p : I) (hi : i ∈ u) (hX : HasLaw X setBer(u, p) P) :
    P {ω | i ∈ X ω} = toNNReal p := by
  simpa [hi] using (hX.mem_of_setBernoulli i).measure_eq (p := id)

lemma setBernoulli_real_mem_of_mem (p : I) (hi : i ∈ u) :
    setBer(u, p).real {s | i ∈ s} = p := by
  simp [measureReal_def, setBernoulli_mem_of_mem p hi]

lemma HasLaw.measureReal_mem_of_mem_of_setBernoulli
    (p : I) (hi : i ∈ u) (hX : HasLaw X setBer(u, p) P) :
    P.real {ω | i ∈ X ω} = p := by
  simpa [hi] using (hX.mem_of_setBernoulli i).measureReal_eq (p := id)

lemma setBernoulli_mem_of_notMem (p : I) (hi : i ∉ u) :
    setBer(u, p) {s | i ∈ s} = 0 := by
  simpa [hi] using (measurePreserving_mem_setBernoulli u p i).hasLaw.measure_eq (p := id) (by simp)

lemma HasLaw.measure_mem_of_notMem_of_setBernoulli
    (p : I) (hi : i ∉ u) (hX : HasLaw X setBer(u, p) P) :
    P {ω | i ∈ X ω} = 0 := by
  simpa [hi] using (hX.mem_of_setBernoulli i).measure_eq (p := id)

lemma setBernoulli_real_mem_of_notMem (p : I) (hi : i ∉ u) :
    setBer(u, p).real {s | i ∈ s} = 0 := by
  simp [measureReal_def, setBernoulli_mem_of_notMem p hi]

lemma HasLaw.measureReal_mem_of_notMem_of_setBernoulli
    (p : I) (hi : i ∉ u) (hX : HasLaw X setBer(u, p) P) :
    P.real {ω | i ∈ X ω} = 0 := by
  simpa [hi] using (hX.mem_of_setBernoulli i).measureReal_eq (p := id)

lemma HasLaw.indicator_const_of_setBernoulli_of_mem (hi : i ∈ u) {S : Ω → Set ι} {M : Type*}
    [Zero M] [MeasurableSpace M] (c : M) (hS : HasLaw S setBer(u, p) P) :
    HasLaw ({ω | i ∈ S ω}.indicator (fun _ ↦ c)) Ber(c, 0, p) P := by
  have hP : IsProbabilityMeasure P := hS.isProbabilityMeasure
  convert hasLaw_indicator_bernoulliMeasure (s := {ω | i ∈ S ω}) c (by measurability)
  rw [hS.measureReal_mem_of_mem_of_setBernoulli p hi]

lemma HasLaw.indicator_one_of_setBernoulli_of_mem (hi : i ∈ u) {S : Ω → Set ι} {M : Type*} [Zero M]
    [One M] [MeasurableSpace M] (hS : HasLaw S setBer(u, p) P) :
    HasLaw ({ω | i ∈ S ω}.indicator (1 : Ω → M)) Ber(1, 0, p) P :=
  hS.indicator_const_of_setBernoulli_of_mem hi 1

lemma HasLaw.indicator_of_setBernoulli_of_notMem (hi : i ∉ u) {S : Ω → Set ι} {M : Type*} [Zero M]
    [MeasurableSpace M] (hS : HasLaw S setBer(u, p) P) (f : Ω → M) :
    HasLaw ({ω | i ∈ S ω}.indicator f) (dirac 0) P := by
  have := hS.isProbabilityMeasure
  refine hasLaw_dirac_of_ae_eq (indicator_meas_zero ?_)
  rw [hS.measure_mem_of_notMem_of_setBernoulli p hi]

section Countable
variable [Countable ι]

lemma setBernoulli_ae_subset : ∀ᵐ s ∂setBer(u, p), s ⊆ u := by
  simp only [Filter.Eventually, mem_ae_iff, Set.compl_ofPred, Set.not_subset_iff_exists_mem_notMem,
    Set.ofPred_exists, Set.ofPred_and, measure_iUnion_null_iff]
  rintro i
  by_cases hi : i ∈ u
  · simp [*]
  calc
    setBer(u, p) ({s | i ∈ s} ∩ {s | i ∉ u})
    _ = setBer(u, p) {s | i ∈ s} := by simp [hi]
    _ = infinitePi (fun i ↦ Ber(i ∈ u, False, p)) (cylinder {i} {fun _ ↦ True}) := by
      rw [setBernoulli_apply']; congr!; ext; simp [funext_iff]
    _ = 0 := by simp [infinitePi_cylinder, hi]

lemma HasLaw.ae_subset_of_setBernoulli (hX : HasLaw X setBer(u, p) P) : ∀ᵐ ω ∂P, X ω ⊆ u :=
  (hX.ae_iff <| by fun_prop).2 setBernoulli_ae_subset

@[deprecated (since := "2026-11-19")] alias IsSetBernoulli.ae_subset :=
  HasLaw.ae_subset_of_setBernoulli

@[simp]
lemma setBernoulli_singleton_of_not_subset {s : Set ι} (p : I) (hs : ¬ s ⊆ u) :
    setBer(u, p) {s} = 0 :=
  Measure.mono_null (by simpa) setBernoulli_ae_subset

/-- `setBer(u, p)` only gives mass to families of sets contained in `u`. -/
lemma setBernoulli_apply_eq_apply_subsets (u : Set ι) (p : I) (S : Set (Set ι)) :
    setBer(u, p) S = setBer(u, p) { s ∈ S | s ⊆ u} := by
  apply (measure_eq_measure_of_null_sdiff (by grind) ?_).symm
  exact Measure.mono_null (by grind) setBernoulli_ae_subset

lemma map_ncard_setBernoulli_apply (u : Set ι) (p : I) (s : Set ℕ) :
    (setBer(u, p).map Set.ncard) s = setBer(u, p) {t ⊆ u | t.ncard ∈ s} := by
  rw [map_apply (by fun_prop) .of_discrete, setBernoulli_apply_eq_apply_subsets]
  simp [And.comm]

variable (p) in
@[simp] lemma setBernoulli_singleton (hsu : s ⊆ u) (hu : u.Finite) :
    setBer(u, p) {s} = toNNReal p ^ s.ncard * toNNReal (σ p) ^ (u \ s).ncard := by
  classical
  lift u to Finset ι using hu
  calc
    setBer(u, p) {s}
    _ = ∏' i, ((if i ∈ u ↔ i ∈ s then (toNNReal p : ℝ≥0∞) else 0) +
          if i ∈ s then 0 else (toNNReal (σ p) : ℝ≥0∞)) := by
      simp [setBernoulli_apply, Set.image_singleton, Set.indicator, bernoulliMeasure_def]
    _ = ∏ i ∈ u, (if i ∈ s then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞)) := by
      rw [tprod_eq_prod, Finset.prod_congr rfl] <;>
        simp +contextual [ite_add_ite, mt (@hsu _), ← ENNReal.coe_add]
    _ = toNNReal p ^ s.ncard * toNNReal (σ p) ^ (↑u \ s).ncard := by
      simp [Finset.prod_ite, ← Set.ncard_coe_finset, Set.ofPred_and,
        Set.inter_eq_right.2 hsu, ← Set.compl_ofPred, Set.sdiff_eq_compl_inter, Set.inter_comm]

@[simp]
lemma setBernoulli_real_singleton (p : I) (hsu : s ⊆ u) (hu : u.Finite) :
    setBer(u, p).real {s} = p ^ s.ncard * (1 - p : ℝ) ^ (u \ s).ncard := by
  simp [measureReal_def, setBernoulli_singleton p hsu hu]

lemma map_ncard_setBernoulli_real_singleton {u : Set ι} (hu : u.Finite) (p : I) (k : ℕ) :
    (setBer(u, p).map Set.ncard).real {k} =
      (u.ncard.choose k) * p ^ k * (1 - p) ^ (u.ncard - k) := by
  have : {s ⊆ u | s.ncard ∈ ({k} : Set ℕ)}.Finite := hu.finite_subsets.subset (by grind)
  rw [measureReal_def, map_ncard_setBernoulli_apply, ← measureReal_def,
    ← Set.biUnion_of_singleton (Set.ofPred _)]
  simp_rw [← this.mem_toFinset]
  rw [measureReal_biUnion_finset (by simp) (by simp)]
  have h1 s (hs : s ∈ this.toFinset) :
      setBer(u, p).real {s} = p ^ k * (1 - p) ^ (u.ncard - k) := by
    simp only [Set.mem_singleton_iff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs
    rw [setBernoulli_real_singleton _ hs.1 hu, Set.ncard_sdiff' hs.1 hu, hs.2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_assoc,
    ← Set.ncard_eq_toFinset_card _ _]
  simp [Set.ncard_powerset_ncard, hu]

lemma map_ncard_setBernoulli_singleton {u : Set ι} (hu : u.Finite) (p : I) (k : ℕ) :
    (setBer(u, p).map Set.ncard) {k} =
      ENNReal.ofReal ((u.ncard.choose k) * p ^ k * (1 - p) ^ (u.ncard - k)) := by
  rw [← ENNReal.ofReal_toReal (a := (Measure.map _ _) _) (by simp), ← measureReal_def,
    map_ncard_setBernoulli_real_singleton hu]

@[simp]
lemma setBernoulli_empty : setBer((∅ : Set ι), p) = dirac ∅ := by
  ext s hs
  rw [setBernoulli_apply_eq_apply_subsets]
  by_cases h : ∅ ∈ s
  · have : {t | t ∈ s ∧ t ⊆ ∅} = {∅} := by grind
    simp_all
  · have : {t | t ∈ s ∧ t ⊆ ∅} = ∅ := by grind
    rw [this]
    simp_all

end Countable

/-- If `X` is a product of independent Bernoulli random variables over a set `s`,
then `X ∩ u` is a product of independent Bernoulli random variables over `s ∩ u`. -/
lemma HasLaw.setBernoulli_inter (hX : HasLaw X setBer(s, p) P) (u : Set ι) :
    HasLaw (fun ω ↦ (X ω) ∩ u) setBer(s ∩ u, p) P where
  map_eq := by
    change map ((· ∩ u) ∘ X) P = _
    have h1 : (fun x ↦ x ∩ u) ∘ (fun p : ι → Prop ↦ {i | p i}) =
        (fun p ↦ {i | p i}) ∘ (fun p i ↦ p i ∧ i ∈ u) := by ext; simp
    rw [← AEMeasurable.map_map_of_aemeasurable, hX.map_eq, setBernoulli_eq_map,
      setBernoulli_eq_map, map_map, h1, ← map_map,
      infinitePi_map_pi (f := fun i p ↦ p ∧ i ∈ u) (μ := fun i ↦ Ber(i ∈ s, False, p))]
    · congrm map _ (infinitePi fun i ↦ ?_)
      apply eq_bernoulliMeasure <;> simp +contextual
    all_goals fun_prop

/-- If `X` is a product of independent Bernoulli random variables over a set `s` and `t` and `u`
are disjoint sets, then `X ∩ t` and `X ∩ u` are independent. -/
lemma HasLaw.indepFun_setBernoulli_inter [Countable ι]
    (hX : HasLaw X setBer(s, p) P) (htu : Disjoint t u) :
    (X · ∩ t) ⟂ᵢ[P] (X · ∩ u) := by
  have := hX.isProbabilityMeasure
  have h1 v : (X · ∩ v) =
      (fun p ↦ {i | ∃ (h : i ∈ v), p ⟨i, h⟩}) ∘ (fun ω (i : v) ↦ i.val ∈ (X ω)) := by ext; grind
  simp_rw [h1]
  apply IndepFun.comp₀
  any_goals fun_prop
  any_goals exact Measurable.aemeasurable (by fun_prop)
  refine iIndepFun.indepFun_set₀ (X := fun i ω ↦ i ∈ (X ω)) htu ?_ (by fun_prop)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ (by fun_prop)]
  have h1 : (fun ω i ↦ i ∈ (X ω)) = (fun s i ↦ i ∈ s) ∘ X := by ext; grind
  have h2 i : (fun ω ↦ i ∈ (X ω)) = (fun s ↦ i ∈ s) ∘ X := by ext; grind
  have h3 : ((fun (s : Set ι) i ↦ i ∈ s) ∘ fun p ↦ {i | p i}) = id := by ext; simp
  have h4 i : ((fun (s : Set ι) ↦ i ∈ s) ∘ fun (p : ι → Prop) ↦ {i | p i}) = fun p ↦ p i := by
    ext; simp
  rw [h1, ← AEMeasurable.map_map_of_aemeasurable, hX.map_eq, setBernoulli_eq_map, map_map, h3,
    map_id]
  · congrm infinitePi fun i ↦ ?_
    rw [h2, ← AEMeasurable.map_map_of_aemeasurable, hX.map_eq, setBernoulli_eq_map, map_map, h4,
      infinitePi_map_eval]
    all_goals fun_prop
  all_goals fun_prop

lemma IndepFun.hasLaw_union_setBernoulli [Countable ι] (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X setBer(s, p) P) (hY : HasLaw Y setBer(t, p) P) (hst : Disjoint s t) :
    HasLaw (fun ω ↦ X ω ∪ Y ω) setBer(s ∪ t, p) P where
  map_eq := by
    have := hX.isProbabilityMeasure
    have :
        (Function.uncurry (· ∪ ·)) ∘
          (Prod.map (fun (p : ι → Prop) ↦ {i | p i}) fun (p : ι → Prop) ↦ {i | p i}) =
        (fun p ↦ {i | p i}) ∘ ((fun p i ↦ (p i).1 ∨ (p i).2) ∘ fun p i ↦ (p.1 i, p.2 i)) := by
      ext; grind
    rw [show (fun ω ↦ X ω ∪ Y ω) = (· ∪ ·).uncurry ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable, (hXY.hasLaw_prod hX hY).map_eq, setBernoulli_eq_map,
      setBernoulli_eq_map, map_prod_map, map_map, this, ← map_map, setBernoulli_eq_map,
      ← map_map, infinitePi_prod_infinitePi,
      infinitePi_map_pi (f := fun _ p ↦ (p.1 ∨ p.2))
        (μ := fun i ↦ Ber(i ∈ s, False, p).prod Ber(i ∈ t, False, p))]
    · congrm map _ (infinitePi fun i ↦ ?_)
      by_cases hi1 : i ∈ s <;> by_cases hi2 : i ∈ t
      · grind
      · simp [hi2, prod_dirac]
      · simp [hi1, dirac_prod]
      · simp [hi1, hi2, dirac_prod_dirac]
    all_goals fun_prop

lemma HasLaw.hasLaw_indicator_infinitePi_ite_of_setBernoulli [DecidablePred (· ∈ u)]
    {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Zero M] (c : M)
    {S : Ω → Set ι} (hS : HasLaw S setBer(u, p) P) :
    HasLaw (fun ω i ↦ {ω' | i ∈ S ω'}.indicator (fun _ ↦ c) ω)
      (infinitePi (fun i ↦ if i ∈ u then Ber(c, 0, p) else dirac 0)) P := by
  classical
  have : (fun ω i ↦ {ω' | i ∈ S ω'}.indicator (fun _ ↦ c) ω) =
      (fun s i ↦ if i ∈ s then c else 0) ∘ S := by ext ω i; by_cases h : i ∈ S ω <;> simp [h]
  rw [this]
  constructor
  · exact Measurable.comp_aemeasurable
      (.of_eval fun i ↦ .ite (by measurability) (by fun_prop) (by fun_prop))
      hS.aemeasurable
  have : (fun s i ↦ if i ∈ s then c else 0) ∘ (fun (p : ι → Prop) ↦ {i | p i}) =
      fun p i ↦ if p i then c else 0 := by ext; simp
  rw [← AEMeasurable.map_map_of_aemeasurable, hS.map_eq, setBernoulli_eq_map, map_map, this,
    infinitePi_map_pi (f := fun x q ↦ if q then c else 0) (μ := fun i ↦ Ber(i ∈ u, False, p))]
  · congr with i : 1
    split_ifs with hi <;> simp [hi]
  any_goals fun_prop
  · exact (.of_eval fun i ↦ .ite (by measurability) (by fun_prop) (by fun_prop))
  · exact Measurable.aemeasurable
      (.of_eval fun i ↦ .ite (by measurability) (by fun_prop) (by fun_prop))

lemma HasLaw.hasLaw_indicator_one_infinitePi_ite_of_setBernoulli [DecidablePred (· ∈ u)]
    {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Zero M] [One M]
    {S : Ω → Set ι} (hS : HasLaw S setBer(u, p) P) :
    HasLaw (fun ω i ↦ {ω' | i ∈ S ω'}.indicator (1 : Ω → M) ω)
      (infinitePi (fun i ↦ if i ∈ u then Ber(1, 0, p) else dirac 0)) P :=
  hS.hasLaw_indicator_infinitePi_ite_of_setBernoulli 1

/-! ### Bernoulli random variables -/

variable (X u p P) in
/-- A random variable `X : Ω → Set ι` is `p`-bernoulli on a set `u : Set ι` if its distribution is
the product over `u` of `p`-bernoulli distributions. -/
@[deprecated HasLaw +typeChanged (since := "2026-11-19")]
abbrev IsSetBernoulli : Prop := HasLaw X setBer(u, p) P

@[deprecated hasLaw_congr +typeChanged (since := "2026-11-19")]
lemma isSetBernoulli_congr (hXY : X =ᵐ[P] Y) : IsSetBernoulli X u p P ↔ IsSetBernoulli Y u p P :=
  hasLaw_congr hXY

end ProbabilityTheory
