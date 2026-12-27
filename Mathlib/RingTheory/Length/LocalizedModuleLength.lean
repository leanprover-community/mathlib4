/-
Copyright (c) 2026 Vladimir Ushakov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Ushakov
-/
module

public import Mathlib.RingTheory.Length.LocalizedChain
public import Mathlib.RingTheory.Length.SurviveLemma
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENat

/-!
# Module length as a sum of localized lengths
-/

@[expose] public section

noncomputable section

open scoped BigOperators

variable (R : Type) [CommRing R]
variable (M : Type) [AddCommGroup M] [Module R M]

open Classical in
/-- The strict links of a chain that remain strict after localization. -/
def survivingLinks
    (m : MaximalSpectrum R)
    (s : CompositionSeries (Submodule R M)) :
    Finset (Fin s.length) :=
  Finset.univ.filter fun i =>
    localizeSubmodule R M m (s.toFun i.castSucc) ≠
      localizeSubmodule R M m (s.toFun i.succ)

open Classical in
theorem each_link_survives_uniquely
    (s : CompositionSeries (Submodule R M))
    (i : Fin s.length) :
    ∃! m : MaximalSpectrum R,
      i ∈ survivingLinks R M m s := by
  simpa [survivingLinks] using
    exists_unique_surviving_localization R M
      (s.toFun i.castSucc)
      (s.toFun i.succ)
      (s.step i)

open Classical in
/-- The maximal ideal at which a given strict link survives. -/
def survivingIdeal
    (s : CompositionSeries (Submodule R M))
    (i : Fin s.length) : MaximalSpectrum R :=
  Classical.choose (each_link_survives_uniquely R M s i)

open Classical in
theorem mem_survivingLinks_iff
    (s : CompositionSeries (Submodule R M))
    (i : Fin s.length)
    (m : MaximalSpectrum R) :
    i ∈ survivingLinks R M m s ↔
      survivingIdeal R M s i = m := by
  have specification :=
    Classical.choose_spec
      (each_link_survives_uniquely R M s i)
  constructor
  · intro survives
    exact (specification.2 m survives).symm
  · intro equality
    rw [← equality]
    exact specification.1

open Classical in
private def countStrictLinks
    {α : Type*} [DecidableEq α] :
    List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
      (if a = b then 0 else 1) +
        countStrictLinks (b :: rest)

open Classical in
private theorem dedup_length_eq_countStrictLinks
    {α : Type*} [PartialOrder α] [DecidableEq α]
    (l : List α)
    (increasing : l.Pairwise (· ≤ ·)) :
    l.dedup.length - 1 = countStrictLinks l := by
  induction l with
  | nil => simp [countStrictLinks]
  | cons a tail ih =>
    cases tail with
    | nil => simp [countStrictLinks]
    | cons b rest =>
      have increasingTail :=
        (List.pairwise_cons.mp increasing).2
      have tailEquality := ih increasingTail
      have repeated_iff :
          a ∈ b :: rest ↔ a = b := by
        constructor
        · intro member
          have a_le_b :=
            (List.pairwise_cons.mp increasing).1 b
              (by simp)
          rcases List.mem_cons.mp member with equal | member
          · exact equal
          · have b_le_a :=
              (List.pairwise_cons.mp increasingTail).1
                a member
            exact le_antisymm a_le_b b_le_a
        · intro equal
          simp [equal]
      have tailNonempty :
          (b :: rest).dedup ≠ [] :=
        List.ne_nil_of_mem
          (List.mem_dedup.mpr (by simp : b ∈ b :: rest))
      have positiveLength :
          0 < (b :: rest).dedup.length :=
        List.length_pos_iff.mpr tailNonempty
      by_cases equal : a = b
      · have repeated := repeated_iff.mpr equal
        simpa [List.dedup_cons, repeated,
          countStrictLinks, equal] using tailEquality
      · have notRepeated : a ∉ b :: rest :=
          fun member => equal (repeated_iff.mp member)
        rw [List.dedup_cons]
        simp only [notRepeated, ite_false,
          List.length_cons, countStrictLinks, equal]
        omega

open Classical in
private theorem countStrictLinks_ofFn
    {α : Type*} [DecidableEq α]
    (n : ℕ) (f : Fin (n + 1) → α) :
    countStrictLinks (List.ofFn f) =
      (Finset.univ.filter
        (fun i : Fin n =>
          f i.castSucc ≠ f i.succ)).card := by
  induction n with
  | zero =>
    simp [List.ofFn_succ, countStrictLinks]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [countStrictLinks]
    have tailCount :=
      ih (fun i : Fin (n + 1) => f i.succ)
    rw [List.ofFn_succ] at tailCount
    rw [tailCount]
    simp only [Finset.card_eq_sum_ones,
      Finset.sum_filter]
    rw [Fin.sum_univ_succ]
    simp
    by_cases h : f 0 = f 1 <;> simp [h]

open Classical in
theorem localized_length_eq_survivingLinks
    (m : MaximalSpectrum R)
    (s : CompositionSeries (Submodule R M))
    (hbot : s.head = ⊥)
    (htop : s.last = ⊤) :
    Module.length
      (Localization m.asIdeal.primeCompl)
      (LocalizedModule m.asIdeal.primeCompl M) =
        ((survivingLinks R M m s).card : ℕ∞) := by
  have localizationMonotone :
      Monotone (localizeSubmodule R M m) :=
    (Submodule.localized'gi
      (Localization m.asIdeal.primeCompl)
      m.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap
        m.asIdeal.primeCompl M)).gc.monotone_l
  have chainMonotone :
      Monotone (localizeChainElement R M m s) :=
    localizationMonotone.comp
      (CompositionSeries.strictMono s).monotone
  have increasingChain :
      (List.ofFn (localizeChainElement R M m s)).Pairwise
        (· ≤ ·) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact chainMonotone hij.le
  rw [localizedChain_length_eq_moduleLength
    R M m s hbot htop]
  unfold localizeChain
  rw [dedup_length_eq_countStrictLinks _
    increasingChain]
  rw [countStrictLinks_ofFn]
  rfl

open Classical in
theorem sum_survivingLinks
    (s : CompositionSeries (Submodule R M)) :
    (∑' m : MaximalSpectrum R,
      ((survivingLinks R M m s).card : ℕ∞)) =
        (s.length : ℕ∞) := by
  let f := survivingIdeal R M s
  let ideals : Finset (MaximalSpectrum R) :=
    Finset.univ.image f
  have fiberEquality (m : MaximalSpectrum R) :
      survivingLinks R M m s =
        Finset.univ.filter (fun i => f i = m) := by
    ext i
    simpa [f] using
      mem_survivingLinks_iff R M s i m
  have outsideImageZero :
      ∀ m ∉ ideals,
        ((survivingLinks R M m s).card : ℕ∞) = 0 := by
    intro m outside
    have emptyFiber :
        survivingLinks R M m s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i member
      apply outside
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ i,
        (mem_survivingLinks_iff R M s i m).mp member⟩
    simp [emptyFiber]
  rw [tsum_eq_sum outsideImageZero]
  have mapsTo :
      ∀ i ∈ (Finset.univ : Finset (Fin s.length)),
        f i ∈ ideals := by
    intro i member
    exact Finset.mem_image.mpr ⟨i, member, rfl⟩
  have sumFibers :=
    Finset.sum_fiberwise_of_maps_to
      mapsTo (fun _ : Fin s.length => (1 : ℕ∞))
  calc
    (∑ m ∈ ideals,
        ((survivingLinks R M m s).card : ℕ∞)) =
      ∑ m ∈ ideals,
        ∑ i ∈ Finset.univ.filter (fun i => f i = m),
          (1 : ℕ∞) := by
            apply Finset.sum_congr rfl
            intro m _
            rw [fiberEquality m]
            simp
    _ = ∑ i : Fin s.length, (1 : ℕ∞) :=
      sumFibers
    _ = (s.length : ℕ∞) := by simp

open Classical in
theorem length_eq_sum_localized_lengths
    (finiteLength : IsFiniteLength R M) :
    Module.length R M =
      ∑' m : MaximalSpectrum R,
        Module.length
          (Localization m.asIdeal.primeCompl)
          (LocalizedModule m.asIdeal.primeCompl M) := by
  have compositionSeriesExists :
      ∃ s : CompositionSeries (Submodule R M),
        s.head = ⊥ ∧ s.last = ⊤ := by
    exact isFiniteLength_iff_exists_compositionSeries.mp finiteLength
  obtain ⟨s, hbot, htop⟩ :=
    compositionSeriesExists
  calc
    Module.length R M =
        (s.length : ℕ∞) :=
      (Module.length_compositionSeries s hbot htop).symm
    _ = ∑' m : MaximalSpectrum R,
        ((survivingLinks R M m s).card : ℕ∞) :=
      (sum_survivingLinks R M s).symm
    _ = ∑' m : MaximalSpectrum R,
        Module.length
          (Localization m.asIdeal.primeCompl)
          (LocalizedModule m.asIdeal.primeCompl M) := by
      apply tsum_congr
      intro m
      exact
        (localized_length_eq_survivingLinks
          R M m s hbot htop).symm

end
