/-
Copyright (c) 2026 Vladimir Ushakov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Ushakov
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Length.AdjacentLemma

/-!
# Localization of composition series
-/

@[expose] public section

noncomputable section


variable (R : Type) [CommRing R]
variable (M : Type) [AddCommGroup M] [Module R M]

open Classical in
/-- The localization of an element of a submodule chain. -/
def localizeChainElement
    (m : MaximalSpectrum R)
    (s : CompositionSeries (Submodule R M))
    (i : Fin (s.length + 1)) :=
  localizeSubmodule R M m (s.toFun i)

open Classical in
/-- The chain obtained by localizing its submodules. -/
def localizeChain
    (m : MaximalSpectrum R)
    (s : CompositionSeries (Submodule R M)) :=
  (List.ofFn (localizeChainElement R M m s)).dedup

open Classical in
private theorem dedup_preserves_covBy
    {α : Type*} [PartialOrder α] [DecidableEq α]
    (l : List α)
    (increasing : l.Pairwise (· ≤ ·))
    (adjacent : l.IsChain (fun a b => a = b ∨ CovBy a b)) :
    l.dedup.IsChain CovBy := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    have increasingTail :=
      (List.pairwise_cons.mp increasing).2
    have adjacentTail := adjacent.tail
    have dedupTail :=
      ih increasingTail adjacentTail
    by_cases repeated : a ∈ tail
    · simpa [List.dedup_cons, repeated] using dedupTail
    · rw [List.dedup_cons]
      simp only [repeated, ite_false]
      apply dedupTail.cons
      intro b firstElement
      cases tail with
      | nil =>
        simp at firstElement
      | cons c rest =>
        have c_in_dedup :
            c ∈ (c :: rest).dedup :=
          List.mem_dedup.mpr (by simp)
        have dedupIncreasing :
            (c :: rest).dedup.Pairwise (· ≤ ·) :=
          increasingTail.sublist (List.dedup_sublist _)
        have b_in_dedup :
            b ∈ (c :: rest).dedup := by
          exact List.mem_of_mem_head? firstElement
        have c_le_b : c ≤ b := by
          have b_in_original : b ∈ c :: rest :=
            List.mem_dedup.mp b_in_dedup
          rcases List.mem_cons.mp b_in_original with equal | member
          · subst b
            exact le_rfl
          · exact (List.pairwise_cons.mp increasingTail).1 b member
        have b_le_c : b ≤ c := by
          have head_le_c :=
            dedupIncreasing.rel_head c_in_dedup
          have head_eq_b :
              (c :: rest).dedup.head? = some b := by
            simpa using firstElement
          rw [List.head?_eq_some_head
            (List.ne_nil_of_mem c_in_dedup)] at head_eq_b
          have headEquality := Option.some.inj head_eq_b
          simpa [headEquality] using head_le_c
        have b_eq_c : b = c :=
          le_antisymm b_le_c c_le_b
        subst b
        rcases adjacent.rel with equal | cover
        · exact False.elim
            (repeated (by simp [equal]))
        · exact cover

open Classical in
theorem maximality_preserved_after_localization
    (m : MaximalSpectrum R)
    (s : CompositionSeries (Submodule R M))
    (hbot : s.head = ⊥)
    (htop : s.last = ⊤) :
    (localizeChain R M m s).head? = some ⊥ ∧
    (localizeChain R M m s).getLast? = some ⊤ ∧
    (localizeChain R M m s).IsChain CovBy := by
  have localizationMonotone :
      Monotone (localizeSubmodule R M m) :=
    (Submodule.localized'gi
      (Localization m.asIdeal.primeCompl)
      m.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap m.asIdeal.primeCompl M)).gc.monotone_l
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
  have increasingDedupChain :
      (localizeChain R M m s).Pairwise (· ≤ ·) := by
    unfold localizeChain
    exact increasingChain.sublist (List.dedup_sublist _)
  constructor
  · have localizationOfZero :
        localizeSubmodule R M m s.head = ⊥ := by
      rw [hbot]
      exact Submodule.localized'_bot
        (Localization m.asIdeal.primeCompl)
        m.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap m.asIdeal.primeCompl M)
    have zeroRemains :
        ⊥ ∈ localizeChain R M m s := by
      unfold localizeChain
      rw [List.mem_dedup]
      apply List.mem_ofFn.mpr
      exact ⟨0, localizationOfZero⟩
    have firstElement_le_zero :=
      increasingDedupChain.rel_head zeroRemains
    have firstElement_eq_zero :=
      le_antisymm firstElement_le_zero bot_le
    rw [List.head?_eq_some_head]
    · exact congrArg some firstElement_eq_zero
    · exact List.ne_nil_of_mem zeroRemains
  constructor
  · have localizationOfTop :
        localizeSubmodule R M m s.last = ⊤ := by
      rw [htop]
      exact Submodule.localized'_top
        (Localization m.asIdeal.primeCompl)
        m.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap m.asIdeal.primeCompl M)
    have topRemains :
        ⊤ ∈ localizeChain R M m s := by
      unfold localizeChain
      rw [List.mem_dedup]
      apply List.mem_ofFn.mpr
      exact ⟨Fin.last s.length, localizationOfTop⟩
    have top_le_lastElement :=
      increasingDedupChain.rel_getLast topRemains
    have lastElement_eq_top :=
      le_antisymm le_top top_le_lastElement
    rw [List.getLast?_eq_some_getLast]
    · exact congrArg some lastElement_eq_top
    · exact List.ne_nil_of_mem topRemains
  · have localizedAdjacent :
        (List.ofFn (localizeChainElement R M m s)).IsChain
          (fun a b => a = b ∨ CovBy a b) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      exact localized_eq_or_covBy R M m
        (s.toFun ⟨i, by omega⟩)
        (s.toFun ⟨i + 1, by omega⟩)
        (s.step ⟨i, by omega⟩)
    unfold localizeChain
    exact dedup_preserves_covBy _
      increasingChain localizedAdjacent

open Classical in
theorem localizedChain_length_eq_moduleLength
    (m : MaximalSpectrum R)
    (s : CompositionSeries (Submodule R M))
    (hbot : s.head = ⊥)
    (htop : s.last = ⊤) :
    Module.length
      (Localization m.asIdeal.primeCompl)
      (LocalizedModule m.asIdeal.primeCompl M) =
    ((localizeChain R M m s).length - 1 : ℕ) := by
  obtain ⟨firstIsZero, lastIsTop, adjacentElements⟩ :=
    maximality_preserved_after_localization R M m s hbot htop
  have chainNonempty :
      localizeChain R M m s ≠ [] := by
    intro emptyChain
    simp [emptyChain] at firstIsZero
  let localizedSeries :
      CompositionSeries
        (Submodule
          (Localization m.asIdeal.primeCompl)
          (LocalizedModule m.asIdeal.primeCompl M)) :=
    RelSeries.fromListIsChain
      (localizeChain R M m s)
      chainNonempty
      adjacentElements
  have seriesStartsAtZero :
      localizedSeries.head = ⊥ := by
    rw [List.head?_eq_some_head chainNonempty] at firstIsZero
    simpa [localizedSeries] using Option.some.inj firstIsZero
  have seriesEndsAtTop :
      localizedSeries.last = ⊤ := by
    rw [List.getLast?_eq_some_getLast chainNonempty] at lastIsTop
    have lastElementIsTop := Option.some.inj lastIsTop
    simpa [localizedSeries, RelSeries.last,
      RelSeries.fromListIsChain, List.getLast_eq_getElem]
      using lastElementIsTop
  have seriesLength :=
    Module.length_compositionSeries
      localizedSeries seriesStartsAtZero seriesEndsAtTop
  simpa [localizedSeries] using seriesLength.symm

end
