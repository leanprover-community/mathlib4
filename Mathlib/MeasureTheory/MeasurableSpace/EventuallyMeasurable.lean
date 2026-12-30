/-
Copyright (c) 2024 Felix Weilacher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Felix Weilacher
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Filter.CountableInter

/-!
# Measurability modulo a filter

In this file we consider the general notion of measurability modulo a σ-filter.
Two important instances of this construction are null-measurability with respect to a measure,
where the filter is the collection of co-null sets, and
Baire-measurability with respect to a topology,
where the filter is the collection of comeager (residual) sets.
(not to be confused with measurability with respect to the sigma algebra
of Baire sets, which is sometimes also called this.)
TODO: Implement the latter.

## Main definitions

* `eventuallyMeasurableSpace`: A `MeasurableSpace` on a type `α` consisting of sets which are
  `Filter.EventuallyEq` to a measurable set with respect to a given `CountableInterFilter` on `α`
  and `MeasurableSpace` on `α`.
* `EventuallyMeasurableSet`: A `Prop` for sets which are measurable with respect to some
  `eventuallyMeasurableSpace`.
* `EventuallyMeasurable`: A `Prop` for functions which are measurable with respect to some
  `eventuallyMeasurableSpace` on the domain.
-/

@[expose] public section

open Filter Set MeasurableSpace

variable {α : Type*} (m : MeasurableSpace α) {s t : Set α}

/-- The `MeasurableSpace` of sets which are measurable with respect to a given σ-algebra `m`
on `α`, modulo a given σ-filter `l` on `α`. -/
@[instance_reducible]
def eventuallyMeasurableSpace (l : Filter α) [CountableInterFilter l] : MeasurableSpace α where
  MeasurableSet' s := ∃ t, MeasurableSet t ∧ s =ᶠ[l] t
  measurableSet_empty := ⟨∅, MeasurableSet.empty, .rfl⟩
  measurableSet_compl := fun _ ⟨t, ht, hts⟩ => ⟨tᶜ, ht.compl, hts.compl⟩
  measurableSet_iUnion s hs := by
    choose t ht hts using hs
    exact ⟨⋃ i, t i, MeasurableSet.iUnion ht, .countable_iUnion hts⟩

/-- We say a set `s` is an `EventuallyMeasurableSet` with respect to a given
σ-algebra `m` and σ-filter `l` if it differs from a set in `m` by a set in
the dual ideal of `l`. -/
def EventuallyMeasurableSet (l : Filter α) [CountableInterFilter l] (s : Set α) : Prop :=
  @MeasurableSet _ (eventuallyMeasurableSpace m l) s

variable {l : Filter α} [CountableInterFilter l]
variable {m}

theorem MeasurableSet.eventuallyMeasurableSet (hs : MeasurableSet s) :
    EventuallyMeasurableSet m l s :=
  ⟨s, hs, .rfl⟩

theorem le_eventuallyMeasurableSpace : m ≤ eventuallyMeasurableSpace m l :=
  fun _ hs => hs.eventuallyMeasurableSet

theorem eventuallyMeasurableSpace_mono {m' : MeasurableSpace α} (h : m ≤ m') :
    eventuallyMeasurableSpace m l ≤ eventuallyMeasurableSpace m' l :=
  fun _ ⟨t, ht, hst⟩ ↦ ⟨t, h t ht, hst⟩

theorem eventuallyMeasurableSpace_anti {l' : Filter α} [CountableInterFilter l'] (hl : l' ≤ l) :
    eventuallyMeasurableSpace m l ≤ eventuallyMeasurableSpace m l' :=
  fun _ ⟨t, ht, h⟩ ↦ ⟨t, ht, h.filter_mono hl⟩

theorem eventuallyMeasurableSet_of_mem_filter (hs : s ∈ l) : EventuallyMeasurableSet m l s :=
  ⟨univ, MeasurableSet.univ, eventuallyEqSet_univ.mpr hs⟩

/-- A set which is `EventuallyEq` to an `EventuallyMeasurableSet`
is an `EventuallyMeasurableSet`. -/
theorem EventuallyMeasurableSet.congr
    (ht : EventuallyMeasurableSet m l t) (hst : s =ᶠ[l] t) : EventuallyMeasurableSet m l s := by
  rcases ht with ⟨t', ht', htt'⟩
  exact ⟨t', ht', hst.trans htt'⟩

theorem eventuallyMeasurableSpace_le_iff {m' : MeasurableSpace α} :
    eventuallyMeasurableSpace m l ≤ eventuallyMeasurableSpace m' l ↔
      m ≤ eventuallyMeasurableSpace m' l := by
  refine ⟨le_eventuallyMeasurableSpace.trans, fun h _ ⟨s, hs, hts⟩ ↦ ?_⟩
  exact EventuallyMeasurableSet.congr (h s hs) hts

section instances

instance eventuallyMeasurableSingleton [MeasurableSingletonClass α] :
    @MeasurableSingletonClass α (eventuallyMeasurableSpace m l) :=
  @MeasurableSingletonClass.mk _ (_) <| fun x => (MeasurableSet.singleton x).eventuallyMeasurableSet

end instances

section EventuallyMeasurable

open Function

variable (m l) {β γ : Type*}

/-- We say a function is `EventuallyMeasurable` with respect to a given
σ-algebra `m` and σ-filter `l` if the preimage of any measurable set is equal to some
`m`-measurable set modulo `l`.
Warning: This is not always the same as being equal to some `m`-measurable function modulo `l`.
In general it is weaker. See `Measurable.eventuallyMeasurable_of_eventuallyEq`.
_TODO_: Add lemmas about when these are equivalent. -/
def EventuallyMeasurable [MeasurableSpace β] (f : α → β) : Prop :=
  @Measurable _ _ (eventuallyMeasurableSpace m l) _ f

variable {m l} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
  {f g : α → β} {h : β → γ}

theorem Measurable.eventuallyMeasurable (hf : Measurable f) : EventuallyMeasurable m l f :=
  hf.le le_eventuallyMeasurableSpace

theorem EventuallyMeasurable.comp
    (hh : EventuallyMeasurable mβ (l.map f) h) (hf : EventuallyMeasurable m l f) :
    EventuallyMeasurable m l (h ∘ f) := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hh hs
  exact EventuallyMeasurableSet.congr (hf ht) (eventuallyEqSet_map.mp hst)

theorem Measurable.comp_eventuallyMeasurable (hh : Measurable h) (hf : EventuallyMeasurable m l f) :
    EventuallyMeasurable m l (h ∘ f) :=
  hh.comp hf

/-- A function which is `EventuallyEq` to some `EventuallyMeasurable` function
is `EventuallyMeasurable`. -/
theorem EventuallyMeasurable.congr
    (hf : EventuallyMeasurable m l f) (hgf : g =ᶠ[l] f) : EventuallyMeasurable m l g :=
  fun _ hs => EventuallyMeasurableSet.congr (hf hs)
    (hgf.preimage _)

/-- A function which is `EventuallyEq` to some `Measurable` function is `EventuallyMeasurable`. -/
theorem Measurable.eventuallyMeasurable_of_eventuallyEq
    (hf : Measurable f) (hgf : g =ᶠ[l] f) : EventuallyMeasurable m l g :=
  hf.eventuallyMeasurable.congr hgf

end EventuallyMeasurable
