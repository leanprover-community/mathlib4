/-
Copyright (c) 2025 Matteo Cipollina, Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Michail Karatarakis
-/
module

public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Quiver periodicity and aperiodicity

The _period_ of a vertex `i` of a quiver is the greatest common divisor of the lengths of the
cycles at `i`. In a strongly connected quiver the period does not depend on the vertex, and is
called the _index of imprimitivity_; a quiver is _aperiodic_ when it equals `1`.

## Main definitions

* `Quiver.cycleLengths i`: the additive submonoid of `ℕ` of the lengths of the cycles at `i`,
  including the trivial one.
* `Quiver.period i`: the period of `i`, i.e. the gcd of `Quiver.cycleLengths i`.
* `Quiver.imprimitivityIndex V`: the common period of the vertices of a strongly connected
  quiver.
* `Quiver.IsAperiodic V`: predicate for the index of imprimitivity to be `1`.
* `Quiver.IsCyclicPartition f`: predicate for `f` to send each edge from one class to the next,
  cyclically.

## Main statements

* `Quiver.dvd_period_iff`: `period i` is the greatest common divisor of the cycle lengths at `i`.
* `Quiver.eventually_mem_cycleLengths`: `period i = 1` if and only if every sufficiently large
  natural number is a cycle length at `i`.
* `Quiver.period_congr`: in a strongly connected quiver all vertices have the same period.
* `Quiver.exists_isCyclicPartition`: a strongly connected quiver admits a cyclic partition into
  `imprimitivityIndex V` classes.

## Tags

quiver, aperiodic, primitive matrix, Perron–Frobenius theorem

## References

* {cite "seneta2006"}[E. Seneta, _Non-negative Matrices and Markov Chains_]
-/

@[expose] public section

open Filter

namespace Quiver

variable {V : Type*} [Quiver V] {i j : V} {a k m n : ℕ}

/-! ## Cycle lengths -/

/-- The lengths of the cycles at a vertex `i`, including the trivial cycle of length `0`. They form
an additive submonoid of `ℕ`, since cycles at `i` can be concatenated. -/
def cycleLengths (i : V) : AddSubmonoid ℕ where
  carrier := {k | ∃ p : Path i i, p.length = k}
  zero_mem' := ⟨.nil, rfl⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p.comp q, by simp⟩

lemma mem_cycleLengths_iff : k ∈ cycleLengths i ↔ ∃ p : Path i i, p.length = k := Iff.rfl

lemma mul_mem_cycleLengths_of_left (ha : a ∈ cycleLengths i) (m : ℕ) : a * m ∈ cycleLengths i := by
  simpa [mul_comm] using nsmul_mem ha m

lemma mul_mem_cycleLengths_of_right (ha : a ∈ cycleLengths i) (m : ℕ) :
    m * a ∈ cycleLengths i := by
  simpa using nsmul_mem ha m

/-- A cycle obtained by composing `p` with a path `s` back to the base point. -/
lemma length_comp_mem_cycleLengths {v : V} (p : Path i v) (s : Path v i) :
    (p.comp s).length ∈ cycleLengths i :=
  ⟨p.comp s, rfl⟩

/-! ## The period of a vertex -/

/-- The period of a vertex `i`: the greatest common divisor of the lengths of the cycles at `i`.

If the only cycle at `i` is the trivial one, this is `0`. -/
noncomputable def period (i : V) : ℕ := Nat.setGcd (cycleLengths i)

/-- The period divides every cycle length. -/
lemma period_dvd_of_mem_cycleLengths (hk : k ∈ cycleLengths i) : period i ∣ k :=
  Nat.setGcd_dvd_of_mem hk

/-- The characterizing property of `period`: it is the greatest common divisor of the cycle
lengths. -/
lemma dvd_period_iff : m ∣ period i ↔ ∀ k ∈ cycleLengths i, m ∣ k := Nat.dvd_setGcd_iff

@[simp] lemma period_eq_zero : period i = 0 ↔ cycleLengths i = ⊥ := by
  rw [period, Nat.setGcd_eq_zero_iff, AddSubmonoid.eq_bot_iff_forall]
  rfl

@[simp] lemma period_pos : 0 < period i ↔ ∃ k ∈ cycleLengths i, k ≠ 0 := by
  simp [Nat.pos_iff_ne_zero, AddSubmonoid.eq_bot_iff_forall]

/-- Every common divisor of the cycle lengths is at most the period, provided a nontrivial cycle
exists. -/
lemma le_period (hm : ∀ k ∈ cycleLengths i, m ∣ k) (h : ∃ k ∈ cycleLengths i, k ≠ 0) :
    m ≤ period i :=
  Nat.le_of_dvd (period_pos.2 h) (dvd_period_iff.2 hm)

/-! ## Aperiodicity is cofinite -/

theorem eventually_mem_cycleLengths : (∀ᶠ n in atTop, n ∈ cycleLengths i) ↔ period i = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn, hn'⟩ := (h.and ((tendsto_add_atTop_nat 1).eventually h)).exists
    exact Nat.dvd_one.1 <| (Nat.dvd_add_right (period_dvd_of_mem_cycleLengths hn)).1
      (period_dvd_of_mem_cycleLengths hn')
  · obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (cycleLengths i : Set ℕ)
    rw [AddSubmonoid.closure_eq] at hN
    exact eventually_atTop.2 ⟨N, fun n hn ↦ hN n hn (h ▸ one_dvd n : period i ∣ n)⟩

/-! ## Strongly connected quivers -/

/-- Half of `period_congr`: a round trip `i ⟶ j ⟶ i` transports every cycle at `j` to a cycle at
`i`, so `period i` divides every cycle length at `j`. -/
private lemma period_dvd_of_round_trip (p : Path i j) (q : Path j i) (hk : k ∈ cycleLengths j) :
    period i ∣ k := by
  obtain ⟨c, rfl⟩ := hk
  have h1 : period i ∣ (p.comp q).length := period_dvd_of_mem_cycleLengths ⟨p.comp q, rfl⟩
  have h2 : period i ∣ (p.comp q).length + c.length :=
    period_dvd_of_mem_cycleLengths ⟨(p.comp c).comp q, by simp only [Path.length_comp]; lia⟩
  exact (Nat.dvd_add_right h1).1 h2

/-- In a strongly connected quiver the period is the same at every vertex. -/
theorem period_congr (hsc : IsSStronglyConnected V) (i j : V) :
    period i = period j := by
  obtain ⟨p, -⟩ := hsc i j
  obtain ⟨q, -⟩ := hsc j i
  exact Nat.dvd_antisymm
    (dvd_period_iff.2 fun _ hk ↦ period_dvd_of_round_trip p q hk)
    (dvd_period_iff.2 fun _ hk ↦ period_dvd_of_round_trip q p hk)

variable (V) in
/-- The index of imprimitivity of a quiver: the common period of its vertices.

This is only meaningful for strongly connected quivers (see `period_congr`). Otherwise different
vertices may have different periods, and this is the junk value `period (Classical.arbitrary V)`. -/
noncomputable def imprimitivityIndex [Nonempty V] : ℕ := period (Classical.arbitrary V)

variable (V) in
/-- A quiver is aperiodic if its index of imprimitivity is `1`. -/
def IsAperiodic [Nonempty V] : Prop := imprimitivityIndex V = 1

lemma imprimitivityIndex_pos [Nonempty V] (hsc : IsSStronglyConnected V) :
    0 < imprimitivityIndex V := by
  obtain ⟨p, hp⟩ := hsc (Classical.arbitrary V) (Classical.arbitrary V)
  exact period_pos.2 ⟨p.length, ⟨p, rfl⟩, hp.ne'⟩

lemma imprimitivityIndex_dvd [Nonempty V] (hsc : IsSStronglyConnected V)
    (hk : k ∈ cycleLengths i) : imprimitivityIndex V ∣ k := by
  rw [imprimitivityIndex, period_congr hsc _ i]
  exact period_dvd_of_mem_cycleLengths hk

/-! ## Cyclic partitions -/

/-- A cyclic partition of the vertices into `h` classes: every edge goes from one class to the
next one cyclically. -/
def IsCyclicPartition {h : ℕ} (f : V → ZMod h) : Prop :=
  ∀ ⦃i j : V⦄, (i ⟶ j) → f j = f i + 1

/-- A strongly connected quiver admits a cyclic partition into `imprimitivityIndex V` classes. -/
theorem exists_isCyclicPartition [Nonempty V] (hsc : IsSStronglyConnected V) :
    ∃ f : V → ZMod (imprimitivityIndex V), IsCyclicPartition f := by
  choose P _hP using fun v ↦ hsc (Classical.arbitrary V) v
  refine ⟨fun v ↦ (P v).length, fun i j e ↦ ?_⟩
  obtain ⟨s, -⟩ := hsc j (Classical.arbitrary V)
  have h1 := imprimitivityIndex_dvd hsc (length_comp_mem_cycleLengths (P j) s)
  have h2 := imprimitivityIndex_dvd hsc (length_comp_mem_cycleLengths ((P i).cons e) s)
  rw [← ZMod.natCast_eq_zero_iff] at h1 h2
  push_cast [Path.length_comp, Path.length_cons] at h1 h2
  exact add_right_cancel (h1.trans h2.symm)

end Quiver
