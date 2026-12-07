/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finite generation of `S`-units

Let `R` be a Dedekind domain with field of fractions `K`, and let `S` be a set of height one
primes of `R`. Sending an `S`-unit to its valuations at the primes in `S` is a homomorphism to
`S → Multiplicative ℤ` whose kernel is the image of `Rˣ`. So the `S`-units are finitely generated
when `S` is finite and `Rˣ` is finitely generated.

## Main definitions

* `Set.unitValuation`: the valuations of an `S`-unit at the primes in `S`.

## Main statements

* `Set.isMulFG_unit`: the `S`-units are finitely generated when `S` is finite and `Rˣ` is finitely
  generated.

## TODO

If `S` is finite and the class group of `R` is torsion, then the range of `Set.unitValuation` has
finite index, so the rank of the `S`-units is the rank of `Rˣ` plus the cardinality of `S`
(Dirichlet's `S`-unit theorem).

## Tags

S-unit, finitely generated
-/

@[expose] public section

noncomputable section

open IsDedekindDomain

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (S : Set (HeightOneSpectrum R))
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The valuations of an `S`-unit at the primes in `S`. -/
@[simps!]
def unitValuation : S.unit K →* S → Multiplicative ℤ :=
  .pi fun v ↦ (v : HeightOneSpectrum R).valuationOfNeZero.comp (S.unit K).subtype

/-- The kernel of `Set.unitValuation` is the group of `∅`-units, that is, the image of `Rˣ`
(`IsDedekindDomain.unit_empty`). -/
theorem ker_unitValuation :
    (S.unitValuation K).ker = ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, unitValuation_apply,
    HeightOneSpectrum.valuationOfNeZero_eq_iff, WithZero.coe_one, Subgroup.mem_subgroupOf,
    Subtype.forall]
  exact ⟨fun h v _ ↦ (em (v ∈ S)).elim (h v) (S.unit_valuation_eq_one K x),
    fun h v _ ↦ h v (notMem_empty v)⟩

variable {S K} in
/-- The `S`-units are an extension of a subgroup of `S → Multiplicative ℤ` by the image of `Rˣ`.
For the ring of integers of a number field this is the finite generation in **Dirichlet's
`S`-unit theorem**. -/
instance isMulFG_unit [IsMulFG Rˣ] [Finite S] : IsMulFG (S.unit K) :=
  have : IsMulFG ((∅ : Set (HeightOneSpectrum R)).unit K) := unit_empty R K ▸ inferInstance
  .of_ker_le (S.unitValuation K)
    ((S.ker_unitValuation K).trans_le (Subgroup.inclusion_range (unit_mono K S.empty_subset)).ge)

end Set
