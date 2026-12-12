/-
Copyright (c) 2026 Huanyu Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huanyu Zheng
-/
module

public import Mathlib.NumberTheory.LSeries.Nonvanishing

import Mathlib.Analysis.Analytic.Order

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Discreteness of the zeros of the Riemann zeta function

We show that the zeros of the Riemann zeta function form a discrete subset of `ℂ`,
so that in particular any compact subset of `ℂ` contains only finitely many zeros.

## Main declarations

* `riemannZetaZeros`: The zeros of Riemann zeta function.

* `riemannZetaTrivialZeros`: The trivial zeros `{-2, -4, -6, …}`.

* `riemannZetaNontrivialZeros`: The zeros that are not trivial zeros.

## Main results

* `isClosed_riemannZetaZeros`: `riemannZetaZeros` is closed.
* `isDiscrete_riemannZetaZeros`: `riemannZetaZeros` is discrete.
* `IsCompact.inter_riemannZetaZeros_finite`: for any compact set `S : Set ℂ`, the intersection
  `S ∩ riemannZetaZeros` is finite.

* `riemannHypothesis_iff_nontrivialZeros`: the Riemann hypothesis is equivalent to the statement
  that every nontrivial zero has real part `1 / 2`.
-/

@[expose] public section

/-- The zeros of Riemann's ζ-function. -/
-- Note: `Set` has no computational content, but Lean still attempts to compile it.
-- See https://github.com/leanprover/lean4/issues/14084.
noncomputable def riemannZetaZeros : Set ℂ := riemannZeta ⁻¹' {0}

lemma mem_riemannZetaZeros {z : ℂ} :
    z ∈ riemannZetaZeros ↔ riemannZeta z = 0 := .rfl

/-- The complement of the zero set of `riemannZeta` is codiscrete within `{1}ᶜ`. -/
private lemma riemannZetaZeros_codiscreteWithin_compl_one :
    riemannZetaZerosᶜ ∈ Filter.codiscreteWithin {1}ᶜ := by
  refine analyticOn_riemannZeta.preimage_zero_mem_codiscreteWithin (x := 2) ?_ (by simp) ?_
  · exact riemannZeta_ne_zero_of_one_le_re Nat.one_le_ofNat
  · exact isConnected_compl_singleton_of_one_lt_rank (by simp) 1

/-- The complement of the zero set of `riemannZeta` is codiscrete. -/
private lemma compl_riemannZetaZeros_mem_codiscrete :
    riemannZetaZerosᶜ ∈ Filter.codiscrete ℂ := by
  have := riemannZetaZeros_codiscreteWithin_compl_one
  simp only [mem_codiscreteWithin, Set.mem_compl_iff, Set.mem_singleton_iff, sdiff_compl,
    Filter.disjoint_principal_right, mem_codiscrete, compl_compl] at this ⊢
  intro x
  rcases eq_or_ne x 1 with rfl | hx
  · exact riemannZeta_eventually_ne_zero_nhds_one.filter_mono nhdsWithin_le_nhds
  · exact Filter.mem_of_superset (this x hx)
      (by grind [riemannZeta_one_ne_zero, mem_riemannZetaZeros])

lemma isClosed_riemannZetaZeros : IsClosed riemannZetaZeros := by
  simpa using (mem_codiscrete'.mp compl_riemannZetaZeros_mem_codiscrete).1

lemma isDiscrete_riemannZetaZeros : IsDiscrete riemannZetaZeros := by
  simpa using (mem_codiscrete'.mp compl_riemannZetaZeros_mem_codiscrete).2

/-- Any compact subset of `ℂ` contains only finitely many zeros of the Riemann zeta function. -/
lemma IsCompact.inter_riemannZetaZeros_finite {S : Set ℂ} (hS : IsCompact S) :
    (S ∩ riemannZetaZeros).Finite := by
  apply (hS.inter_right isClosed_riemannZetaZeros).finite
  exact isDiscrete_riemannZetaZeros.mono Set.inter_subset_right

open Filter in
lemma tendsto_riemannZeta_cofinite_cocompact :
    Tendsto ((↑) : riemannZetaZeros → ℂ) cofinite (cocompact ℂ) :=
  isClosed_riemannZetaZeros.tendsto_coe_cofinite_of_isDiscrete isDiscrete_riemannZetaZeros

/-! ### Trivial and nontrivial zeros -/

/-- The trivial zeros of the Riemann zeta function: `{-2(n+1) | n : ℕ} = {-2, -4, -6, …}`.
These are indeed zeros by `riemannZeta_neg_two_mul_nat_add_one`. -/
def riemannZetaTrivialZeros : Set ℂ :=
  {s | ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)}

lemma mem_riemannZetaTrivialZeros {s : ℂ} :
    s ∈ riemannZetaTrivialZeros ↔ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := .rfl

/-- The point `s = 1`, where `riemannZeta` takes a junk value in place of its pole, is not a
zero: this is `riemannZeta_one_ne_zero`. Consequently no zero set below needs to exclude it. -/
lemma one_notMem_riemannZetaZeros : (1 : ℂ) ∉ riemannZetaZeros :=
  riemannZeta_one_ne_zero

/-- The nontrivial zeros of the Riemann zeta function: the zeros that are not trivial zeros.

No `s ≠ 1` clause is needed here: `riemannZeta 1` is a junk value standing in for the pole, and
`riemannZeta_one_ne_zero` shows it is nonzero, so `1 ∉ riemannZetaZeros` already. -/
noncomputable def riemannZetaNontrivialZeros : Set ℂ :=
  riemannZetaZeros \ riemannZetaTrivialZeros

lemma mem_riemannZetaNontrivialZeros {s : ℂ} :
    s ∈ riemannZetaNontrivialZeros ↔
      riemannZeta s = 0 ∧ s ∉ riemannZetaTrivialZeros := by
  simp only [riemannZetaNontrivialZeros, Set.mem_sdiff, mem_riemannZetaZeros]

/-- A nontrivial zero is never the pole `s = 1`, so nothing is lost by omitting that clause from
the definition of `riemannZetaNontrivialZeros`. -/
lemma ne_one_of_mem_riemannZetaNontrivialZeros {s : ℂ}
    (hs : s ∈ riemannZetaNontrivialZeros) : s ≠ 1 := by
  rintro rfl
  exact one_notMem_riemannZetaZeros hs.1

/-- Trivial zeros are indeed zeros of `ζ`. -/
lemma riemannZetaTrivialZeros_subset_zeros :
    riemannZetaTrivialZeros ⊆ riemannZetaZeros := by
  intro s ⟨n, hs⟩
  rw [mem_riemannZetaZeros, hs]
  exact riemannZeta_neg_two_mul_nat_add_one n

lemma riemannZetaNontrivialZeros_subset_zeros :
    riemannZetaNontrivialZeros ⊆ riemannZetaZeros :=
  Set.sdiff_subset

/-- The Riemann hypothesis is equivalent to the statement that every nontrivial zero of the
Riemann zeta function has real part `1 / 2`. -/
theorem riemannHypothesis_iff_nontrivialZeros :
    RiemannHypothesis ↔ ∀ s ∈ riemannZetaNontrivialZeros, s.re = 1 / 2 := by
  constructor
  · intro hRH s hs
    obtain ⟨hzero, hnottriv⟩ := mem_riemannZetaNontrivialZeros.mp hs
    exact hRH s hzero (fun ⟨n, hn⟩ => hnottriv ⟨n, hn⟩)
      (ne_one_of_mem_riemannZetaNontrivialZeros hs)
  · intro h s hzero hnottriv _
    exact h s (mem_riemannZetaNontrivialZeros.mpr ⟨hzero, fun ⟨n, hn⟩ => hnottriv ⟨n, hn⟩⟩)

end
