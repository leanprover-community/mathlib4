/-
Copyright (c) 2026 the Cipher research program (Z. Blalock, ed.). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cipher (Hermes research program)
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The finite singular series

The (truncated) singular series of a finite set of offsets: the product over
primes `p ≤ B` of the Hardy–Littlewood local factors

  `g_p(A) = (1 − ν_p(A)/p) · (1 − 1/p)^(−|A|)`,

where `ν_p(A)` is the number of residue classes mod `p` occupied by the
offsets `A`. This is the deterministic weight appearing in the Hardy–Littlewood
prime-tuple conjecture (Hardy & Littlewood 1923); see also Halberstam &
Richert, *Sieve Methods*, and Green–Tao for the general form.

This file formalizes the finite, truncated object `S_B(A)` together with its
basic structural properties:

* `SingularSeries.series_eq_zero`: if the offsets cover all residue classes
  mod some prime `p ≤ B`, then `S_B(A) = 0` — the elementary obstruction
  behind the fact that prime constellations must be *admissible*;
* `SingularSeries.series_pos`: if `A` is admissible up to `B` (covers no full
  residue class mod any prime `p ≤ B`), then `S_B(A) > 0`;
* `SingularSeries.series_singleton`: `S_B({0}) = 1` (normalization).

Offsets are taken in `ℕ` (nonnegative shifts from the variable position);
the local factor is defined over `ℚ` so that all identities are exact.

Only the deterministic layer is claimed here: no asymptotic statement
(Hardy–Littlewood, Bateman–Horn) is used or asserted.
-/

@[expose] public section

namespace SingularSeries

/-- `covered A p` is `ν_p(A)`: the number of residue classes mod `p`
occupied by the offsets in `A`. -/
def covered (A : Finset ℕ) (p : ℕ) : ℕ := (A.image (· % p)).card

/-- One local factor of the singular series at `p`:
`(1 − ν_p(A)/p) · (1 − 1/p)^(−|A|)`, written with exact rational arithmetic
as `(p − ν)/p · (p/(p−1))^|A|`. For prime `p` this is the Hardy–Littlewood
density correction at the prime `p`. -/
noncomputable def localFactor (A : Finset ℕ) (p : ℕ) : ℚ :=
  ((p : ℚ) - covered A p) / p * ((p : ℚ) / (p - 1)) ^ A.card

/-- `series B A` is the truncated singular series `S_B(A)`: the product of
the local factors over all primes `p ≤ B`. -/
noncomputable def series (B : ℕ) (A : Finset ℕ) : ℚ :=
  (Nat.primesLE B).prod (localFactor A)

/-- An offset list covers all residue classes mod `p` iff its covered-class
count is `p`. -/
theorem covered_le_card (A : Finset ℕ) (p : ℕ) : covered A p ≤ A.card :=
  Finset.card_image_le

/-- The covered-class count never exceeds `p`: residues mod `p` live in
`{0, …, p−1}`. -/
theorem covered_le_p (A : Finset ℕ) (p : ℕ) (hp : 0 < p) : covered A p ≤ p := by
  simp only [covered]
  have hsub : A.image (· % p) ⊆ Finset.range p := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨a, -, rfl⟩ := hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
  calc (A.image (fun x => x % p)).card ≤ (Finset.range p).card :=
        Finset.card_le_card hsub
    _ = p := Finset.card_range p

/-! ## Vanishing: the elementary obstructions -/

/-- If `A` covers all residue classes mod the prime `p`, the local factor at
`p` vanishes. This is the machine-level form of "one of the tuple entries is
divisible by `p` for every starting point". -/
theorem localFactor_eq_zero {A : Finset ℕ} {p : ℕ} (_hp : p.Prime)
    (hcover : covered A p = p) : localFactor A p = 0 := by
  unfold localFactor
  rw [hcover]
  ring

/-- **The exclusion theorem.** An inadmissible offset list has vanishing
truncated singular series: covering a full residue class mod any prime
`p ≤ B` kills `S_B(A)`. -/
theorem series_eq_zero {B : ℕ} {A : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hpB : p ≤ B) (hcover : covered A p = p) : series B A = 0 := by
  refine Finset.prod_eq_zero (Nat.mem_primesLE.mpr ⟨hpB, hp⟩) ?_
  exact localFactor_eq_zero hp hcover

/-! ## Positivity: admissibility -/

/-- Local positivity: at a prime `p`, the local factor is positive whenever
`A` misses at least one residue class mod `p`. -/
theorem localFactor_pos {A : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hnu : covered A p < p) : 0 < localFactor A p := by
  have h2q : (2:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp.two_le
  have hsubq : (0:ℚ) < (p:ℚ) - 1 := by linarith
  have h1 : (0:ℚ) < (p:ℚ) - covered A p := by
    have hlt : (covered A p : ℚ) < (p:ℚ) := by exact_mod_cast hnu
    linarith
  unfold localFactor
  exact mul_pos (div_pos h1 (by exact_mod_cast hp.pos))
    (pow_pos (div_pos (by linarith) hsubq) _)

/-- The local factor vanishes exactly when the offsets cover every residue
class mod `p` (for prime `p`). -/
theorem localFactor_eq_zero_iff {A : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    localFactor A p = 0 ↔ covered A p = p := by
  constructor
  · intro h
    by_contra hne
    have hlt : covered A p < p := by
      have hle := covered_le_p A p hp.pos
      omega
    have hpos := localFactor_pos hp hlt
    rw [h] at hpos
    exact absurd hpos (by norm_num)
  · exact localFactor_eq_zero hp

/-- **The exclusion theorem, iff form.** The truncated singular series
vanishes exactly when the offsets are inadmissible up to the base: some
prime `p ≤ B` sees `A` covering all of its residue classes. -/
theorem series_eq_zero_iff {B : ℕ} {A : Finset ℕ} :
    series B A = 0 ↔ ∃ p ≤ B, p.Prime ∧ covered A p = p := by
  constructor
  · intro h
    rw [series, Finset.prod_eq_zero_iff] at h
    obtain ⟨p, hp, hfac⟩ := h
    have hmem := Nat.mem_primesLE.mp hp
    exact ⟨p, hmem.1, hmem.2, (localFactor_eq_zero_iff hmem.2).mp hfac⟩
  · rintro ⟨p, hpB, hp, hcover⟩
    exact series_eq_zero hp hpB hcover

/-- **The positivity theorem.** Admissibility up to the base gives strictly
positive truncated singular series: if `A` covers no full residue class mod
any prime `p ≤ B`, then `S_B(A) > 0`. -/
theorem series_pos {B : ℕ} {A : Finset ℕ}
    (hadm : ∀ p ≤ B, p.Prime → covered A p < p) : 0 < series B A := by
  refine Finset.prod_pos fun p hp => ?_
  have hmem := Nat.mem_primesLE.mp hp
  exact localFactor_pos hmem.2 (hadm p hmem.1 hmem.2)

/-! ## Normalization -/

/-- The singleton local factor is exactly `1`: every correction cancels when
there is nothing to correct. -/
theorem localFactor_singleton {p : ℕ} (hp : p.Prime) :
    localFactor {0} p = 1 := by
  have hnu : covered {0} p = 1 := by simp [covered]
  have h2q : (2:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp.two_le
  have hq2 : (p:ℚ) - 1 ≠ 0 := by
    intro hc; linarith
  unfold localFactor
  rw [hnu, Finset.card_singleton, pow_one]
  field_simp
  ring

/-- **Normalization.** The singleton constellation has `S_B({0}) = 1` for
every base `B`: the singular series is a *correction factor*, normalized so
that a single prime carries no correction. -/
theorem series_singleton (B : ℕ) : series B {0} = 1 := by
  refine Finset.prod_eq_one fun p hp => ?_
  exact localFactor_singleton (Nat.prime_of_mem_primesLE hp)

/-! ## Worked examples -/

/-- The mod-3 exclusion: offsets `{0, 4, 8}` cover all three residue classes
mod 3 (among `p, p+4, p+8` one is always divisible by 3), so the local
factor at 3 vanishes and the constellation is inadmissible. -/
example : localFactor {0, 4, 8} 3 = 0 :=
  localFactor_eq_zero Nat.prime_three (by simp [covered])

/-- Twin offsets are admissible at every prime, hence `S_B({0, 2}) > 0` for
every base `B`: the twin-prime constellation survives the sieve everywhere
it is applied. -/
theorem series_pair_pos (B : ℕ) : 0 < series B {0, 2} := by
  refine series_pos ?_
  intro p _ hp
  have h2n : 2 ≤ p := hp.two_le
  rcases Nat.lt_or_ge p 3 with h3 | h3
  · have hp2 : p = 2 := by omega
    subst hp2
    simp [covered]
  · have hnu : covered {0, 2} p = 2 := by
      unfold covered
      have h0 : (0:ℕ) % p = 0 := Nat.zero_mod p
      have h22 : (2:ℕ) % p = 2 := Nat.mod_eq_of_lt (by omega)
      simp [h0, h22]
    omega

end SingularSeries

end
