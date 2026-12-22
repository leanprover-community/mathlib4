/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
module

public import Mathlib.Computability.TuringMachine.BakerGillSolovay.Collapse
public import Mathlib.Computability.TuringMachine.BakerGillSolovay.Separation

/-!
# The Baker–Gill–Solovay Relativization Theorem

This file combines the oracle collapse (`exists_oracle_P_eq_NP`) and oracle separation
(`exists_oracle_P_ne_NP`) proved on concrete multi-stack oracle Turing machines (`Turing.OracleTM2`)
into the full **Baker–Gill–Solovay theorem** (1975).

## Main theorems

* `Turing.OracleTM2.baker_gill_solovay`: there exist concrete binary oracles `A` and `B` such that
  `P^A = NP^A` and `P^B ≠ NP^B`.

## References

* T. Baker, J. Gill, and R. Solovay, *Relativizations of the P =? NP question*,
  SIAM J. Comput. 4 (1975), 431–442.

## Tags

Baker-Gill-Solovay, relativization, complexity theory, P vs NP, oracle Turing machine
-/

public section

namespace Turing.OracleTM2

/-- **The Baker–Gill–Solovay theorem (1975)** on concrete multi-stack oracle Turing machines
(`OracleTM2`): there exists an oracle `A` relative to which `P^A = NP^A`, and an oracle `B`
relative to which `P^B ≠ NP^B`. -/
theorem baker_gill_solovay :
    (∃ A : List Bool → Bool, ∀ L : List Bool → Bool, InP A L ↔ InNP A L) ∧
    (∃ B : List Bool → Bool, ∃ L : List Bool → Bool, InNP B L ∧ ¬ InP B L) :=
  ⟨exists_oracle_P_eq_NP, exists_oracle_P_ne_NP⟩

end Turing.OracleTM2
