/-
Copyright (c) 2026 Mohamed Ghali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohamed Ghali
-/
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Robin's and Lagarias's Criteria for the Riemann Hypothesis

This file formalizes the upper-bound comparison between Robin's inequality
`σ₁(n) < exp(γ) * n * log (log n)` and Lagarias's harmonic inequality
`σ₁(n) < H + exp(H) * log H` for `n ≥ 3`.

## Main results

* `RobinLagarias.robinBarrier_lt_lagariasBarrier`: for `n ≥ 3` and any real `H` satisfying
  `log n + γ ≤ H` and `log n ≤ H`, the Robin upper bound `n * exp(γ) * log (log n)` is
  strictly smaller than the Lagarias upper bound `H + exp(H) * log H`.
* `RobinLagarias.robin_implies_lagarias`: any integer `n ≥ 3` satisfying Robin's inequality
  automatically satisfies Lagarias's inequality for any `H ≥ max (log n) (log n + γ)`.

## References

* [Guy Robin, *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*,
  J. Math. Pures Appl. 63 (1984), 187–213]
* [Jeffrey C. Lagarias, *An elementary problem equivalent to the Riemann hypothesis*,
  Amer. Math. Monthly 109 (2002), 534–543]
-/

open Real ArithmeticFunction

namespace RobinLagarias

/-- Robin's upper bound factor `exp(γ) * log (log n)`. -/
noncomputable def robinFactor (n : Nat) : Real :=
  Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : Real))

/-- Lagarias's upper bound `H + exp(H) * log H`. -/
noncomputable def lagariasUpperBound (H : Real) : Real :=
  H + Real.exp H * Real.log H

/-- If `n ≥ 3`, `log n + γ ≤ H`, and `log n ≤ H`, then Robin's barrier `n * robinFactor n`
is strictly smaller than Lagarias's barrier `lagariasUpperBound H`. -/
theorem robinBarrier_lt_lagariasBarrier
    {n : Nat} {H : Real}
    (hn : 3 ≤ n)
    (hH_gamma : Real.log (n : Real) + Real.eulerMascheroniConstant ≤ H)
    (hH_log : Real.log (n : Real) ≤ H) :
    (n : Real) * robinFactor n < lagariasUpperBound H := by
  have hn_pos : (0 : Real) < (n : Real) := Nat.cast_pos.mpr (by omega)
  have hn_cast : (3 : Real) ≤ (n : Real) := Nat.cast_le.mpr hn
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hlog_gt_one : 1 < Real.log (n : Real) := by
    have hle : Real.log (Real.exp 1) = 1 := Real.log_exp 1
    have hlt : Real.log (Real.exp 1) < Real.log (n : Real) :=
      Real.log_lt_log (Real.exp_pos 1) (by linarith)
    linarith
  have hlog_pos : 0 < Real.log (n : Real) := by linarith
  have hH_pos : 0 < H := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (n : Real)) := Real.log_pos hlog_gt_one
  have hloglog_le : Real.log (Real.log (n : Real)) ≤ Real.log H :=
    Real.log_le_log hlog_pos hH_log
  have hexp_le : Real.exp (Real.log (n : Real) + Real.eulerMascheroniConstant) ≤ Real.exp H :=
    Real.exp_le_exp.mpr hH_gamma
  have hexp_split :
      (n : Real) * Real.exp Real.eulerMascheroniConstant =
        Real.exp (Real.log (n : Real) + Real.eulerMascheroniConstant) := by
    calc (n : Real) * Real.exp Real.eulerMascheroniConstant
        = Real.exp (Real.log (n : Real)) * Real.exp Real.eulerMascheroniConstant :=
            congrArg (fun x => x * Real.exp Real.eulerMascheroniConstant) (Real.exp_log hn_pos).symm
      _ = Real.exp (Real.log (n : Real) + Real.eulerMascheroniConstant) :=
            (Real.exp_add (Real.log (n : Real)) Real.eulerMascheroniConstant).symm
  have hmul :
      ((n : Real) * Real.exp Real.eulerMascheroniConstant) * Real.log (Real.log (n : Real)) ≤
        Real.exp H * Real.log H := by
    have hleft : (n : Real) * Real.exp Real.eulerMascheroniConstant ≤ Real.exp H := by
      linarith
    exact mul_le_mul hleft hloglog_le (le_of_lt hloglog_pos) (le_of_lt (Real.exp_pos H))
  unfold robinFactor lagariasUpperBound
  have hassoc :
      (n : Real) * (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : Real))) =
        ((n : Real) * Real.exp Real.eulerMascheroniConstant) * Real.log (Real.log (n : Real)) := by
    ring
  linarith

/-- Robin's inequality implies Lagarias's inequality for every integer `n ≥ 3`
and any upper bound `H ≥ max (log n) (log n + γ)` (in particular for the `n`-th
harmonic number `H_n`). -/
theorem robin_implies_lagarias
    {n : Nat} {H : Real}
    (hn : 3 ≤ n)
    (h_robin : (sigma 1 n : Real) / (n : Real) < robinFactor n)
    (hH_gamma : Real.log (n : Real) + Real.eulerMascheroniConstant ≤ H)
    (hH_log : Real.log (n : Real) ≤ H) :
    (sigma 1 n : Real) < lagariasUpperBound H := by
  have hn_pos : (0 : Real) < (n : Real) := Nat.cast_pos.mpr (by omega)
  have h_sig : (sigma 1 n : Real) < (n : Real) * robinFactor n := by
    have hmul := (div_lt_iff₀ hn_pos).mp h_robin
    linarith
  exact lt_trans h_sig (robinBarrier_lt_lagariasBarrier hn hH_gamma hH_log)

end RobinLagarias
