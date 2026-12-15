/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin

import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

namespace Inclusion.Tests

example : Real.sin 0 = 0 := by dyadic_interval

example : |Real.sin 1 - 0.8414709848078965| < 1e-15 := by dyadic_interval [prec := 55]

example {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ 2) : 0.841470 < Real.sin x ∧ Real.sin x ≤ 1 := by
  dyadic_interval [prec := 25]

end Inclusion.Tests
