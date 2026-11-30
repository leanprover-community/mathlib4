/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Pi

import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

namespace Inclusion.Tests

example : 3.14159 < Real.pi ∧ Real.pi < 3.1416 := by dyadic_interval [prec := 20]

-- Above `prec = 179` the approximation of `π / 2` comes from a recursive call
example :
    |Real.pi - 3.14159265358979323846264338327950288419716939937510582097494| < 1e-58 := by
  dyadic_interval [prec := 200]

end Inclusion.Tests
