/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Pi
meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt

import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

namespace Inclusion.Tests

open Real

example : 3.14159 < π ∧ π < 3.1416 := by dyadic_interval [prec := 20]

-- Above `prec = 379` the approximation of `π / 2` comes from a recursive call
example :
    |π - 3.14159265358979323846264338327950288419716939937510582097494| < 1e-58 := by
  dyadic_interval [prec := 400]

example :
    |exp (π * √43) - (960 ^ 3 + 744)| < 1e-3 := by
  dyadic_interval [prec := 50]

example :
    |exp (π * √67) - (5280 ^ 3 + 744)| < 1e-5 := by
  dyadic_interval [prec := 60]

-- Ramanujan's constant
example :
    |exp (π * √163) - (640320 ^ 3 + 744)| < 1e-12 := by
  dyadic_interval [prec := 120]

end Inclusion.Tests
