/-
Copyright (c) 2025 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Analysis.Real.Pi.Chudnovsky

set_option doc.verso true
set_option doc.verso.suggestions false

open scoped Real

/-- **Chudnovsky's formula**: the sum `chudnovskySum` (defined in
`Mathlib/Analysis/Real/Pi/Chudnovsky.lean`) equals `π⁻¹`. -/
proof_wanted chudnovskySum_eq_pi_inv : chudnovskySum = π⁻¹
