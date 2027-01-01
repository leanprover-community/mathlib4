/-
Copyright (c) 2027 dringsim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dringsim
-/
module

public import Mathlib.Data.ENat.Defs
public import Mathlib.Logic.Equiv.Defs

/-!
# The equivalence between `ℕ∞` and `ℕ`
-/

@[expose] public section

/-- An equivalence between `ℕ∞` and `ℕ` given by `ENat.natSucc` and `Nat.predENat`. -/
@[simps -fullyApplied]
def _root_.Equiv.enatEquivNat : ℕ∞ ≃ ℕ where
  toFun := ENat.natSucc
  invFun := Nat.predENat
  left_inv := ENat.predENat_natSucc
  right_inv := Nat.natSucc_predENat
