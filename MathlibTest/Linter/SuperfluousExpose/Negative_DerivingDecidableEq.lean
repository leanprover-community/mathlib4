/-
Copyright (c) 2026 Marcelo Lynch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcelo Lynch
-/
module

import Mathlib.Tactic.Linter.SuperfluousExpose

set_option linter.superfluousExpose true

/-! Negative case: a structure with `deriving DecidableEq`. Lean exposes the body of the derived
instance in every public section, but the derived `decEq` function is a `def` whose body the
section modifier controls, and downstream `decide` proofs read it. The namespace starts with
`proof_` so that `isAutoDecl` also accepts the derived helper. -/

@[expose] public section

namespace SuperfluousExposeTest.proof_demo

structure Point where
  x : Nat
  y : Nat
deriving DecidableEq

end SuperfluousExposeTest.proof_demo

end
