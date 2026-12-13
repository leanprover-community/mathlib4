/-
Copyright (c) 2025 Paul Lezeau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Lezeau
-/
module

public meta import Lean.Meta.Tactic.Simp.Types

import Mathlib.Init
public import Mathlib.Init
public import Qq

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Additional simp utilities

This file adds additional tools for metaprogramming with the `simp` tactic
-/

public meta section

open Lean Meta Qq

namespace Lean.Meta.Simp

/--
`Qq` version of `Lean.Meta.Simp.Methods.discharge?`, which avoids having to use `~q` matching
on the proof expression returned by `discharge?`

`dischargeQ? (a : Q(Prop))` attempts to prove `a` using the discharger, returning
`some (pf : Q(a))` if a proof is found and `none` otherwise.
-/
@[inline]
def Methods.dischargeQ? (M : Methods) (a : Q(Prop)) : SimpM <| Option Q($a) := M.discharge? a

end Lean.Meta.Simp
