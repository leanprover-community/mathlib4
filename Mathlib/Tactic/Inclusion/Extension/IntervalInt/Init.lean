/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.Tactic.Bound.Init
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Finiteness.Attr
public import Mathlib.Tactic.Inclusion.Core.Extensions
public import Mathlib.Util.CompileInductive

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Initialization for the integer interval extension family

This file initializes the `interval_int` inclusion family.
-/

public meta section

namespace Inclusion.IntervalInt

/-- Initializes the `interval_int` inclusion family. -/
initialize intervalIntFamily : InclusionFamily ← registerInclusionFamily `interval_int

end Inclusion.IntervalInt
