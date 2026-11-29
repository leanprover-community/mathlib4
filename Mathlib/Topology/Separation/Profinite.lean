/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.Data.Finset.Attr
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Finiteness.Attr
public import Mathlib.Tactic.SetLike
public import Mathlib.Util.CompileInductive

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Separation properties: profinite spaces
-/

deprecated_module
  "All the theorems formerly in this file have been generalized to zero-dimensional spaces."
  (since := "2026-10-08")
