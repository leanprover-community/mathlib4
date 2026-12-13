/-
Copyright (c) 2022 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn
-/
module

public import Batteries.Tactic.Simps
public import Mathlib.Tactic.Translate.Attributes

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Simps attribute

The `@[simps]` attribute, `@[notation_class]` and `initialize_simps_projections` are defined in
Batteries (`Batteries.Tactic.Simps`), together with the notation classes and `simps`-projections
for structures in the core library.

This file registers `simps` as a declaration-generating attribute, so that
`@[to_additive (attr := simps)]` and similar translation attributes pair up the generated lemmas.
-/

public meta section

initialize Mathlib.Tactic.registerGeneratingAttr `simps fun decl stx kind => do
  simpsAttr.attr.add decl stx kind
  return (simpsAttr.getParam? (← Lean.getEnv) decl).get!
