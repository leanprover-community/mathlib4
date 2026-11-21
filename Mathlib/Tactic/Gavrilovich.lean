/-
Copyright (c) 2026 Robert Maxton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Maxton
-/
module

public import Mathlib.Tactic.Gavrilovich.Cbv
public import Mathlib.Tactic.Gavrilovich.Elab.Full
public import Mathlib.Tactic.Gavrilovich.Grid
public import Mathlib.Tactic.Gavrilovich.Parser
public import Mathlib.Tactic.Gavrilovich.Relabel
public import Mathlib.Topology.Gavrilovich.Model
public import Mathlib.Topology.Gavrilovich.Space

/-!
# Gavrilovich diagrams

Finite topological spaces, and continuous maps between them, written as 2D diagrams. See
`Mathlib.Tactic.Gavrilovich.Elab.Full` for the notation, and
`Mathlib.Tactic.Gavrilovich.Relabel` for
relabelling.
-/
