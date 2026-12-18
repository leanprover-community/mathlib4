/-
Copyright (c) 2026 Felix Pernegger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Felix Pernegger
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.EMetricSpace.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Extended metric spaces on multiplicative opposites

This file proves that if `X` is some (weak) pseudo extended metric space, so is `Xᵐᵒᵖ`.
We do this in this file instead of `Mathlib/Topology/EMetricSpace/Defs.lean` to avoid imports.
-/

public section

open Filter Set Topology Set.Notation

namespace MulOpposite

variable {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X]

/-- weak pseudoemetric space instance on the multiplicative opposite of a
weak pseudoemetric space. -/
@[to_additive
/-- Weak pseudoemetric space instance on the additive opposite of a weak pseudoemetric space. -/]
instance {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X] :
    WeakPseudoEMetricSpace Xᵐᵒᵖ :=
  WeakPseudoEMetricSpace.IsInducing (f := unop) MulOpposite.opHomeomorph.symm.isInducing ‹_›

/-- Pseudoemetric space instance on the multiplicative opposite of a pseudoemetric space. -/
@[to_additive
/-- Pseudoemetric space instance on the additive opposite of a pseudoemetric space. -/]
instance {X : Type*} [PseudoEMetricSpace X] : PseudoEMetricSpace Xᵐᵒᵖ :=
  PseudoEMetricSpace.induced unop ‹_›

@[to_additive]
theorem edist_unop (x y : Xᵐᵒᵖ) : edist (unop x) (unop y) = edist x y := rfl

@[to_additive]
theorem edist_op (x y : X) : edist (op x) (op y) = edist x y := rfl

end MulOpposite
