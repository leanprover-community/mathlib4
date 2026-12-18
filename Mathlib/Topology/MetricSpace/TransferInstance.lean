/-
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Rothgang
-/
module

public import Mathlib.Topology.MetricSpace.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Transfer metric space structures across `Equiv`s

In this file, we transfer a distance and (pseudo-)metric space structure across an equivalence.
-/

public section

variable {α X : Type*}

namespace Equiv

variable (e : α ≃ X)

-- See note [instance transfer via equivalence]
/-- Transfer a `Dist` across an `Equiv` -/
protected abbrev dist (e : α ≃ X) [Dist X] : Dist α := ⟨fun x y ↦ dist (e.toFun x) (e.toFun y)⟩

/-- Transfer a `PseudoMetricSpace` across an `Equiv` -/
protected abbrev pseudometricSpace [PseudoMetricSpace X] (e : α ≃ X) : PseudoMetricSpace α :=
  .induced e.toFun ‹_›

/-- Transfer a `MetricSpace` across an `Equiv` -/
protected abbrev metricSpace [MetricSpace X] (e : α ≃ X) : MetricSpace α :=
  .induced e.toFun e.injective ‹_›

end Equiv
